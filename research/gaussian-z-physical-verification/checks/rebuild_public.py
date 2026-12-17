#!/usr/bin/env python3
"""Freshly rebuild the public Gaussian Z Lean modules in dependency order.

Run from the project root. No .olean file in the public tree is used as a
substitute for compiling source: local public outputs go only to the isolated
`.scratch/full-public-rebuild/` cache. Mathlib comes from the configured
LEAN_PATH. No Lake, dependency changes, downloads, or new axioms are used.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


# Lean can print errors such as an unknown #print name and still exit zero.
# Never count that as a successful source check merely from the exit status.
_ERROR_DIAGNOSTIC = re.compile(
    r"\berror(?:\([^)\r\n]*\))?:|\bunknownIdentifier\b|\bunsolved goals\b|"
    r"declaration uses ['`]sorry|\bsorryAx\b")


def _has_error_diagnostic(text: str) -> bool:
    return bool(_ERROR_DIAGNOSTIC.search(text))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd(),
                        help="project root (default: current directory)")
    parser.add_argument("--log", type=Path,
                        default=Path("research/gaussian-z-physical-verification/checks/public-full-rebuild.log"))
    args = parser.parse_args()
    root = args.root.resolve()
    if not (root / "gaussian_z.lean").is_file():
        parser.error(f"not a Gaussian Z project root: {root}")
    cache = root / ".scratch/full-public-rebuild"
    if cache.exists():
        shutil.rmtree(cache)
    cache.mkdir(parents=True)
    # These root-level modules are part of the public import graph too.  In
    # particular, omitting them silently used their old public-tree .olean files
    # for the deliberately unqualified imports LayeredAssembly/LayeredPower.
    root_files = ("gaussian_z.lean", "v11_archive.lean",
                  "LayeredAssembly.lean", "LayeredPower.lean")
    files = [root / name for name in root_files] + sorted(
        (root / "GaussianZ").rglob("*.lean"))
    for file in files:
        if not file.is_file():
            raise RuntimeError(f"missing public module source: {file}")
    sources = {f.relative_to(root).with_suffix("").as_posix().replace("/", "."): f for f in files}
    imports: dict[str, set[str]] = {}
    for name, file in sources.items():
        found = set()
        for line in file.read_text().splitlines():
            match = re.match(r"\s*import\s+([A-Za-z0-9_.]+)", line)
            if match and match.group(1) in sources:
                found.add(match.group(1))
        imports[name] = found
    order: list[str] = []
    remaining = set(sources)
    while remaining:
        ready = sorted(name for name in remaining if not imports[name] & remaining)
        if not ready:
            raise RuntimeError(f"import cycle or unmapped local import: {sorted(remaining)}")
        order.extend(ready)
        remaining.difference_update(ready)
    (cache / "order.json").write_text(json.dumps(order, indent=2) + "\n")
    env = dict(os.environ)
    env["TMPDIR"] = str(root / ".scratch")
    env["LEAN_PATH"] = os.pathsep.join([str(cache), str(root), env.get("LEAN_PATH", "")])
    log_path = args.log if args.log.is_absolute() else root / args.log
    log_path.parent.mkdir(parents=True, exist_ok=True)
    timings = []
    tool = subprocess.run(["lean", "--version"], env=env, cwd=root,
                          capture_output=True, text=True, check=True).stdout.strip()
    # Fail rather than silently borrowing a public .olean when a newly introduced
    # project-local import is not represented in the isolated source graph.
    unresolved = []
    for name, file in sources.items():
        for line in file.read_text().splitlines():
            match = re.match(r"\s*import\s+([A-Za-z0-9_.]+)", line)
            if not match:
                continue
            target = match.group(1)
            if ((target == "gaussian_z" or target.startswith("GaussianZ") or
                 target in {"v11_archive", "LayeredAssembly", "LayeredPower"})
                    and target not in sources):
                unresolved.append((name, target))
    if unresolved:
        raise RuntimeError(f"unmapped public imports: {unresolved}")
    with log_path.open("w") as log:
        log.write(tool + "\n")
        print(tool, flush=True)
        for name in order:
            relative = name.replace(".", "/")
            source = relative + ".lean"
            out_dir = (cache / relative).parent
            out_dir.mkdir(parents=True, exist_ok=True)
            output = str(cache / (relative + ".olean"))
            print(f"BUILD {name}", flush=True)
            begin = time.monotonic()
            completion = subprocess.run(["lean", "-R", ".", "-o", output, source],
                                        cwd=root, env=env, text=True,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            elapsed = time.monotonic() - begin
            timings.append((name, elapsed))
            log.write(f"\nBUILD {name}\n{completion.stdout}")
            success = (completion.returncode == 0 and
                       not _has_error_diagnostic(completion.stdout))
            log.write(f"OK {name} seconds={elapsed:.3f}\n" if success
                      else f"FAIL {name} status={completion.returncode} diagnostics={not success}\n")
            log.flush()
            if not success:
                sys.stderr.write(completion.stdout)
                print(f"FAILED {name}: {log_path}", file=sys.stderr)
                return completion.returncode or 1
        check = subprocess.run(["sha256sum", "gaussian_z_power_envelope.tex"],
                               cwd=root, env=env, text=True,
                               capture_output=True, check=True).stdout
        frozen = "8f6bf920e1ca4075fd8d6f76c15f76cb84655f5942a3a724d4beda7bb0627b4a"
        if not check.startswith(frozen):
            print("Frozen manuscript hash changed", file=sys.stderr)
            return 1
        log.write(check)
        log.write(f"\nCANONICAL_SOURCE_REBUILD_OK unique_modules={len(order)} frozen_hash_verified=yes\n")
    timing_path = log_path.with_name(log_path.stem + "-timings.tsv")
    timing_path.write_text("module\tseconds\n" + "".join(f"{n}\t{t:.3f}\n" for n, t in timings))
    print(f"PASS: {len(order)} unique modules; frozen hash unchanged; log {log_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
