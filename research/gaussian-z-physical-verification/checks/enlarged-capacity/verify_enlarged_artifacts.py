#!/usr/bin/env python3
"""Validate the enlarged 332-source Lean release evidence without editing it.

This is an artifact validator, not a substitute for the source rebuild itself.
No GitHub service, ledger editing, or mathematical certification is performed.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CHECKS = HERE.parent
ROOT = CHECKS.parents[2]
sys.path.insert(0, str(CHECKS))
from rebuild_public import _has_error_diagnostic


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--isolated-root', type=Path,
                    default=ROOT / '.scratch/enlarged-isolated-332-final')
    ap.add_argument('--summary', type=Path,
                    default=HERE / 'verification-summary.txt')
    args = ap.parse_args()
    isolated = args.isolated_root.resolve()
    manifest = json.loads((HERE / 'source-manifest.json').read_text())
    assert manifest['count'] == len(manifest['source_hashes']) == 332
    for name, digest in manifest['source_hashes'].items():
        assert sha(ROOT / name) == digest, ('public source hash', name)
        assert sha(isolated / name) == digest, ('isolated source hash', name)
    assert (isolated / 'source-manifest.json').read_text() == \
        (HERE / 'source-manifest.json').read_text()
    build = (isolated / 'research-logs/public-full-rebuild-332.log').read_text()
    assert 'CANONICAL_SOURCE_REBUILD_OK unique_modules=332 frozen_hash_verified=yes' in build
    assert len(re.findall(r'^OK .+ seconds=', build, re.M)) == 332
    assert not re.search(r'^FAIL ', build, re.M)
    assert not _has_error_diagnostic(build)
    assert sha(ROOT / 'gaussian_z_power_envelope.tex') == \
        '8f6bf920e1ca4075fd8d6f76c15f76cb84655f5942a3a724d4beda7bb0627b4a'
    path = isolated / 'research-logs/public-smoke-850-isolated.log'
    subprocess.run([sys.executable, str(CHECKS / 'validate_axiom_reports.py'),
                    str(path), '--expected', '850'], check=True,
                   capture_output=True, text=True)
    subprocess.run([
        sys.executable, str(CHECKS / 'validate_axiom_reports.py'),
        str(HERE / 'public-smoke-850-direct.log'), '--expected', '850'],
        check=True, capture_output=True, text=True)
    reports = [
        'PASS: all 332 public and isolated source hashes match the enlarged manifest',
        'PASS: 332 successful isolated dependency-ordered build records',
        'PASS: no failure markers or Lean error diagnostics in the isolated source log',
        'PASS: isolated smoke audit: 850 reports with only permitted foundational axioms',
        'PASS: direct smoke audit: 850 reports with only permitted foundational axioms',
        'PASS: frozen gaussian_z_power_envelope.tex SHA-256 is unchanged',
        f'Isolated source root: {isolated}',
        f'Source manifest: {HERE / "source-manifest.json"}',
        'The superseded 328 build attempt is not counted as verification evidence.',
        'This is Lean artifact evidence, not a Siege ledger certification or',
        'a line-by-line certification of the frozen analytic manuscript.',
    ]
    args.summary.write_text('\n'.join(reports) + '\n')
    print('\n'.join(reports))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
