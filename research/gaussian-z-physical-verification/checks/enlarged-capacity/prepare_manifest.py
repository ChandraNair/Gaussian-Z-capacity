#!/usr/bin/env python3
"""Enumerate and hash exactly the current public Lean sources."""
from pathlib import Path
import hashlib, json

ROOT = Path.cwd()
names = [Path('gaussian_z.lean'), Path('v11_archive.lean'),
         Path('LayeredAssembly.lean'), Path('LayeredPower.lean')]
names += sorted(Path('GaussianZ').rglob('*.lean'))
manifest = {
    'count': len(names),
    'lean_toolchain': '4.35.0',
    'compiler_revision': 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc',
    'mathlib_revision': '56a005855ea17e0b0958f73ec801ae140b0a1679',
    'sources': [n.as_posix() for n in names],
    'source_hashes': {n.as_posix(): hashlib.sha256(n.read_bytes()).hexdigest()
                      for n in names},
    'frozen_manuscript_sha256': hashlib.sha256(
        Path('gaussian_z_power_envelope.tex').read_bytes()).hexdigest(),
}
assert manifest['count'] == len(manifest['source_hashes']) == len(manifest['sources'])
out = Path('research/gaussian-z-physical-verification/checks/enlarged-capacity')
out.mkdir(parents=True, exist_ok=True)
(out / 'source-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(f"manifest entries: {manifest['count']}")
print(f"frozen manuscript: {manifest['frozen_manuscript_sha256']}")
