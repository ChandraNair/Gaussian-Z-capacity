#!/usr/bin/env python3
"""Check exact axiom-report counts and the permitted axiom vocabulary.

Valid declarations may depend on any subset of propext, Classical.choice and
Quot.sound, including Lean's explicit "does not depend on any axioms" report.
"""
from pathlib import Path
import argparse
import collections
import re

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('log', type=Path)
ap.add_argument('--expected', type=int, required=True)
a = ap.parse_args()
log = a.log.read_text()
pattern = re.compile(
    r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
    re.S)
counts = collections.Counter()
names = []
for match in pattern.finditer(log):
    name, axiom_text = match.groups()
    axioms = set() if axiom_text is None else {
        value.strip() for value in axiom_text.split(',')}
    assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
    assert 'sorryAx' not in (axiom_text or ''), name
    names.append(name)
    counts['foundation-only' if axioms else 'axiom-free'] += 1
assert len(names) == a.expected, (len(names), a.expected)
assert not re.search(r"error:|declaration uses.*sorry", log)
lines = [f'PASS: {a.expected} axiom reports parsed in {a.log}',
         f'Foundation-only subset reports: {counts["foundation-only"]}',
         f'Explicit axiom-free reports: {counts["axiom-free"]}',
         'Only propext, Classical.choice and Quot.sound are permitted.',
         'No compiler errors or sorryAx dependencies were found.']
print('\n'.join(lines) + '\n', end='')
