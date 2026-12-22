#!/usr/bin/env python3
import json, pathlib, re, sys

root = pathlib.Path(__file__).resolve().parents[1]
cert_path = root / 'certificates/MCCS-HDG/BRIDGE-OPEN.json'
statement = root / 'lean/MCore/HodgeBridge/Statement.lean'

d = json.loads(cert_path.read_text())
s = statement.read_text()

assert d['HODGE_PROVED'] is False
assert d['may_export_hodge_proof'] is False
assert d['BRIDGE_PROOF'] == 'OPEN_MATHEMATICS'
assert d['BRIDGE_EXISTENCE'] == 'OPEN_MATHEMATICS'
assert d['BRIDGE_IMPLIES_ALGEBRAICITY'] == 'OPEN_MATHEMATICS'
assert d['CIRCULARITY'] is False
assert d['sorry'] is False and d['admit'] is False and d['axioms'] is False

# Source hygiene: comments are not trusted as proof, but explicit author
# placeholders/declarations are rejected in executable source.
code = '\n'.join(line.split('--',1)[0] for line in s.splitlines())
for pat in [r'\bsorry\b', r'\badmit\b', r'^\s*axiom\b']:
    if re.search(pat, code, re.M):
        raise SystemExit(f'forbidden source token: {pat}')

# Fail closed against the known circular payload shapes INSIDE the bridge
# structure.  The open implication may mention the payload only in its target.
m = re.search(r'structure ArithmeticOperatorBridge(?P<body>.*?)\n\n/-- Pointwise', s, re.S)
assert m, 'bridge structure not found'
body = m.group('body')
for token in ['ConcreteAlgebraicityPayload', 'CycleCombination', 'inCycleClassSpan', 'hodge_implies_algebraic']:
    if token in body:
        raise SystemExit(f'circular bridge field detected: {token}')

assert 'def BridgeImpliesAlgebraicity' in s
assert 'def BridgeHolds' in s
assert 'theorem hodge_of_open_bridge' in s
print('BRIDGE_CERTIFICATE_OK')
