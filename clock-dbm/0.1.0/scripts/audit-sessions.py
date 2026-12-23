"""Reconstruct every generated root with Why3, then check each session tree."""
import hashlib, json, pathlib, re, subprocess, sys

root = pathlib.Path(sys.argv[1]).resolve()
prefix = pathlib.Path.home() / '.local/share/creusot-v0.14.0'
def require(condition, message):
    if not condition:
        raise RuntimeError(message)
def closed(node):
    if not isinstance(node, dict):
        return False
    if isinstance(node.get('prover'), str) and node['prover']:
        return True
    children = node.get('children')
    return bool(node.get('tactic')) and isinstance(children, list) and bool(children) and all(map(closed, children))
targets = []
comas = sorted(root.rglob('*.coma'))
require(comas, 'No generated Coma files')
for coma in comas:
    cmd = [str(prefix / 'data/bin/why3'), 'prove', '-C', str(prefix / 'data/creusot_why3.conf'), '-L', str(prefix / 'data/share/why3find/packages/creusot'), str(coma)]
    output = subprocess.run(cmd, capture_output=True, text=True, check=True, timeout=60).stdout
    roots, theory = set(), None
    for line in output.splitlines():
        match = re.match(r'^theory (\S+)$', line)
        if match:
            theory = match[1]
        match = re.match(r'^  goal (\S+)\s*:', line)
        if match:
            require(theory, 'Goal without theory')
            name = theory + '.' + match[1]
            require(name not in roots, 'Duplicate root')
            roots.add(name)
    session = coma.with_suffix('') / 'proof.json'
    require(session.is_file(), f'Missing session: {coma}')
    proofs = json.loads(session.read_text())['proofs']
    actual = {theory + '.' + name: node for theory, vcs in proofs.items() for name, node in vcs.items()}
    require(set(actual) == roots, f'Root mismatch: {coma}')
    require(all(map(closed, actual.values())), f'Open goal: {coma}')
    targets.append({'coma': str(coma.relative_to(root)), 'sha256': hashlib.sha256(coma.read_bytes()).hexdigest(), 'session_sha256': hashlib.sha256(session.read_bytes()).hexdigest(), 'roots': sorted(roots)})
total = sum(len(t['roots']) for t in targets)
require(total > 0, 'Zero total goals')
require(set(root.rglob('proof.json')) == {p.with_suffix('') / 'proof.json' for p in comas}, 'Unexpected session inventory')
print(json.dumps({'status': 'pass', 'root_reconstruction': 'Why3 prove without prover', 'coma_files': len(targets), 'root_goals': total, 'targets': targets}, indent=2))
