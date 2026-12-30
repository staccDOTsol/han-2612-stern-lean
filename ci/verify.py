"""Run from the checkout root with python3 -I -B ci/verify.py."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PIN = 'leanprover/lean4:v4.37.1'
CONTRACT = 'ci/contract.json'
WORKFLOW = '.github/workflows/lean-and-companion-ci.yml'
MANIFEST = Path('SHA256SUMS.txt')
PROOFS = ('Han2612Stern.lean', 'Han2612Border.lean', 'ci/Spec.lean')
SOURCES = {'scan_h1.cpp', 'check_hankel.py'}
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
PRIMES = (1000000007, 1000000009, 998244353)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    obj = {}
    for key, val in pairs:
        require(key not in obj, f'duplicate key {key}')
        obj[key] = val
    return obj


def walk_error(error):
    raise error


def integrity():
    files = set()
    for directory, dirs, names in os.walk('.', onerror=walk_error):
        if directory == '.':
            # .git is a file in linked worktrees and a directory in normal checkouts.
            dirs[:] = [d for d in dirs if d != '.git']
            names = [n for n in names if n != '.git']
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f'unexpected symlink {path}')
        for name in names:
            path = Path(directory, name)
            require(path.is_file(), f'non-file {path}')
            files.add(str(path))
    data = MANIFEST.read_bytes()
    require(data.endswith(b'\n') and b'\r' not in data, 'expected LF manifest')
    listed = set()
    for line in data.decode('utf-8')[:-1].split('\n'):
        match = re.fullmatch(r'[0-9a-f]{64}  ([A-Za-z0-9_./-]+)', line)
        require(match, f'bad manifest line {line!r}')
        path = match[1]
        require(path in files and path not in listed and path != MANIFEST.name,
                f'noncanonical, duplicate or missing file {path}')
        listed.add(path)
    missing = files - listed - {MANIFEST.name}
    require(not missing, f'unlisted files {sorted(missing)}')
    required = {WORKFLOW, CONTRACT, 'ci/verify.py', 'lean-toolchain', 'README.md',
                'FINDINGS.md', 'LICENSE', 'P1_FIX_RESULT.md'}
    require(required <= listed, f'missing files {sorted(required - listed)}')
    programs = {f for f in listed if f.endswith(('.lean', '.py', '.cpp', '.cc', '.cxx'))}
    require(programs == set(PROOFS) | SOURCES | {'ci/verify.py'}, 'source inventory changed')
    subprocess.run(['sha256sum', '--check', '--strict', MANIFEST], check=True)
    return data


# Inspect the new .oleans directly. Only the temporary probe imports Lean.
# Its coefficient data are for comparison with the companions, never for proofs.
PROBE = r"""
import Lean
import ci.Spec
open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Array Json := #[]
  let mut locks : Nat := 0
  for mod in #[`Han2612Stern, `Han2612Border, `ci.Spec] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let mut rows : Array Json := #[]
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let info ← getConstInfo name
      if info.isUnsafe then throwError "unsafe constant {name}"
      match info with
      | .axiomInfo _ => throwError "custom axiom {name}"
      | .thmInfo thm =>
        let axs ← collectAxioms name
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unapproved axiom {ax} in {name}"
        rows := rows.push (toJson (name.toString, axs.map fun a => a.toString))
        if name.getPrefix == `Spec.Stern || name.getPrefix == `Spec.Border then
          let ns := if name.getPrefix == `Spec.Stern then `Han2612Stern else `Han2612Border
          let target ← getConstInfo (ns ++ name.getString!.toName)
          unless target.type == thm.type do throwError "statement drift at {name}"
          locks := locks + 1
      | _ => pure ()
    modules := modules.push (toJson (mod.toString, rows))
  unless locks == 24 do throwError "expected 24 statement locks, got {locks}"
  IO.FS.writeFile "observed.json" (Json.arr modules).compress

run_cmd do
  let s := (List.range 801).map Han2612Stern.stern
  unless s == (List.range 801).map Han2612Border.stern do throwError "Stern mismatch"
  let d := (List.range 231).map Han2612Border.dInt
  let b := (List.range 116).map Han2612Border.b0Int
  IO.FS.writeFile "coefficients.json" (Json.arr #[toJson s, toJson d, toJson b]).compress
"""


def check_source(path):
    text = Path(path).read_text(encoding='utf-8')
    if path == 'ci/Spec.lean':
        imports = 'import Han2612Stern\nimport Han2612Border\n'
        require(text.startswith(imports), f'unexpected imports in {path}')
        text = text[len(imports):]
    # These three small, reviewed files reserve these tokens even in comments.
    forbidden = re.search(
        r'\b(import|sorry|sorryAx|admit|native_decide|axiom|unsafe|extern|'
        r'set_option|run_cmd|implemented_by|ofReduceBool|ofReduceNat)\b', text)
    if forbidden:
        raise SystemExit(f'{path} contains forbidden token {forbidden[0]}')


def compile_proofs(proofs, temp):
    require(isinstance(proofs, dict) and set(proofs) == set(PROOFS), 'wrong proof inventory')
    build = temp / 'build'
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN)
    version = subprocess.check_output(['lean', '--version'], env=env, text=True, timeout=60)
    require(version.startswith('Lean (version 4.37.1,'), f'wrong Lean version {version}')
    print(version, end='', flush=True)
    lean = ['lean', '-DwarningAsError=true', '-DautoImplicit=false']
    for path in PROOFS:
        check_source(path)
        dest = build / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, dest)
        subprocess.run([*lean, '-o', path[:-5] + '.olean', path],
                       cwd=build, env=env, check=True, timeout=1200)
    probe = temp / 'BackfillAudit.lean'
    probe.write_text(PROBE, encoding='utf-8')
    subprocess.run([*lean, probe.name], cwd=temp, env=env, check=True, timeout=240)
    modules = unique(json.loads((temp / 'observed.json').read_bytes()))
    for path, expected in proofs.items():
        require(isinstance(expected, dict) and expected, f'empty or invalid contract for {path}')
        observed = unique(modules.pop(path[:-5].replace('/', '.')))
        for name in sorted(observed.keys() | expected.keys()):
            actual, wanted = observed.get(name), expected.get(name)
            require(isinstance(wanted, list) and len(set(wanted)) == len(wanted)
                    and set(wanted) <= STANDARD and actual is not None
                    and sorted(actual) == sorted(wanted),
                    f'{path} {name} expected {wanted}, observed {actual}')
        print(f'{path} exact axiom sets matched for {len(observed)} theorems', flush=True)
    require(not modules, f'unexpected modules {list(modules)}')
    return json.loads((temp / 'coefficients.json').read_bytes())


def run_companion(test, temp):
    require(test.keys() == {'source', 'args', 'stderr', 'stdout_sha256', 'stdout_lines', 'summary'}
            and test['args'] == [] and test['stderr'] == '', 'invalid companion contract')
    src = test['source']
    shutil.copyfile(src, temp / src)
    if src == 'scan_h1.cpp':
        binary = temp / 'scan_h1'
        subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra', '-Werror',
                        src, '-o', binary], cwd=temp, check=True, timeout=240)
        command = [binary]
    else:
        command = [sys.executable, '-I', '-B', src]

    def run(args):
        return subprocess.run([*command, *args], cwd=temp, capture_output=True,
                              timeout=300, stdin=subprocess.DEVNULL)

    bad = run(['--unexpected'])
    usage = f'usage: {Path(command[-1]).name}\n'.encode()
    require((bad.returncode, bad.stdout, bad.stderr) == (2, b'', usage),
            f'{src} failed argument rejection')
    result = run(test['args'])
    require(result.returncode == 0 and not result.stderr,
            f'{src} exit {result.returncode} stderr {result.stderr[-2000:]!r}')
    digest = sha256(result.stdout).hexdigest()
    lines = result.stdout.decode('utf-8').split('\n')
    require(lines.pop() == '' and len(lines) == test['stdout_lines'], f'{src} line count')
    summary = test['summary']
    require(isinstance(summary, list) and summary and lines[-len(summary):] == summary,
            f'{src} unexpected summary {lines[-len(summary):]}')
    require(digest == test['stdout_sha256'], f'{src} stdout SHA-256 mismatch, observed {digest}')
    print(f'{src} {len(lines)} lines, {len(result.stdout)} bytes, sha256 {digest}')
    print(*summary, sep='\n', flush=True)
    return lines[:-len(summary)]


def compare(outputs, coefficients):
    cpp, py = outputs['scan_h1.cpp'], outputs['check_hankel.py']
    require(len(cpp) == 801 and len(py) == 403, 'wrong data row counts')
    stern, d, border = coefficients
    for tag, values, size, row in [('stern', stern, 801, py[0]), ('dInt', d, 231, py[-2]),
                                   ('b0Int', border, 116, py[-1])]:
        require(len(values) == size and row == tag + ' ' + ' '.join(map(str, values)),
                f'{tag} disagrees with Lean')
    require(cpp[0] == py[0], 'C++ Stern sequence disagrees with Lean')
    exact = {}
    for n, row in enumerate(py[1:-2], 1):
        label, index, h1, h2 = row.split()
        require((label, index) == ('exact', str(n)), f'exact order {n} missing')
        exact[1, n], exact[2, n] = int(h1), int(h2)
    candidates = []
    compared = 0
    for i, row in enumerate(cpp[1:]):
        n, shift = i // 2 + 1, i % 2 + 1
        label, a, b, *raw = row.split()
        require((label, a, b) == ('residue', str(shift), str(n)) and len(raw) == 3,
                f'missing residue H{shift}({n})')
        residues = list(map(int, raw))
        if not any(residues):
            candidates.append((shift, n))
        for p, r in zip(PRIMES, residues):
            require(0 <= r < p, f'bad residue mod {p}')
            require(r == exact[shift, n] % p, f'H{shift}({n}) mismatch mod {p}')
            compared += 1
    require(compared == 2400 and candidates == [(1, 4), (2, 7)]
            and all(exact[key] == 0 for key in candidates), 'coverage or zero mismatch')
    print(f'Lean data matched, {compared} modular residues matched exact determinants', flush=True)


def main():
    require(len(sys.argv) == 1, 'usage: python3 -I -B ci/verify.py')
    before = integrity()
    try:
        require(Path('lean-toolchain').read_bytes() == (PIN + '\n').encode(), 'wrong Lean pin')
        contract = json.loads(Path(CONTRACT).read_bytes(), object_pairs_hook=unique)
        require(contract.keys() == {'proofs', 'smoke'}, 'invalid contract keys')
        tests = contract['smoke']
        require(isinstance(tests, list) and len(tests) == len(SOURCES)
                and {t['source'] for t in tests} == SOURCES, 'wrong companion inventory')
        with tempfile.TemporaryDirectory() as scratch:
            temp = Path(scratch)
            coefficients = compile_proofs(contract['proofs'], temp)
            outputs = {test['source']: run_companion(test, temp) for test in tests}
            compare(outputs, coefficients)
    finally:
        require(integrity() == before, 'manifest changed during verification')


if __name__ == '__main__':
    main()
