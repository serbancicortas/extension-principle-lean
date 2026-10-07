#!/usr/bin/env python3
"""Serialized two-CPU build and exact-type/axiom verification of all ten targets.

Temporary Lean input and verbose outputs stay on scratch. This script neither
changes frozen files nor updates proof-status certificates.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
NODES = ['P03', 'P05', 'P06', 'P11', 'P15', 'P17', 'P18', 'P21', 'R-decay', 'R-joint']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--evidence-dir', type=Path,
                        default=Path('/scratch/sc8152/extension-principle-lean/backup-verification'))
    args = parser.parse_args()
    evidence = args.evidence_dir.resolve()
    if not str(evidence).startswith('/scratch/sc8152/'):
        raise RuntimeError('Verification evidence must stay under /scratch/sc8152')
    evidence.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, 'scripts/check_campaign_integrity.py'], cwd=ROOT, check=True)
    providers = json.loads((ROOT / 'proof-campaign-provider-hashes.json').read_text())
    modules = [path[:-5].replace('/', '.') for path in sorted(providers)]
    build = ['bash', 'scripts/lake.sh', 'build', 'ExtensionPrinciple', *modules]
    with (evidence / 'build.log').open('w') as output:
        subprocess.run(build, cwd=ROOT, stdout=output, stderr=subprocess.STDOUT, check=True)
    seals = [json.loads((ROOT / f'proof-campaign-seal-{node}.json').read_text()) for node in NODES]
    text = '\n'.join('import ' + seal['provider_module'][:-5].replace('/', '.') for seal in seals)
    text += '\nset_option pp.all true\n'
    for seal in seals:
        node = seal['node']
        if node in ['P11', 'P15', 'P17']:
            typ = seal['target']
        else:
            binders = ('∀ {ui : ℝ} {F : ExtensionPrinciple.NullFields}, '
                       if node == 'P18' else '∀ (ui : ℝ) (F : ExtensionPrinciple.NullFields), ')
            typ = binders + seal['target'] + ' ui F'
        text += f"#check ({seal['provider']} : {typ})\n#print axioms {seal['provider']}\n"
    probe = evidence / 'exact-targets.lean'
    probe.write_text(text)
    command = ['bash', 'scripts/lake.sh', 'env', 'lean', '-j2', str(probe)]
    with (evidence / 'axioms.log').open('w') as output:
        subprocess.run(command, cwd=ROOT, stdout=output, stderr=subprocess.STDOUT, check=True)
    output = (evidence / 'axioms.log').read_text()
    closures = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", output, re.S)
    if len(closures) != len(seals) or {name for name, _ in closures} != {s['provider'] for s in seals}:
        raise RuntimeError('Missing target axiom closure')
    axioms = {}
    for name, closure in closures:
        names = {re.sub(r'\.\{[^}]*\}', '', name.strip()) for name in closure.split(',') if name.strip()}
        if not names <= ALLOWED_AXIOMS:
            raise RuntimeError(f'Forbidden axioms for {name}: {names}')
        axioms[name] = sorted(names)
    subprocess.run([sys.executable, 'scripts/check_campaign_integrity.py'], cwd=ROOT, check=True)
    result = {'status': 'PASS', 'built_provider_modules': len(providers),
              'exact_frozen_targets': len(seals), 'axiom_closures': axioms,
              'build_exit': 0, 'lean_exit': 0, 'parallelism': 2,
              'probe_sha256': hashlib.sha256(probe.read_bytes()).hexdigest(),
              'axiom_output_sha256': hashlib.sha256((evidence / 'axioms.log').read_bytes()).hexdigest()}
    (evidence / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
    print(f"PASS: full library plus {len(providers)} providers; all ten exact targets; permitted axioms only.")


if __name__ == '__main__':
    main()
