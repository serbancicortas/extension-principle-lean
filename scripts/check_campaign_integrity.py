#!/usr/bin/env python3
"""Read-only identity and placeholder guard for the approved byte-hash campaign.

This is not a mathematical audit or a proof-status updater. Compiled exact-type
and axiom checks plus independent review remain required before PROVED.
"""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MANIFEST_HASHES = {
    'frozen-statement-manifest.json': 'f7bbe9ed4a39787acedfcdfeb6975019cf52fe1a9506397ef61d7fbb95700d9f',
    'frozen-keystone-manifest.json': '7f2afeedd1f5b2fc0a4d75919079a6a66864bb38130fd2e1b7d512f8d84d347a',
}

def digest(data):
    return hashlib.sha256(data).hexdigest()


def require_hash(path, expected):
    actual = digest((ROOT / path).read_bytes())
    if actual != expected:
        raise RuntimeError(f'frozen identity mismatch: {path}: {actual} != {expected}')


def main():
    require_hash("bounded-blueshift-extension.pdf",
                 "a4851446e976379a3fbbe12695836872225263b83120e571c23e349feb1081da")
    artifacts = {}
    declarations = 0
    for mf, expected in MANIFEST_HASHES.items():
        require_hash(mf, expected)
        manifest = json.loads((ROOT / mf).read_text())
        require_hash(manifest['source']['path'], manifest['source']['sha256'])
        graph = manifest.get('reviewed_dependency_graph')
        if graph:
            require_hash(graph['path'], graph['sha256'])
        for artifact in manifest['artifacts']:
            path = artifact['path']
            require_hash(path, artifact['sha256'])
            artifacts[path] = artifact['sha256']
            lines = (ROOT / path).read_text().splitlines()
            for declaration in artifact.get('declarations', []):
                start, end = declaration['lines']
                raw = '\n'.join(lines[start - 1:end]).rstrip().encode()
                if digest(raw) != declaration['declaration_sha256']:
                    raise RuntimeError(f'declaration mismatch: {declaration["export"]}')
                declarations += 1
        for target in manifest['targets']:
            start, end = target['lines']
            lines = (ROOT / target['path']).read_text().splitlines()
            raw = '\n'.join(lines[start - 1:end]).rstrip().encode()
            if digest(raw) != target['declaration_sha256']:
                raise RuntimeError(f'target declaration mismatch: {target["export"]}')
    # A local lexer avoids depending on machine-specific installed skill links.
    def code_mask(text):
        out = list(text)
        i = 0
        while i < len(text):
            start = i
            if text.startswith('--', i):
                end = text.find('\n', i)
                i = len(text) if end < 0 else end
            elif text.startswith('/-', i):
                depth = 1
                i += 2
                while i < len(text) and depth:
                    if text.startswith('/-', i):
                        depth += 1
                        i += 2
                    elif text.startswith('-/', i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
            elif text[i] == '"':
                i += 1
                while i < len(text):
                    if text[i] == "\\":
                        i += 2
                    elif text[i] == '"':
                        i += 1
                        break
                    else:
                        i += 1
            else:
                i += 1
                continue
            for j in range(start, min(i, len(out))):
                if out[j] != '\n':
                    out[j] = ' '
        return ''.join(out)
    banned = re.compile(r'\b(?:sorry|admit|sorryAx|axiom|opaque)\b|(?m:^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*constant\b)')
    placeholders = re.compile(r'(?m)^\s*(?:def|abbrev)\s+\w+[^\n]*:=\s*True\s*$')
    proof_files = list((ROOT / 'ExtensionPrinciple/Proofs').glob('**/*.lean'))
    for file in proof_files:
        code = code_mask(file.read_text())
        if banned.search(code) or placeholders.search(code):
            raise RuntimeError(f'forbidden declaration or placeholder: {file.relative_to(ROOT)}')
    providers = json.loads((ROOT / 'proof-campaign-provider-hashes.json').read_text())
    for path, expected in providers.items():
        require_hash(path, expected)
    completion = json.loads((ROOT / 'proof-campaign-completion.json').read_text())
    if completion['state'] != 'COMPLETE' or completion['frozen_targets_proved'] != 10:
        raise RuntimeError('completion record does not certify all ten targets')
    for node, entry in completion['target_seals'].items():
        require_hash(entry['path'], entry['sha256'])
        seal = json.loads((ROOT / entry['path']).read_text())
        if seal['state'] != 'PROVED':
            raise RuntimeError(f'target not proved: {node}')
        require_hash(seal['provider_module'], seal['provider_module_sha256'])
        require_hash(seal['target_module'], seal['target_module_sha256'])
        review = seal.get('independent_review', seal.get('independent_audit'))
        if not review or not review['verdict'].startswith('PASS'):
            raise RuntimeError(f'independent review missing: {node}')
        reviewed = review.get('provider_sha256', review.get('reviewed_provider_sha256'))
        if reviewed != seal['provider_module_sha256']:
            raise RuntimeError(f'review hash mismatch: {node}')
        if 'audit_path' in review:
            require_hash(review['audit_path'], review['audit_sha256'])
    print(f'PASS: both manifests, {len(artifacts)} frozen modules, all target/declaration hashes, TeX/PDF sources and graph.')
    print(f'PASS: {len(providers)} accepted provider hashes, ten compiled target seals and independent review certificates.')
    print(f'PASS: placeholder scan of {len(proof_files)} provider modules. No mathematical closure inferred from hashes alone.')

if __name__ == '__main__':
    main()
