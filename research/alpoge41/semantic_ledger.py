"""ALPOGE-41 statement-only evidence ledger; validates metadata, not mathematics."""
import argparse
import copy
import json
from pathlib import Path
import re
import unittest
from collections import Counter

from audit import ARCHIVE_BYTES, REGISTRY, SHA_PREFIX, describe, inventory


SCHEMA = 'alpoge41-semantic-v1'
DISPOSITIONS = {'UNREVIEWED', 'MATCHES_REFERENCE', 'STRONGER_CLAIM',
                'WEAKER_CLAIM', 'AMBIGUOUS', 'VACUOUS_OR_WRONG'}
CHECKS = ('quantifier_order', 'side_conditions', 'normalization',
          'custom_definitions', 'nonvacuity', 'conclusion')
REVIEW_FIELDS = ('declaration', 'mathematical_target', 'standard_reference',
                 'comparison_evidence')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(x, n=64):
    return isinstance(x, str) and re.fullmatch(f'[0-9a-f]{{{n}}}', x) is not None


def nonblank(x):
    return isinstance(x, str) and bool(x.strip())


def unique_object(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, f'duplicate JSON key: {k}')
        obj[k] = v
    return obj


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=unique_object,
                      parse_constant=lambda x: require(False, f'invalid JSON constant: {x}'))


def rows_by_file(rows):
    require(isinstance(rows, list), 'records must be a list')
    out = {}
    for row in rows:
        require(isinstance(row, dict), 'record must be an object')
        name = row.get('file')
        require(isinstance(name, str) and name in REGISTRY and name not in out,
                f'unknown or duplicate file: {name}')
        out[name] = row
    require(set(out) == set(REGISTRY), 'exactly the registered 41 files required')
    return out


def validate_inventory(receipt, archive=None):
    require(isinstance(receipt, dict) and receipt.get('schema') == 'alpoge41-v1',
            'inventory schema mismatch')
    h = receipt.get('archive_sha256')
    require(digest(h) and h.startswith(SHA_PREFIX) and receipt.get('archive_bytes') == ARCHIVE_BYTES,
            'registered archive fingerprint mismatch')
    rows = rows_by_file(receipt.get('records'))
    for name, row in rows.items():
        require(row.get('family') == REGISTRY[name] and digest(row.get('sha256')) and
                type(row.get('bytes')) is int and 0 < row['bytes'] <= 2_000_000,
                f'invalid file identity: {name}')
        require(row.get('split') == 'frontier_holdout' and row.get('proof_status') == 'NOT_SUPPLIED'
                and row.get('semantic_status') == 'UNREVIEWED', f'inventory scope mismatch: {name}')
        state = row.get('elaboration')
        require(state in ('NOT_RUN', 'PASS', 'FAIL', 'TIMEOUT'), f'unknown elaboration: {name}')
        if state in ('PASS', 'FAIL'):
            rc = row.get('returncode')
            require(type(rc) is int and (rc == 0) == (state == 'PASS') and
                    digest(row.get('diagnostic_sha256')), f'inconsistent elaboration: {name}')
        else:
            require('returncode' not in row and 'diagnostic_sha256' not in row,
                    f'unexpected elaboration fields: {name}')
    if any(r['elaboration'] != 'NOT_RUN' for r in rows.values()):
        env = receipt.get('environment')
        require(isinstance(env, dict) and digest(env.get('mathlib_commit'), 40) and
                nonblank(env.get('lean_version')) and digest(env.get('lake_manifest_sha256')) and
                digest(env.get('lean_toolchain_sha256')), 'missing pinned elaboration environment')
    if archive is not None:
        actual = {r['file']: r for r in describe(inventory(archive, h))}
        for name, row in rows.items():
            require(all(row[k] == actual[name][k] for k in ('sha256', 'bytes', 'family')),
                    f'archive member mismatch: {name}')
    return rows


def initialize(receipt):
    rows = validate_inventory(receipt)
    return {'schema': SCHEMA, 'archive_sha256': receipt['archive_sha256'],
            'records': [{'file': name, 'source_sha256': r['sha256'],
                         'semantic_status': 'UNREVIEWED', 'proof_status': 'NOT_SUPPLIED',
                         'reviews': [], 'checks': {},
                         **{field: None for field in REVIEW_FIELDS}}
                        for name, r in sorted(rows.items())]}


def validate(receipt, ledger, archive=None):
    inv = validate_inventory(receipt, archive)
    require(isinstance(ledger, dict) and set(ledger) == {'schema', 'archive_sha256', 'records'}
            and ledger['schema'] == SCHEMA and ledger['archive_sha256'] == receipt['archive_sha256'],
            'ledger schema or source mismatch')
    rows = rows_by_file(ledger['records'])
    counts = Counter()
    for name, row in rows.items():
        require(set(row) == {'file', 'source_sha256', 'semantic_status', 'proof_status',
                             'reviews', 'checks', *REVIEW_FIELDS}, f'unexpected ledger fields: {name}')
        require(row['source_sha256'] == inv[name]['sha256'], f'source hash mismatch: {name}')
        require(row['proof_status'] == 'NOT_SUPPLIED', f'frontier proof credit forbidden: {name}')
        state = row['semantic_status']
        require(state in DISPOSITIONS, f'unknown semantic disposition: {name}')
        counts[state] += 1
        if state == 'UNREVIEWED':
            require(row['reviews'] == [] and row['checks'] == {} and
                    all(row[f] is None for f in REVIEW_FIELDS), f'partial review must stay outside release ledger: {name}')
            continue
        require(inv[name]['elaboration'] == 'PASS', f'review closure requires elaboration: {name}')
        require(all(nonblank(row[f]) for f in REVIEW_FIELDS), f'incomplete review fields: {name}')
        checks = row['checks']
        require(isinstance(checks, dict) and set(checks) == set(CHECKS), f'incomplete semantic checks: {name}')
        for key, check in checks.items():
            require(isinstance(check, dict) and set(check) == {'status', 'rationale'} and
                    check['status'] in ('PASS', 'ISSUE', 'NOT_APPLICABLE') and nonblank(check['rationale']),
                    f'invalid semantic check: {name}/{key}')
        require(checks['nonvacuity']['status'] != 'NOT_APPLICABLE' and
                checks['conclusion']['status'] != 'NOT_APPLICABLE', f'essential check omitted: {name}')
        issues = any(c['status'] == 'ISSUE' for c in checks.values())
        require(issues == (state != 'MATCHES_REFERENCE'), f'disposition inconsistent with checks: {name}')
        reviews = row['reviews']
        require(isinstance(reviews, list) and len(reviews) == 2, f'two reviews required: {name}')
        for review in reviews:
            require(isinstance(review, dict) and set(review) == {'reviewer', 'report_sha256', 'source_sha256', 'disposition'}
                    and nonblank(review['reviewer']) and digest(review['report_sha256']) and
                    review['source_sha256'] == row['source_sha256'] and review['disposition'] == state,
                    f'unbound or inconsistent review: {name}')
        require(len({r['reviewer'].strip().casefold() for r in reviews}) == 2 and
                len({r['report_sha256'] for r in reviews}) == 2, f'duplicate review identity or report: {name}')
    return {'schema': SCHEMA, 'archive_rechecked': archive is not None, 'records': len(rows),
            'elaboration_pass_reported': sum(r['elaboration'] == 'PASS' for r in inv.values()),
            'semantic_evidence_complete': len(rows) - counts['UNREVIEWED'],
            'dispositions': dict(sorted(counts.items())), 'frontier_proofs_verified': 0,
            'scope': 'metadata consistency only; reviewer independence, evidence authenticity and mathematics require external verification'}


class Tests(unittest.TestCase):
    def setUp(self):
        # Artificial inventory, intentionally not a real archive or source receipt.
        self.inv = {'schema': 'alpoge41-v1', 'archive_sha256': SHA_PREFIX + '0' * (64-len(SHA_PREFIX)),
                    'archive_bytes': ARCHIVE_BYTES, 'environment': None,
                    'records': describe({n: n.encode() for n in REGISTRY})}
        self.ledger = initialize(self.inv)

    def reviewed(self):
        name = self.ledger['records'][0]['file']
        r = next(r for r in self.inv['records'] if r['file'] == name)
        r.update(elaboration='PASS', returncode=0, diagnostic_sha256='a'*64)
        self.inv['environment'] = {'mathlib_commit': 'a'*40, 'lean_version': 'synthetic',
                                   'lake_manifest_sha256': 'b'*64, 'lean_toolchain_sha256': 'c'*64}
        row = self.ledger['records'][0]
        row.update(semantic_status='MATCHES_REFERENCE', **{f: 'synthetic fixture' for f in REVIEW_FIELDS},
                   checks={k: {'status':'PASS', 'rationale':'fixture'} for k in CHECKS},
                   reviews=[{'reviewer': u, 'report_sha256': h*64, 'source_sha256': row['source_sha256'],
                             'disposition': 'MATCHES_REFERENCE'} for u,h in [('r1','d'),('r2','e')]])
        return row

    def test_blank(self):
        report = validate(self.inv, self.ledger)
        self.assertEqual(report['records'], 41)
        self.assertEqual(report['semantic_evidence_complete'], 0)
        self.assertEqual(report['frontier_proofs_verified'], 0)
        self.assertFalse(report['archive_rechecked'])

    def test_completed(self):
        self.reviewed()
        self.assertEqual(validate(self.inv, self.ledger)['semantic_evidence_complete'], 1)

    def test_incomplete_or_wrong_source(self):
        for mutation in ('omit','duplicate','hash','archive','family','inventory_omit'):
            inv, ledger = copy.deepcopy(self.inv), copy.deepcopy(self.ledger)
            if mutation == 'omit': ledger['records'].pop()
            if mutation == 'duplicate': ledger['records'][-1] = ledger['records'][0]
            if mutation == 'hash': ledger['records'][0]['source_sha256'] = 'f'*64
            if mutation == 'archive': ledger['archive_sha256'] = 'a'*64
            if mutation == 'family': inv['records'][0]['family'] = 'wrong'
            if mutation == 'inventory_omit': inv['records'].pop()
            with self.subTest(mutation=mutation), self.assertRaises(ValueError): validate(inv, ledger)

    def test_proof_credit_rejected(self):
        for status in ('PROVED','VERIFIED','SORRY','PASS'):
            self.ledger['records'][0]['proof_status'] = status
            with self.subTest(status=status), self.assertRaises(ValueError): validate(self.inv, self.ledger)

    def test_review_mutations(self):
        self.reviewed()
        for mutation in ('one_reviewer','same_reviewer','same_report','wrong_source','disagreement',
                         'no_env','returncode','bool_returncode','empty_reference','missing_check',
                         'vacuity_na','issue_with_match','unreviewed_claim','no_elaboration'):
            inv, ledger = copy.deepcopy(self.inv), copy.deepcopy(self.ledger)
            r = ledger['records'][0]
            ir = next(x for x in inv['records'] if x['file']==r['file'])
            if mutation == 'one_reviewer': r['reviews'].pop()
            if mutation == 'same_reviewer': r['reviews'][1]['reviewer'] = ' R1 '
            if mutation == 'same_report': r['reviews'][1]['report_sha256'] = r['reviews'][0]['report_sha256']
            if mutation == 'wrong_source': r['reviews'][1]['source_sha256'] = 'a'*64
            if mutation == 'disagreement': r['reviews'][1]['disposition'] = 'AMBIGUOUS'
            if mutation == 'no_env': inv['environment'] = None
            if mutation == 'returncode': ir['returncode'] = 1
            if mutation == 'bool_returncode': ir['returncode'] = False
            if mutation == 'empty_reference': r['standard_reference'] = ' '
            if mutation == 'missing_check': r['checks'].pop('conclusion')
            if mutation == 'vacuity_na': r['checks']['nonvacuity']['status'] = 'NOT_APPLICABLE'
            if mutation == 'issue_with_match': r['checks']['normalization']['status'] = 'ISSUE'
            if mutation == 'unreviewed_claim': r['semantic_status'] = 'UNREVIEWED'
            if mutation == 'no_elaboration':
                ir['elaboration'] = 'NOT_RUN'
                ir.pop('returncode'); ir.pop('diagnostic_sha256')
            with self.subTest(mutation=mutation), self.assertRaises(ValueError): validate(inv, ledger)

    def test_issue_disposition(self):
        r = self.reviewed()
        r['semantic_status'] = 'VACUOUS_OR_WRONG'
        r['checks']['nonvacuity']['status'] = 'ISSUE'
        for review in r['reviews']: review['disposition'] = 'VACUOUS_OR_WRONG'
        self.assertEqual(validate(self.inv, self.ledger)['dispositions']['VACUOUS_OR_WRONG'], 1)

    def test_duplicate_key(self):
        with self.assertRaises(ValueError): json.loads('{"proof_status":"PROVED","proof_status":"NOT_SUPPLIED"}', object_pairs_hook=unique_object)

    def test_archive_recheck_fails(self):
        with self.assertRaises(ValueError): validate(self.inv, self.ledger, b'not an archive')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--self-test', action='store_true')
    p.add_argument('--inventory', type=Path)
    p.add_argument('--ledger', type=Path)
    p.add_argument('--archive', type=Path, help='recheck original archive and member hashes')
    p.add_argument('--init', action='store_true', help='write new ledger, refusing overwrite')
    a = p.parse_args()
    if a.self_test:
        return int(not unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Tests)).wasSuccessful())
    if not (a.inventory and a.ledger): p.error('--inventory and --ledger required')
    inv = read_json(a.inventory)
    archive = a.archive.read_bytes() if a.archive else None
    if a.init:
        ledger = initialize(inv)
        report = validate(inv, ledger, archive)
        with a.ledger.open('x', encoding='utf-8') as f:
            json.dump(ledger, f, indent=2, sort_keys=True)
            f.write('\n')
    else:
        report = validate(inv, read_json(a.ledger), archive)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
