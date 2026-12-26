import unittest
from migration_multi import simulate,report

class MultiFailure(unittest.TestCase):
    def test_conservation(self):
        for rows in report()['scenarios'].values():
            for row in rows:
                self.assertEqual(sum(row['stock'].values()),100000)
                self.assertLessEqual(row['migrated'],4219)
    def test_successive_failure(self):
        rows=report()['scenarios']['hash_survives']
        self.assertEqual(rows[2]['exposed'],40000)
        self.assertEqual(rows[5]['exposed'],78905)
        self.assertEqual(rows[-1]['stock']['hash'],21095)
    def test_destination_failure(self):
        rows=report()['scenarios']['hash_fails_later']
        self.assertEqual(rows[8]['exposed'],100000)
        self.assertEqual(rows[-1]['migrated'],0)
    def test_repeat_failure(self):
        rows=simulate({'ec':1},{0:['ec'],1:['ec']},[1,1])
        self.assertEqual(rows[-1]['exposed'],1)
if __name__=='__main__': unittest.main()
