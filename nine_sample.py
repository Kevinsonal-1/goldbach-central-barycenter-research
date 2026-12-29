"""Small, exact sanity checks of the shifted geometry used in NineResult."""
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from row_sample import primes


def run():
    scales = (32, 64, 128, 256)
    prime = primes(20*max(scales))
    lines = ['t,n,e,j,prime_positions,tested_positions,nonempty_seats,distinct_solutions,prime_complements']
    total = Counter()
    for t in scales:
        for n in range(8*t, 10*t, 2):
            j = 4 if n % 3 == 0 else 3
            residue = 2 if n % 3 == 1 else 1
            for e in (0, 1):
                m = 2*n + 2*e
                center = [q for q in range(6*t+1,7*t+1) if prime[q] and prime[m-q]]
                c = Counter()
                for p in range(3*t+3,3*t+3+t//2):
                    if not prime[p]:
                        continue
                    c['all'] += 1
                    if p % 3 != residue:
                        continue
                    y = 4*p+2*e+2*j-6
                    assert y < m and 12*t <= y <= 14*t+16
                    assert m % 3 == 0 or m % 3 == y % 3
                    assert n <= 4*p <= 3*n and 2*p < n and gcd(n-p,6) == 1
                    hits = full = 0
                    for q in center:
                        r = y-q
                        assert m <= 4*r <= 3*m
                        if r == q or not prime[r] or not prime[m-r]:
                            continue
                        hits += 1
                        full += len({q, m-q, r, m-r}) == 4
                    assert hits <= full+3
                    c['tested'] += 1
                    c['nonempty'] += hits > 0
                    c['distinct'] += full
                    c['dual'] += bool(full) and prime[n-p]
                total.update(c)
                lines.append(','.join(map(str, (t,n,e,j,c['all'],c['tested'],c['nonempty'],
                                                 c['distinct'],c['dual']))))
    Path(__file__).with_suffix('.csv').write_text('\n'.join(lines)+'\n',encoding='utf-8')
    print('Scales', scales, 'row-branch cases', len(lines)-1)
    print('Eligible prime positions checked',total['tested'],'with nonempty seats',total['nonempty'])
    print('Distinct ordered solutions',total['distinct'],'positions with prime complement and solution',total['dual'])
    print('Checks apply to these finite samples only. No claim of eventual thresholds or uniformity.')


if __name__ == '__main__':
    run()

