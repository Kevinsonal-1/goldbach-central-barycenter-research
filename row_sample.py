"""Finite checks of the *exact* identities for RowEight. No asymptotic inference."""
from math import isqrt
from pathlib import Path


def primes(limit):
    bits = bytearray(b'\x01') * (limit + 1)
    bits[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if bits[p]:
            bits[p * p::p] = bytes((limit - p*p)//p + 1)
    return bits


def run():
    start, stop = 4096, 4160
    prime = primes(2 * stop)
    total_checks = total_pairs = whole_centers = 0
    fields = ['n', 'e', 'm', 'central_pairs', 'energy', 'exact_centers',
              'centers_with_prime_p', 'centers_with_both_parents_prime']
    lines = [','.join(fields)]
    for n in range(start, stop, 2):
        for e in (0, 1):
            m = 2 * n + 2 * e
            labels = [q for q in range((m+3)//4, (3*m)//4+1)
                      if prime[q] and prime[m-q]]
            a = len(labels)
            assert all(m-q in labels for q in labels)
            count = [0] * (2*m+1)
            full = [0] * (2*m+1)
            for q in labels:
                for r in labels:
                    y = q+r
                    count[y] += 1
                    full[y] += len({q, m-q, r, m-r}) == 4
            assert sum(count) == a*a
            assert all(y == m or count[y] <= full[y] + 3 for y in range(2*m+1))
            energy = sum(v*v for v in count)
            total_pairs += a*a
            for d in range(1, m+1):
                strip = range(m % d, 2*m+1, d)
                assert d * len(strip) <= 3*m
                assert a*a <= d * sum(count[y] for y in strip)
                ample = [y for y in strip if a*a <= 6*m*count[y]]
                assert a*a <= 2*d*sum(count[y] for y in ample)
                assert a**4 <= 4*d*d*len(ample)*energy
                if d % 4 == 0:
                    for y in ample:
                        if y == m or count[y] < 8:
                            continue
                        p = (y-2*e)//4
                        assert 4*p+2*e == y and n <= 4*p <= 3*n
                        assert p != n//2 and (p-n//2) % (d//4) == 0
                        assert count[y] <= 2*full[y]
                total_checks += 1
            exact = [p for p in range(n) if full[4*p+2*e] > 0]
            assert n//2 not in exact
            assert all(n <= 4*p <= 3*n for p in exact)
            hits = sum(prime[p] for p in exact)
            dual = sum(prime[p] * prime[n-p] for p in exact)
            whole_centers += len(exact)
            lines.append(','.join(map(str, (n,e,m,a,energy,len(exact),hits,dual))))
    Path(__file__).with_suffix('.csv').write_text('\n'.join(lines)+'\n', encoding='utf-8')
    print(f'Even n from {start} to {stop-2}, both e. Rows {len(lines)-1}.')
    print(f'Ordered central pairs checked {total_pairs}, row-modulus cases {total_checks}.')
    print(f'Four-distinct-prime integer centers {whole_centers}.')
    print('All finite identities passed. No test of eventual thresholds or universal validity.')


if __name__ == '__main__':
    run()

