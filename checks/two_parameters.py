"""Check the exact polynomial identities in Theorem 6.1 coefficient by coefficient."""
from collections import Counter


def verify(n, k, q, p, w):
    assert len(set(q)) == len(q) and len(set(p)) == len(p)
    assert min(q) == min(p) == 0
    a = Counter()
    for i in q:
        a[i] += 1
        a[i+1] -= 1
        a[i+k] += 1
        a[i+n] += 1
    # Subtract (3-t)W. Counter equality treats missing values as zero in Python 3.10+.
    universal = a == Counter(p)
    assert universal == (not w)
    for i in w:
        a[i] -= 3
        a[i+1] += 1
    assert a == Counter(p), (k, n)
    assert sum(3**i for i in p) == (3**n + 3**k - 2) * sum(3**i for i in q)


def check():
    pairs = boundary = 0
    for n in range(2, 170):
        verify(n, 1, [0], [0, n], [])
        for k in range(2, n // 2 + 1):
            verify(n, k, list(range(k)), [0, *range(k+1, 2*k), *range(n, n+k)], [])
            if n > 2*k:
                q = [*range(k), n-1, n+k-1]
                p = [0, *range(k+1, 2*k), n-1, *range(n+1, n+k-1),
                     n+2*k-1, 2*n-1, 2*n+k-1]
                w = [n+k-1]
            else:
                q = [*range(k+1), 2*k, 3*k, 4*k-1]
                p = [0, k, *range(k+2, 2*k), *range(2*k+1, 3*k),
                     4*k-1, 4*k, 5*k-1, 5*k, 6*k-1]
                w = [2*k, 3*k]
                boundary += 1
            verify(n, k, q, p, w)
            pairs += 1
    print(f"Checked k=1 for 168 exponents and both constructions for {pairs} pairs, including {boundary} boundary cases.")


if __name__ == "__main__":
    check()
