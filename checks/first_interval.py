"""Independent carry-only search. All arithmetic is exact."""
from collections import deque
from fractions import Fraction


def admissible(n):
    while n % 3 == 0:
        n //= 3
    return n % 3 == 1


def clean(n):
    while n:
        n, b = divmod(n, 3)
        if b == 2:
            return False
    return True


def witness_length(m):
    # Removing a factor of three preserves every witness.
    while m % 3 == 0:
        m //= 3
    if m % 3 != 1:
        return None
    # The first nonzero input digit can be taken to be the units digit.
    queue = deque([(m // 3, 1)])
    seen = set()
    while queue:
        carry, length = queue.popleft()
        if carry in seen:
            continue
        if clean(carry):
            return length
        seen.add(carry)
        for total in (carry, carry + m):
            if total % 3 != 2:
                queue.append((total // 3, length + 1))
    return None


def ones(n):
    count = 0
    while n:
        n, digit = divmod(n, 3)
        count += digit == 1
    return count


def sample_projection():
    states = {(9, 12)}
    sizes = []
    for i in range(6):
        sizes.append((len({d for d, c in states}), len(states)))
        states |= {(d // 3 + 9 * a, (c + 37 * a) // 3)
                   for d, c in states for a in (0, 1) if (c + 37 * a) % 3 != 2}
    assert sizes == [(1, 1), (3, 3), (5, 5), (7, 7), (7, 8), (8, 9)]
    print("M = 37, (words, states)", sizes)


def first_intervals():
    checked = 0
    print("scale   integers   quotients   maximum shortest input length")
    for k in range(1, 11):
        q = 3**k
        count = longest = 0
        for r in range((q + 1) // 2):
            m = q + r
            length = witness_length(m)
            assert bool(length) == admissible(m)
            if length:
                count += 1
                longest = max(longest, length)
                assert length <= 2**k - 1
            assert 2 * (count - 1) == r + ones(r)
            checked += 1
        assert 4 * count == q + 2 * k + 3
        print(f"{k:5} {(q + 1) // 2:10} {count:11} {longest:15}", flush=True)
    print("First-interval tests passed for", checked, "integers")


def global_counts():
    limit = 3**8 - 1
    mc = [0]
    sporadic = 0
    q, k = 1, 0
    scale = 1
    for m in range(1, limit + 1):
        if m == 3 * scale:
            scale *= 3
        gap = 3 * scale <= 2 * m <= 4 * scale
        found = witness_length(m) is not None
        candidate = admissible(m) and not gap
        assert not found or candidate
        mc.append(mc[-1] + int(found))
        sporadic += int(candidate and not found)
        assert 8 * mc[m] >= m
        if m >= 2:
            if m >= 6 * q:
                q *= 3
                k += 1
            n = min(m, (9 * q - 1) // 2)
            assert 8 * (mc[m] + sporadic) == 4 * (n + ones(n)) - (3*q - 1) + 2*(k+1)**2
    for k in range(8):
        q = 3**k
        assert mc[3*q // 2] == mc[2*q]
        f = lambda x: Fraction(mc[int(x)], x)
        delta = f(Fraction(3*q, 2)) - (f(q) + 2*f(2*q)) / 3
        assert delta == Fraction(q + 2*k - 1, 12*q)
    print(f"Envelope checked up to {limit}, quotients = {mc[-1]}, sporadic exceptions = {sporadic}")
    print("Three-point identity checked for k = 0,...,7")


if __name__ == "__main__":
    sample_projection()
    first_intervals()
    global_counts()
