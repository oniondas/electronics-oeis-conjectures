#!/usr/bin/env python3
"""Numerical checks of the statements proved in proofs/digital-logic-and-codes.md (small ranges, a few
seconds).  Each check computes the sequence from its OEIS definition and compares
it with the theorem.  The longer runs quoted in the paper were done with the same
definitions and larger bounds."""
import itertools
import random


def rank_gf2(vals):
    basis = []
    for v in vals:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def in_span(basis, v):
    for b in basis:
        v = min(v, v ^ b)
    return v == 0


# --- A359506..A359509 -------------------------------------------------------
def a359506(n):
    basis, m = [], n
    while True:
        m += 1
        v = m
        for b in sorted(basis, reverse=True):
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
        if in_span(sorted(basis, reverse=True), n):
            return m


def check_a359509(N=4000):
    for n in range(1, N):
        m = a359506(n)
        s = ((n + 1) & -(n + 1)).bit_length() - 1
        if (n + 1) & n == 0:            # n = 2^s - 1
            assert m == 2 ** s + 2 ** (s - 1)
            k = s - 1
        else:
            assert m == n + 2 ** (s + 1) + 1
            k = s + 1
        assert m - n == 2 ** k + 1
        J = list(range(n + 1, m + 1))
        assert rank_gf2(J) == k + 2
    data = [1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 16, 1, 2, 1, 16, 1, 2, 1, 16, 1, 2, 1, 2048]
    for n in range(1, len(data)):
        m = a359506(n)
        J = range(n + 1, m + 1)
        cnt = sum(1 for r in range(len(J) + 1) for T in itertools.combinations(J, r)
                  if (lambda x: x)(eval_xor(T)) == n)
        assert cnt == data[n]


def eval_xor(T):
    x = 0
    for t in T:
        x ^= t
    return x


# --- A050602 ----------------------------------------------------------------
def A050602(x, y):
    k = 0
    while x & y:
        x, y = x ^ y, 2 * (x & y)
        k += 1
    return k


def longest_carry(u, v):
    best = cur = 0
    for i in range(max(u, v).bit_length() + 1):
        a, b = (u >> i) & 1, (v >> i) & 1
        if a & b:
            cur = 1
        elif a ^ b and cur:
            cur += 1
        else:
            cur = 0
        best = max(best, cur)
    return best


def check_a050602():
    for u in range(256):
        for v in range(256):
            assert A050602(u, v) == longest_carry(u, v)
    rng = random.Random(1)
    for _ in range(20000):
        u, v = rng.getrandbits(64), rng.getrandbits(64)
        assert A050602(u, v) == longest_carry(u, v)


# --- A337442 ----------------------------------------------------------------
def a337442(n):
    m = n.bit_length()
    mask = (1 << m) - 1
    seen = bytearray(1 << m)
    c = 0
    for s in range(1 << m):
        if seen[s]:
            continue
        c += 1
        v = s
        while not seen[v]:
            seen[v] = 1
            v = ((v << 1) & mask) | (bin(v & n).count("1") & 1)
    return c


def check_a337442(N=2 ** 11):
    data = [1, 2, 3, 2, 4, 2, 2, 4, 6, 2, 4, 4, 2, 6, 4, 4, 8, 4, 2, 6, 2, 4, 8, 2, 4, 8]
    assert [a337442(n) for n in range(len(data))] == data
    for n in range(3, N):
        assert a337442(n) % 2 == 0


# --- A337742 ----------------------------------------------------------------
def a337742(n):
    full = (1 << n) - 1
    rot = lambda x: ((x << 1) | (x >> (n - 1))) & full
    prev, cur, t = 0, 1, 0
    while True:
        prev, cur = cur, rot(prev ^ cur)
        t += 1
        if (prev, cur) == (0, 1):
            return t


def check_a337742(N=24):
    data = [3, 6, 15, 12, 255, 30, 63, 24, 315, 510, 33825, 60, 159783, 126, 255, 48,
            65535, 630, 14942265, 1020, 4095, 67650]
    for n in range(1, N):
        T = a337742(n)
        if n <= len(data):
            assert T == data[n - 1], (n, T)
        assert T % 3 == 0 and T % n == 0
        e = (n & -n).bit_length() - 1
        odd = n >> e
        To = a337742(odd)
        assert To % 2 == 1 and T == 2 ** e * To


# --- A182336 ----------------------------------------------------------------
def check_a182336(N=20000):
    bad = []
    for n in range(N):
        m = n
        while bin(n ^ m).count("1") != 4:
            m += 1
        if not (n + 1 <= m and 8 * m <= 9 * n + 8):
            bad.append(n)
    assert max(bad) == 96 and len([b for b in bad if b >= 1]) == 41


# --- A248336 (small) --------------------------------------------------------
def lev(a, b):
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        cur = [i]
        for j, cb in enumerate(b, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (ca != cb)))
        prev = cur
    return prev[-1]


def check_a248336(M=10 ** 5):
    first = {}
    for m in range(M):
        s = str(m)
        d = lev(s, str(int(s[::-1])))
        first.setdefault(d, m)
    assert [first[k] for k in range(5)] == [0, 10, 12, 1000, 1022]


# --- A267610 / A381457 ------------------------------------------------------
def check_a267610():
    data = [0, 0, 2, 2, 4, 6, 12, 12, 14, 16, 22, 24, 30, 36, 50, 50, 52, 54, 60, 62]
    wt = lambda m: bin(m).count("1")
    A267700 = lambda N: sum(2 ** wt(m) - 1 for m in range(1, N + 1))
    for n, a in enumerate(data):
        assert a == sum(2 ** wt(m) - 2 for m in range(1, n + 2))
        assert a == A267700(n + 1) - (n + 1)
    assert data[2] != A267700(2) - 2


def bitonic_as_coded(n):
    comps, k = [], 2
    while k <= n:
        j = k >> 1
        while j > 0:
            for i in range(n):
                l = i ^ j
                if l > i and l < n:
                    comps.append((i, l, (i & k) == 0))
            j >>= 1
        k <<= 1
    return comps


def check_a381457():
    # a(3) = 5 = 101_2: one stage, comparators where i & 1 == 0 -> wires 0 and 2 marked
    # wire 2 has no partner (2 ^ 1 = 3 >= n), so input (1,1,0) is not sorted.
    x = [1, 1, 0]
    for i, l, up in bitonic_as_coded(3):
        if (x[i] > x[l]) == up:
            x[i], x[l] = x[l], x[i]
    assert x != sorted(x)


def bitonic_network(N, flip):
    """Comparators (i, j, ascending) of Batcher's bitonic sorter on N = 2^K wires.
    flip=False: Batcher's form (alternating directions, comparators i, i^j).
    flip=True : standard form (min always to the lower wire); the first stage of
                each merge compares i with its mirror inside the block."""
    net, k = [], 2
    while k <= N:
        j = k >> 1
        first = True
        while j > 0:
            for i in range(N):
                if flip and first:
                    l = i ^ (k - 1)
                else:
                    l = i ^ j
                if l > i:
                    net.append((i, l, True if flip else (i & k) == 0))
            first = False
            j >>= 1
        k <<= 1
    return net


def sorts_all_01(net, n):
    for x in range(1 << n):
        v = [(x >> i) & 1 for i in range(n)]
        for i, l, up in net:
            if (v[i] > v[l]) == up:
                v[i], v[l] = v[l], v[i]
        if v != sorted(v):
            return False
    return True


def check_pruned_bitonic(M=16):
    bad_alt = []
    for n in range(2, M + 1):
        N = 1 << (n - 1).bit_length()
        for flip in (True, False):
            pruned = [c for c in bitonic_network(N, flip) if c[1] < n]
            ok = sorts_all_01(pruned, n)
            if flip:
                assert ok, n
            elif not ok:
                bad_alt.append(n)
    assert bad_alt == [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15], bad_alt


def check_gfs():
    """Barker's g.f.s for A267804, A267211, A248336 and A126269,
    checked by series expansion against closed forms / simulation."""
    import importlib.util, os
    spec = importlib.util.spec_from_file_location(
        "mf", os.path.join(os.path.dirname(os.path.abspath(__file__)), "make_figures.py"))
    mf = importlib.util.module_from_spec(spec); spec.loader.exec_module(mf)
    def series(num, den, N):
        out = []
        for n in range(N):
            c = (num[n] if n < len(num) else 0) - sum(den[k] * out[n - k] for k in range(1, min(n, len(den) - 1) + 1))
            out.append(c)  # den[0] == 1
        return out
    N = 30
    s = series([1, 111, 110, -10000], [1, 0, -10001, 0, 10000], N)
    assert s == [mf.window_value(214, n, 10) for n in range(N)]
    s = series([1, 1, 5, 1, 5, 1, 3, -3], [1, 0, 0, -1, -1, 0, 0, 1], 60)
    assert s == [mf.window_value(109, n, 1) for n in range(60)]
    # A248336 closed form and Barker's g.f. 2x(5+6x-55x^2-155x^3+50x^4+50x^5)/(1-111x^2+1110x^4-1000x^6)
    a = [0] + [10 ** n if n % 2 else 10 ** (n - 1) + 2 * (10 ** (n // 2) - 1) // 9 for n in range(1, N)]
    s = series([0, 10, 12, -110, -310, 100, 100], [1, 0, -111, 0, 1110, 0, -1000], N)
    assert s == a
    # A126269 (offset 3): x^3(3+4x-2x^3)/(1-3x^2+2x^4)
    s = series([0, 0, 0, 3, 4, 0, -2], [1, 0, -3, 0, 2], N)
    mem = sorted(3 * 2 ** i - c for i in range(1, 20) for c in (3, 2))
    assert s[3:] == mem[:N - 3]


if __name__ == "__main__":
    for f in (check_a359509, check_a050602, check_a337442, check_a337742,
              check_a182336, check_a248336, check_a381457,
              check_pruned_bitonic, check_gfs):
        f()
        print("ok", f.__name__)
