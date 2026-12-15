"""k=3, 4-full subcase search for Erdos 137.

Context (see openai-repo-check.md): if (N-1)*N*(N+1) is powerful then N is
powerful, N^2-1 is powerful, both coprime.  Applying OpenAI's Lean
c4_lt (primitive sum 1+(N^2-1)=N^2 of three 4-full integers is < 2^74)
shows: if N^2-1 is 4-full then N < 2^37.

For odd N (the remaining parity case; even N would make all three
factors powerful, which is EMW -- manuscript-only), product-powerful is
equivalent to one of the two shapes, with A=N-1:
  A % 4 == 0:  A powerful, A+1 powerful, (A+2)/2 powerful
  A % 4 == 2:  A/2 powerful, A+1 powerful, A+2 powerful

This script enumerates ALL powerful numbers <= 2^37 via the unique
representation n = u^2 * v^3 with v squarefree, checks both shapes for
every odd powerful middle N < 2^37, and cross-checks the generation
against direct factorisation for n <= 10^7.  It does NOT handle the
remainder subcase (some prime of exponent 2 or 3 in N^2-1, N >= 2^37).
"""
import math, sys

LIMIT = 2**37

def squarefree_upto(n):
    sf = [True] * (n + 1)
    sf[0] = False
    p = 2
    while p * p <= n:
        if sf[p] or True:
            step = p * p
            for m in range(step, n + 1, step):
                if m % (p * p) == 0:
                    sf[m] = False
        p += 1
    return sf

def powerful_upto(limit):
    vmax = int(round(limit ** (1/3))) + 2
    sf = squarefree_upto(vmax)
    out = set()
    v = 1
    while v ** 3 <= limit:
        if sf[v]:
            v3 = v ** 3
            umax = math.isqrt(limit // v3)
            base = v3
            u = 1
            while u <= umax:
                out.add(u * u * base)
                u += 1
        v += 1
    return out

def is_squarefree_small(n):
    p = 2
    nn = n
    while p * p <= nn:
        if nn % (p * p) == 0:
            return False
        p += 1
    return True

def direct_powerful_upto(limit):
    # sieve smallest prime factor, then test each n <= limit directly
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    out = set()
    for n in range(1, limit + 1):
        x = n
        ok = True
        while x > 1:
            p = spf[x]
            c = 0
            while x % p == 0:
                x //= p
                c += 1
            if c == 1:
                ok = False
                break
        if ok:
            out.add(n)
    return out

def main():
    print(f"generating powerful numbers <= 2^37 = {LIMIT} ...", flush=True)
    S = powerful_upto(LIMIT)
    print(f"count powerful <= 2^37: {len(S)}")

    # cross-check generation against direct factorisation up to 10^7
    LIM7 = 10**7
    direct = direct_powerful_upto(LIM7)
    gen7 = {n for n in S if n <= LIM7}
    print(f"cross-check <=10^7: generated={len(gen7)} direct={len(direct)} equal={gen7 == direct}")
    assert gen7 == direct

    hits0 = []
    hits2 = []
    for N in S:
        if N % 2 == 0 or N >= LIMIT:
            continue
        A = N - 1
        if A % 4 == 0:
            if (A in S) and ((A + 2) // 2 in S):
                hits0.append((A, N, A + 2))
        elif A % 4 == 2:
            if (A // 2 in S) and ((A + 2) in S):
                hits2.append((A, N, A + 2))
    print(f"shape A%4==0 hits (A+2)/2 powerful: {hits0}")
    print(f"shape A%4==2 hits A/2 powerful:      {hits2}")

    # sanity: even-middle all-powerful triples with N < 2^37 (EMW range)
    triples = []
    for N in S:
        if N % 2 == 1:
            continue
        if (N - 1 in S) and (N + 1 in S):
            triples.append((N - 1, N, N + 1))
    print(f"even-middle all-powerful triples N<2^37: {triples}")
    print("DONE")

if __name__ == "__main__":
    main()
