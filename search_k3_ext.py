"""Extend the k=3 shapes search (search_k3.py) to N < 10^13.

Unconditional (no c4_lt assumption needed for the search itself):
enumerates all powerful numbers <= 10^13 via n = u^2 v^3 (v squarefree),
then checks both parity shapes for every odd powerful middle N.
Completeness of generation is the same representation argument as in
search_k3.py, cross-checked there against direct factorisation.
"""
import math, time
import numpy as np

LIMIT = 10**13
t0 = time.time()
vmax = int(round(LIMIT ** (1/3))) + 2
sf = bytearray(b"\x01") * (vmax + 1)
sf[0] = 0
p = 2
while p * p <= vmax:
    if sf[p]:
        step = p * p
        for m in range(step, vmax + 1, step):
            sf[m] = 0
    p += 1
vals = []
v = 1
while v ** 3 <= LIMIT:
    if sf[v]:
        v3 = v ** 3
        umax = math.isqrt(LIMIT // v3)
        for u in range(1, umax + 1):
            vals.append(u * u * v3)
    v += 1
arr = np.array(vals, dtype=np.int64)
arr.sort()
print("powerful <=1e13:", len(arr), "gen time", round(time.time() - t0, 1), flush=True)

def member(x):
    i = np.searchsorted(arr, x)
    return i < len(arr) and arr[i] == x

hits = []
for N in arr[arr % 2 == 1].tolist():
    A = N - 1
    if A % 4 == 0:
        if member(A) and member((A + 2) // 2):
            hits.append((A, N))
    elif A % 4 == 2:
        if member(A // 2) and member(A + 2):
            hits.append((A, N))
print("shape hits N<1e13:", hits, "total time", round(time.time() - t0, 1))
