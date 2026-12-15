"""Numerical checks for effectivize-dec15.md. All 'sufficient' bounds are
elementary; margins are enormous except in part A, which uses crude
rational bounds on sqrt(5/2) verified by squaring."""
import mpmath as mp
mp.mp.dps = 60

print("=== A. weighted bound => m+k <= k^29 for k >= 10^102 ===")
lo, hi = mp.mpf("1.58113"), mp.mpf("1.58114")
assert lo * lo < mp.mpf(5) / 2 < hi * hi, "sqrt(5/2) bounds"
chi_lo = mp.mpf(5) / 3 - hi          # chi >= chi_lo
L_hi = 4 - lo                        # L <= L_hi
e_lo = 29 * chi_lo - L_hi            # 29*chi - L >= e_lo > 0
need = mp.log10(1173) + L_hi * mp.log10(20)   # log10(C * 20^L), C=2345/2<1173
print(f"chi >= {mp.nstr(chi_lo,8)}, L <= {mp.nstr(L_hi,8)}, 29chi-L >= {mp.nstr(e_lo,8)}")
print(f"need e*log10(k) >= {mp.nstr(need,8)}; at k=10^102: {mp.nstr(e_lo*102,8)}")
assert e_lo > 0 and e_lo * 102 >= need
print("OK: C*(20k)^L <= k^(29 chi) for k>=10^102, i.e. weighted RHS <= k^29;")
print("    ratio <= 10^(need-102*e_lo) =", mp.nstr(mp.mpf(10) ** (need - 102 * e_lo), 4),
      " so m+k < 0.898*k^29 + k <= k^29 (k>=2).")
print()

print("=== B. bad_small / high at D=29 (B=3K+1 Lean parameters) ===")
D, r = 29, 29                       # r = max D 1
K = (r * (r + 1) // 2) * r          # 12615, sharpened den_bound
b = 3 * K + 1                       # 37846 (B increased from 2K+1)
C = 4 * (r + 1)                     # 120
E = C * 2**r * 2**(r + 2) * 2**r * 2**K
logE = mp.log(E)
print(f"r={r} K={K} b={b} C={C}")
print(f"E = 120 * 2^12704, log10(E) = {mp.nstr(mp.log10(E),8)}, ln(E) = {mp.nstr(logE,8)}")
def thresh(logA, p):
    # minimal L with L >= logA + p*log(L), L>p (function increasing there); bisect on log10 scale
    lo, hi = mp.mpf(10) ** 2, mp.mpf(10) ** 30
    assert hi - (logA + p * mp.log(hi)) > 0
    for _ in range(300):
        mid = mp.e ** ((mp.log(lo) + mp.log(hi)) / 2)
        if mid - (logA + p * mp.log(mid)) > 0:
            hi = mid
        else:
            lo = mid
    return hi
conds = {
    "hbig  A1*L^{2K}<=n, A1=2^r*C*2^K": (r * mp.log(2) + mp.log(C) + K * mp.log(2), 2 * K),
    "hshort A2*L^{(b+1)r}<=n, A2=(100r)^r": (r * mp.log(100 * r), (b + 1) * r),
    "high  200*L^{b+1}<=n": (mp.log(200), b + 1),
    "high  1*L^b<=n": (mp.log(1), b),
}
for name, (logA, p) in conds.items():
    t = thresh(logA, p)
    print(f"{name}: threshold log n >= {mp.nstr(t,6)}")
print(f"hEpow E<L^(K+1): threshold log n >= exp(lnE/(K+1)) = {mp.nstr(mp.e**(logE/(K+1)),6)}")
print(f"filter 100r+1 = {100*r+1}")
print()

print("=== C. prime supply from Johnston-Yang theta bound ===")
print("|theta(x)-x| <= 9.40 x (log x)^1.515 exp(-0.8274 sqrt(log x))  (x>=2)")
print("supply needs |theta(x)-x| (log x)^B <= x/8.")
print("Sufficient: (B+1.515) log u <= 0.4137 sqrt(u) and log(75.2) <= 0.4137 sqrt(u),")
print("using log u <= (4/e) u^{1/4} (max of log u / u^{1/4} at u=e^4).")
for B in (1, b):  # b = 25231
    u_needed = ((B + mp.mpf("1.515")) * 4 / mp.e / mp.mpf("0.4137")) ** 4
    u2 = (mp.log(mp.mpf("75.2")) / mp.mpf("0.4137")) ** 2
    print(f"B={B}: sufficient log x >= {mp.nstr(max(u_needed,u2),6)}")
print()

print("=== D. cubic part constants ===")
a = 2
val = 4 * a * (mp.log(4) + 1)
print(f"exp(4a(log4+1)) = exp({mp.nstr(val,8)}) = {mp.nstr(mp.e**val,8)} < 2*10^8 = K_low")
Klow = 200_000_000
print(f"delta = 1/(2*a*K_low) = 1/{2*a*Klow};  delta^-1 + 1 = {2*a*Klow+1}")
u = mp.mpf(12288)
err_log = mp.log(mp.mpf("9.59")) + mp.mpf("0.515") * mp.log(u) - mp.mpf("0.8274") * mp.sqrt(u)
print(f"JY pi error at log x={u}: log(err/x) = {mp.nstr(err_log,8)} < -log(6144) = {mp.nstr(-mp.log(6144),8)}")
print("li(x) <= 2x/log x + sqrt(x)/log 2 (split integral at sqrt(x));")
print("at log x >= 12288 each of the three pieces <= x/6144, so pi(x) <= x/2048.")
u = mp.mpf(800_000_001)
err_log = mp.log(mp.mpf("9.59")) + mp.mpf("0.515") * mp.log(u) - mp.mpf("0.8274") * mp.sqrt(u)
print(f"JY pi error at log x=8*10^8: log(err/x) = {mp.nstr(err_log,8)} (<< -log(log x))")
print("OK: pi(x) <= (log4+1) x/log x there since li <= 2x/logx + sqrt(x)/log2 and")
print("    sqrt(x)/log2 <= 0.28 x/logx iff log x <= 0.28*log2*sqrt(x), true for x>=exp(8*10^8).")

print()
print("=== E. spacing constant and the B-lever (post-propagation analysis) ===")
r = 29
pairs = r * (r + 1) // 2
K = pairs * r
logcf = sum((r + 1 - d) * (mp.log(d) - mp.log(r + 1 - d)) for d in range(1, r + 1))
print(f"r={r} pairs={pairs} K={K}")
print(f"log classFactor(29) = {mp.nstr(logcf,8)}  (cf^r log10 = {mp.nstr(r*logcf/mp.log(10),8)})")
Elog10 = mp.log10(120) + 12704 * mp.log10(2)
print(f"log10(cf^r * E_old) = {mp.nstr(Elog10 + r*logcf/mp.log(10),8)}  (would-be hi threshold; NOT binding)")
print("lo (bad_small hlow) needs E < L^{B-2K}; B=3K+1 now implemented in Lean (T=K row below).")
for T in (1, 700, K):
    B = 2 * K + 1 + T
    u = ((B + mp.mpf("1.515")) * 4 / mp.e / mp.mpf("0.4137")) ** 4
    needL = mp.e ** (mp.log(120 * mp.mpf(2) ** 12704) / (T + 1))
    print(f"T={T} B={B}: crude supply logx>={mp.nstr(u,4)}; lo needs L>={mp.nstr(needL,4)}")
