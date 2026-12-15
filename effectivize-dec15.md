# Effectivising the length bound for Erdős 137 at degree 29

> **Update (B = 3K+1 implemented in Lean):** the bound below with
> $E=120\cdot2^{12704}$ is superseded. `Height137.lean` now uses
> `B(r)=3*K r+1` with filter component $E<(\log n)^{K+1}$, build-verified
> (`Height137`/`Result137` exit 0). Current explicit thresholds
> (`effectivize-check.py` parts B–C): hbig $\log n\ge329310$,
> hshort $\ge1.84\times10^7$, high $\ge496372$, supply at $B=37846$
> $\log n\ge3.29\times10^{20}$ (crude sufficient), cubic
> $\log n\gtrsim8\times10^8$. Overall conditional bound:
> $k<\exp(4\times10^{20})$. See `DESK-UPDATE-137.md`.

Checks: [`effectivize-check.py`](effectivize-check.py) (all numerics below are
printed by that script).

## Result

Assume (i) OpenAI's "Simple prime factors" corollary, hence the weighted
bound of [`weighted-dec15.md`](weighted-dec15.md),

$$m+2 < \big[1172.5\,(20k)^{4-\sqrt{5/2}}\big]^{1/\chi}\qquad(k\ge3),$$

and (ii) the published explicit prime-number estimates of Johnston–Yang
(*Some explicit estimates for the error term in the prime number theorem*,
J. Math. Anal. Appl. 527 (2023), arXiv:2204.01980, Corollary for
$X=\log 2$, $A=9.39$, $B=1.515$, $C=0.8274$, $A_1=A+0.01$):

$$|\theta(x)-x|\le 9.40\,x(\log x)^{1.515}e^{-0.8274\sqrt{\log x}}\quad(x\ge2),$$
$$|\pi(x)-\operatorname{li}(x)|\le 9.59\,x(\log x)^{0.515}e^{-0.8274\sqrt{\log x}}\quad(x\ge2).$$

Then **every powerful block of length $k\ge3$ satisfies**

$$k < \exp(E+2),\qquad E = 120\cdot 2^{12704}\approx 10^{3826.4},$$

with $m$ bounded by the weighted inequality above. In particular the
length threshold in the Lean polynomial-height proof (`Height137.lean`,
`H1Finish.polynomial`/`high`) is replaced by the explicit quantity
$\exp(E+1)$ at degree $D=29$. This is a written effectivisation of the
Lean skeleton: every `Filter.Eventually` threshold in the cubic and high
arguments is discharged below by an explicit inequality; the remaining
steps in `Height137.lean` are already explicit inequalities (binomial
bounds, divided-difference cell counting, `good_prime`). It is not a
Lean formalisation of the Johnston–Yang input.

Exhaustion of the remaining range is **not** feasible: $k<\exp(10^{3826.4})$
with $m\lesssim k^{28.29}$ cannot be enumerated. The bottleneck is the
constant $E$, coming from $K=(r+1)^2r$ with $r=D+3=32$ in
`H1Cell.den_bound` feeding `bad_small`. Reducing $E$ by orders of
magnitude would not by itself make search possible; a usable
exhaustion needs either a much smaller threshold or structural
exclusion of small lengths. Both remain open.

## Step 1: weighted bound gives $m+k\le k^{29}$ for $k\ge10^{102}$

Write $s=\sqrt{5/2}$, $\chi=\frac53-s$, $L=4-s$. The squared bounds
$1.58113^2<5/2<1.58114^2$ give $\chi\ge0.0855267$, $L\le2.41887$, hence
$29\chi-L\ge0.0614033$. The weighted bound is $\le k^{29}$ iff
$1172.5\cdot20^L\le k^{29\chi-L}$; in $\log_{10}$ this needs
$29\chi-L$ times $\log_{10}k$ to exceed
$\log_{10}1173+L\log_{10}20\le6.2164$. At $k=10^{102}$ the left side is
$\ge6.2632$, and the ratio is increasing in $k$ since $29\chi-L>0$.
So for $k\ge10^{102}$ the weighted right side is $<0.898\,k^{29}$, and
$m+k<0.898k^{29}+k\le k^{29}$ for $k\ge2$. (Script part A.)

## Step 2: prime supply becomes explicit

`H1ShortPrimes.short_supply` needs only
$|\theta(x)-x|(\log x)^B\le x/8$ at $x=n$ and $x=n+w$ (both $\ge n$);
the rest of its proof is explicit arithmetic with $\theta$ differences.
By Johnston–Yang it suffices that
$75.2\,u^{B+1.515}\le e^{0.8274\sqrt u}$ for $u=\log x$. Splitting the
exponent in halves and using $\log u\le\frac4e u^{1/4}$ (maximum of
$\log u/u^{1/4}$ at $u=e^4$), sufficient explicit thresholds are

- $B=1$: $\log x\ge 6405$;
- $B=25231$ (the high case below): $\log x\ge6.5\times10^{19}$.

(Script part C.) Both are dwarfed by Step 4's threshold.

## Step 3: cubic case $m+k\le k^3$ is explicit

This is `Erdos137Cubic.cubic_height 1 1` in `Height137.lean`.

- `low_interval`: take $a=2$ in `low_height`. Its constant
  $K>\exp(4a(\log4+1))=\exp(19.0904)\approx1.954\times10^8$; take
  $K=2\times10^8$, so $\delta=1/(2aK)=1/800000000$ and the prime-gap
  lemma `OMA.PNT.h1` applies once $\log n\ge\delta^{-1}+1=800000001$
  (with Step 2 at $B=1$). The needed
  $\pi(b)\le(\log4+1)b/\log b$ at $b\ge e^{800000001}$ follows from
  Johnston–Yang's $\pi$ bound plus
  $\operatorname{li}(x)\le2x/\log x+\sqrt x/\log2$ (split the integral
  at $\sqrt x$): at $\log x=8\times10^8$ the error term has
  $\log(\text{err}/x)\approx-23390$, and
  $\sqrt x/\log2\le0.28x/\log x$ since $\log x\le0.28\log2\,\sqrt x$.
  (Script part D.) Hence `low_interval` holds for
  $n\ge2\lceil e^{800000001}\rceil$ (and $n\ge8$), covering $m+k\le k^2$.
- `sparse_primes` with $M=2048$: $\pi(x)\le x/2048$ for
  $\log x\ge12288$, since then each of
  $2x/\log x$, $\sqrt x/\log2$, and the Johnston–Yang error is
  $\le x/6144$ (error check: $\log(\text{err}/x)\approx-84.6<- \log6144$
  at $\log x=12288$, decreasing thereafter). This feeds
  `high_interval` with $b=64k$, $n\ge8$, covering
  $k^2<m+k\le k^3$ by the explicit binomial/square-counting lemmas.

So a powerful block with $m+k\le k^3$ and
$k\ge2\lceil e^{800000001}\rceil$ would contain an exponent-one prime —
contradiction. The threshold $\log k\gtrsim8\times10^8$ is far below
Step 4.

## Step 4: high case $k^3\le m+k\le k^{29}$ is explicit

This is `H1Finish.high 29 1`, with the sharpened Lean parameters noted
below. At $D=29$: $r=\max(D,1)=29$ (the stride step needs only
$D+1\le r+j$ for $j\ge1$, i.e. $r\ge D$),
$K=\frac{r(r+1)}2\cdot r=12615$, $b=2K+1=25231$, $C=4(r+1)=120$, and

$$E=C\cdot2^r\cdot2^{r+2}\cdot2^r\cdot2^K=120\cdot2^{12704}.$$

`bad_small 29` needs $\log n\ge E+1$ (this dominates
$\max(E+1,100r+1)$) and the two `log_power_small` conditions;
`high` additionally needs $200(\log n)^{b+1}\le n$ and
$(\log n)^b\le n$. At $L=\log n=E+1$ each condition
$A L^p\le e^L$ holds with slack $\approx E$ (script part B prints
$\log(\text{LHS}/n)\approx-2.3\times10^{3826}$), and each persists for
larger $L$ since $L-p>0$. The supply condition of Step 2
($\log n\ge6.5\times10^{19}$) is implied by $\log n\ge E+1$.
All other steps in `bad_small`/`high`/`good_prime` are explicit
inequalities given these inputs. Hence for
$k\ge\lceil e^{E+1}\rceil$ and $k^3\le m+k\le k^{29}$ the block has an
exponent-one prime — contradiction.

## Assembly

Let $(m,m+k]$ have powerful product, $k\ge3$. If
$k\ge\lceil e^{E+1}\rceil$ then $k\ge10^{102}$, so Step 1 gives
$m+k\le k^{29}$. If $m+k\le k^3$, Step 3 contradicts powerfulness;
else Step 4 does. Therefore $k<\exp(E+2)$. ∎ (subject to (i) and (ii))

## Lean sharpening of the threshold (verified by build)

`Height137.lean` was modified (and `Result137.lean` rebuilt on top of it;
`bash check.sh Height137` and `bash check.sh Result137` both exit 0, and
the axiom audit still reports only `propext`, `Classical.choice`,
`Quot.sound`):

- `H1Cell.den_bound` now assumes `StrictMono u` (its only call site in
  `H1Cell.impossible` already had it) and bounds row $i$ of
  `commonDen` by $M^{r-i}$ instead of $M^{r+1}$: factors with $j\le i$
  are $\max(1,u_j-u_i)=1$ by monotonicity. Hence
  $(\text{commonDen})^r\le M^{(r(r+1)/2)r}$, i.e.
  $K(r)=(r(r+1)/2)r$ replaces $(r+1)^2r$ everywhere
  (`impossible`, `cell_card`, `bad_card` exponents updated to match).
- `bad_small`/`high` now take $r=\max(D,1)$ (was $D+3$); the stride
  estimate needs $D+1\le r+j$ for $j\in\{1,2\}$, i.e. $r\ge D$.

At $D=29$ this moves $E$ from $132\cdot2^{34946}\approx10^{10521.9}$
to $120\cdot2^{12704}\approx10^{3826.4}$ (script part B).

## What remains

1. **Exhaustion is infeasible at this bound.** The finite range
   $3\le k<\exp(10^{3826.4})$, $m\lesssim k^{28.29}$, cannot be searched.
   Effectivisation alone does not finish Erdős 137.
2. **Shrink $E$ further.** $E$ is exponential in $K=\frac{r(r+1)}2r$
   with $r=D=29$ forced by the stride estimate. The row-sharpened
   `den_bound` above removed the previous $(r+1)^2$ loss; further
   gains need a better common-denominator estimate (e.g. bounding
   $\prod_{i<j}(u_j-u_i)$ using spacing $u_j-u_i\ge j-i$ against
   $\le M$, not just $M$ per factor) or a smaller divided-difference
   order. Even $E\sim10^6$ would leave $k<\exp(10^6)$ — still
   unsearchable — so this route needs a qualitative improvement,
   not constant tuning.
3. **Exclude small lengths structurally.** The weighted bound plus
   the length-three condition in `weighted-dec15.md` handles only
   $k=3$ partially. Fixed-$k$ exclusion for the remaining small
   lengths still needs elliptic/hyperelliptic or lattice-search
   arguments of the kind OpenAI's manuscript uses for step 1.
4. **Formalisation.** Replacing the Lean `Filter.Eventually`
   thresholds by Steps 2–4 and importing (or re-proving) the
   Johnston–Yang bounds would make the bound machine-checked; the
   weighted input (Step 1) would still be an assumption on OpenAI's
   corollary.
