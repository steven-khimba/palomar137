# A polynomial height bound of degree below 29 for Erdős 137

Assume the **Simple prime factors** corollary from [OpenAI's progression manuscript](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L14030-L14088). For a powerful product of the integers m+1 through m+k, k ≥ 3, we get

    m+2 < [(2345/2) (20k)^(4−√(5/2))]^(1/χ),    χ = 5/3−√(5/2).

The degree is 28.281566… . This improves the [disjoint triples estimate](openai-dec15.md) for large k. Take the smaller available bound at each k. The input is a manuscript theorem. This calculation is separate from the local Lean checks.

## Overlapping windows

Let P(x) be the product of primes occurring exactly once in x. Put ρ = 2−√(5/2). On setting D=1 in the corollary, moving the centre's simple-prime power to the right, and using W*(N) ≥ N, we get

    N^χ < (2345/2) P(N−1) P(N)^ρ P(N+1).

Multiply over **all** k−2 centres from m+2 to m+k−1. Every block entry appears at most twice as a neighbour and once as centre. Set B = ∏ P(m+i), 1 ≤ i ≤ k. Then

    (m+2)^χ < (2345/2) [B^(1/(k−2))]^(2+ρ).

Every prime counted in B divides some other entry, or the whole product would have a simple prime. Hence p < k and its exponent in B is at most ⌊k/p⌋+1. Therefore B ≤ k! ∏_(p<k) p ≤ (4k)^k.

For completeness ∏_(p≤n) p ≤ 4^n follows by induction. At n=2r+1 the primes between r+1 (exclusive) and 2r+1 divide the central binomial coefficient C(2r+1,r), at most 2^(2r) since two terms attain the maximum. Use the induction bound at r+1. At even n>2 there is no new prime, and the initial cases n=1,2 are immediate.

For k≥6, (4k)^(2/(k−2)) ≤ √24 < 5 by monotonicity, giving B^(1/(k−2)) ≤ 20k. For k=3,4,5 respectively use the direct bounds B ≤ 4,36,72. This proves the claimed inequality. The main obstacle is still excluding every residual block, including small lengths.

## An extra condition at length three

If N−1,N,N+1 have powerful product then N and N²−1 are separately powerful by coprimality. [OpenAI's Corollary 7.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3014-L3018) applied to 1 + (N²−1) = N² rules out a 3-full N²−1. Indeed, 1 and N² have no prime of order three. Hence N²−1 has a prime of order **exactly two**. It is odd since for odd N the product is divisible by 8 and for even N it is odd. It therefore occurs in exactly one neighbour, with that same order.

## Quantitative version for arbitrary blocks

There is no need to assume powerfulness to bound the number s of primes ≥ k occurring exactly once in the block product. Such a prime has at most one multiple in the block. The small-prime estimate is unchanged, so B ≤ (4k)^k (m+k)^s for all k ≥ 3. Consequently, writing L = 4−√(5/2),

    s > [(k−2)(χ log(m+2) − log(2345/2))/L − k log(4k)] / log(m+k).

In particular for k tending to infinity and m ≥ k^60 we get uniformly
s/k ≥ χ/L − 1/60 − o(1) > 0.018 eventually. This is a linear lower bound in the high-start range. The earlier [Lean result](Result137.lean) gives arbitrarily many such simple factors without a height restriction but does not state this rate. Only the displayed written argument relies on the new progression inequality.
