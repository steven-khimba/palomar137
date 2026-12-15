module

public import Finite137
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# k = 3 reduction for Erdős 137, conditional on `RationalBounds`

The structure `PrimitiveSum`, definition `Full`, and the field `c4_lt`
below are copied verbatim (statements only) from OpenAI's
`lean/OAI/NumberTheory/Beal/PrimitiveSum.lean` and
`lean/OAI/NumberTheory/Beal/Cyclic/RationalBounds.lean` at
`openai/math@d8a83e95`. Upstream proves `RationalBounds` via the
spectral inequality (`Beal/Main.lean`); that proof is not imported
here, so `k3_trichotomy` takes `RationalBounds` as a hypothesis.

Conclusion: if $(N-1)N(N+1)$ is powerful ($N\ge2$), then either some
prime has exponent 2 or 3 in $N^2-1$, or $N<2^{37}$ (the 4-full case,
via `c4_lt` on $1+(N^2-1)=N^2$). Combined with the executed search in
`search_k3.py` (no shapes with $N<2^{37}$), the only remaining $k=3$
case is $N\ge2^{37}$ with an exponent-2-or-3 prime in $N^2-1$.
-/

namespace K3Reduce137

structure PrimitiveSum (a b c : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  ab : a.Coprime b
  bc : b.Coprime c
  ac : a.Coprime c
  eqn : a = b + c ∨ b = a + c ∨ c = a + b

def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p

structure RationalBounds : Prop where
  c4_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 4 T → Full 4 U → Full 4 V →
    max T (max U V) < 2 ^ 74

lemma full_two_iff {n : ℕ} (hn : n ≠ 0) : Full 2 n ↔ n.Powerful := by
  constructor
  · intro h p hp
    obtain ⟨hpprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact (Nat.Prime.pow_dvd_iff_le_factorization hpprime hn).mpr (h p hpprime hdvd)
  · intro h p hp hdvd
    have hp' : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩
    exact (Nat.Prime.pow_dvd_iff_le_factorization hp hn).mp (h p hp')

lemma powerful_of_coprime_mul {a b : ℕ} (hab : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (a * b).Powerful) : a.Powerful ∧ b.Powerful := by
  have key : ∀ {x y : ℕ}, x.Coprime y → ∀ {p : ℕ}, p.Prime → p ∣ x → p ^ 2 ∣ x * y →
      ¬ p ∣ y → p ^ 2 ∣ x := by
    intro x y hxy p hp _ h2 hpb
    exact ((hp.coprime_iff_not_dvd.mpr hpb).pow_left 2).dvd_of_dvd_mul_right h2
  have hcop : ∀ {x y : ℕ}, x.Coprime y → x ≠ 0 → ∀ {p : ℕ}, p.Prime → p ∣ x → ¬ p ∣ y := by
    intro x y hxy _ p hp hpx hpy
    have hd : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
    rw [hxy] at hd
    exact absurd (Nat.dvd_one.mp hd) hp.ne_one
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨hpprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    have h2 : p ^ 2 ∣ a * b :=
      h p (Nat.mem_primeFactors.mpr ⟨hpprime, dvd_mul_of_dvd_left hdvd b, hab0⟩)
    exact key hab hpprime hdvd h2 (hcop hab ha hpprime hdvd)
  · obtain ⟨hpprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    have h2 : p ^ 2 ∣ a * b :=
      h p (Nat.mem_primeFactors.mpr ⟨hpprime, dvd_mul_of_dvd_right hdvd a, hab0⟩)
    exact key hab.symm hpprime hdvd (by rwa [mul_comm] at h2) (hcop hab.symm hb hpprime hdvd)

lemma coprime_of_sub_eq_one {a b : ℕ} (h : b ≤ a) (heq : a - b = 1) :
    Nat.Coprime a b := by
  show Nat.gcd a b = 1
  apply Nat.dvd_one.mp
  have h3 := Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  rwa [heq] at h3

theorem k3_trichotomy (rb : RationalBounds) {N : ℕ} (hN : 2 ≤ N)
    (hprod : ((N - 1) * N * (N + 1)).Powerful) :
    (∃ p : ℕ, p.Prime ∧ ((N ^ 2 - 1).factorization p = 2
      ∨ (N ^ 2 - 1).factorization p = 3)) ∨ N < 2 ^ 37 := by
  have hN0 : N ≠ 0 := by omega
  have hprod' : (N * ((N - 1) * (N + 1))).Powerful := by
    rw [show N * ((N - 1) * (N + 1)) = (N - 1) * N * (N + 1) by ac_rfl]
    exact hprod
  have hcopN : Nat.Coprime N ((N - 1) * (N + 1)) := by
    apply Nat.Coprime.mul_right
    · exact coprime_of_sub_eq_one (by omega) (by omega)
    · exact (coprime_of_sub_eq_one (by omega : N ≤ N + 1) (by omega)).symm
  obtain ⟨hNpow, hNm1pow⟩ := powerful_of_coprime_mul hcopN hN0
    (mul_ne_zero (by omega) (by omega)) hprod'
  have hsq : (N - 1) * (N + 1) = N ^ 2 - 1 := by
    have h1 : (1 : ℕ) ≤ N := by omega
    have h2 : (1 : ℕ) ≤ N ^ 2 := Nat.one_le_pow 2 N (Nat.pos_of_ne_zero hN0)
    zify [h1, h2]
    ring
  rw [hsq] at hNm1pow
  have hNsq1ne : N ^ 2 - 1 ≠ 0 := by
    have h9 : (2 : ℕ) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
    omega
  have hFull2N : Full 2 N := (full_two_iff hN0).mpr hNpow
  have hFull2Nm1 : Full 2 (N ^ 2 - 1) := (full_two_iff hNsq1ne).mpr hNm1pow
  by_cases h4 : Full 4 (N ^ 2 - 1)
  · right
    have h9 : (0 : ℕ) < N ^ 2 := pow_pos (by omega) 2
    have hprim : PrimitiveSum 1 (N ^ 2 - 1) (N ^ 2) := by
      refine ⟨by norm_num, by omega, h9, Nat.coprime_one_left _, ?_,
        Nat.coprime_one_left _, Or.inr (Or.inr ?_)⟩
      · exact (coprime_of_sub_eq_one (by omega) (by omega)).symm
      · omega
    have hFullN2 : Full 4 (N ^ 2) := by
      intro p hp hdvd
      have h2 := hFull2N p hp (hp.dvd_of_dvd_pow hdvd)
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      omega
    have hFull1 : Full 4 1 := fun p hp hd => (hp.not_dvd_one hd).elim
    have hlt := rb.c4_lt hprim hFull1 h4 hFullN2
    by_contra hge
    push_neg at hge
    have hsq2 : (2 : ℕ) ^ 74 ≤ N ^ 2 := by
      have h := Nat.pow_le_pow_left hge 2
      rw [← pow_mul] at h
      exact h
    have hle : N ^ 2 ≤ max 1 (max (N ^ 2 - 1) (N ^ 2)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  · left
    unfold Full at h4
    push_neg at h4
    obtain ⟨p, hp, hdvd, hlt⟩ := h4
    exact ⟨p, hp, by have h2 := hFull2Nm1 p hp hdvd; omega⟩

lemma not_two_dvd_sq_sub_one_of_even {N : ℕ} (hN : 2 ≤ N) (hE : Even N) :
    ¬ 2 ∣ N ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hE
  have hk : 1 ≤ k := by omega
  have hodd : Odd ((k + k) ^ 2 - 1) := by
    refine ⟨2 * k * k - 1, ?_⟩
    have h1 : (1 : ℕ) ≤ (k + k) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have h2 : (1 : ℕ) ≤ 2 * k * k := by nlinarith [hk]
    zify [h1, h2]
    ring
  obtain ⟨t, ht⟩ := hodd
  rintro ⟨s, hs⟩
  omega

/-- Strengthened trichotomy: in the exponent-2-or-3 case the prime (if
odd) lies in exactly one neighbour, with the same exponent there; the
only exceptional case is $p=2$ with exponent 3 at odd $N$. -/
theorem k3_remainder_structure (rb : RationalBounds) {N : ℕ} (hN : 2 ≤ N)
    (hprod : ((N - 1) * N * (N + 1)).Powerful) :
    (∃ p e : ℕ, p.Prime ∧ p ≠ 2 ∧ (e = 2 ∨ e = 3)
      ∧ ((N - 1).factorization p = e ∨ (N + 1).factorization p = e))
    ∨ N < 2 ^ 37
    ∨ (Odd N ∧ (N ^ 2 - 1).factorization 2 = 3) := by
  rcases k3_trichotomy rb hN hprod with ⟨p, hp, hexp⟩ | hsmall
  · -- locate p in one neighbour when p is odd
    have hsq : (N - 1) * (N + 1) = N ^ 2 - 1 := by
      have h1 : (1 : ℕ) ≤ N := by omega
      have h2 : (1 : ℕ) ≤ N ^ 2 := Nat.one_le_pow 2 N (Nat.pos_of_ne_zero (by omega))
      zify [h1, h2]
      ring
    have hfact : (N ^ 2 - 1).factorization p
        = (N - 1).factorization p + (N + 1).factorization p := by
      rw [← hsq, Nat.factorization_mul (by omega : N - 1 ≠ 0) (by omega : N + 1 ≠ 0)]
      exact Finsupp.add_apply _ _ _
    by_cases hp2 : p = 2
    · -- p = 2: N even impossible; N odd with exponent 2 impossible (8 | N²-1)
      subst hp2
      rcases Nat.even_or_odd N with hEv | hOd
      · exfalso
        have hdvd : 2 ∣ N ^ 2 - 1 :=
          Nat.dvd_of_factorization_pos (by omega : (N ^ 2 - 1).factorization 2 ≠ 0)
        exact not_two_dvd_sq_sub_one_of_even hN hEv hdvd
      · rcases hexp with h2 | h3
        · exfalso
          have h8 : 8 ∣ N ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hOd
          have hle : 3 ≤ (N ^ 2 - 1).factorization 2 :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
              (by
                have h9 : (2 : ℕ) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
                omega)).mp (by simpa using h8)
          omega
        · exact Or.inr (Or.inr ⟨hOd, h3⟩)
    · -- p odd: it cannot divide both neighbours
      have hnotboth : ¬ ((N - 1).factorization p ≠ 0 ∧ (N + 1).factorization p ≠ 0) := by
        rintro ⟨h1, h2⟩
        have hd1 : p ∣ N - 1 := Nat.dvd_of_factorization_pos h1
        have hd2 : p ∣ N + 1 := Nat.dvd_of_factorization_pos h2
        have hdvd : p ∣ (N + 1) - (N - 1) := Nat.dvd_sub hd2 hd1
        have heq : (N + 1) - (N - 1) = 2 := by omega
        rw [heq] at hdvd
        have : p = 1 ∨ p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd
        rcases this with h | h
        · exact hp.ne_one h
        · exact hp2 h
      refine Or.inl ⟨p, (N ^ 2 - 1).factorization p, hp, hp2, hexp, ?_⟩
      by_cases h1 : (N - 1).factorization p = 0
      · right
        have : (N + 1).factorization p = (N ^ 2 - 1).factorization p := by
          rw [hfact, h1, zero_add]
        omega
      · left
        have h2 : (N + 1).factorization p = 0 := by
          by_contra h2
          exact hnotboth ⟨h1, h2⟩
        have : (N - 1).factorization p = (N ^ 2 - 1).factorization p := by
          rw [hfact, h2, add_zero]
        omega
  · exact Or.inr (Or.inl hsmall)

end K3Reduce137

#print axioms K3Reduce137.k3_trichotomy

#print axioms K3Reduce137.k3_remainder_structure
