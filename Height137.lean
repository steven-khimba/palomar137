module

public import Pnt137
public import Block137

@[expose] public section

/- Preliminaries for counting primes in logarithmically short intervals. -/
namespace H1ShortPrimes

open Filter Real Asymptotics

def PNTInput : Prop := ∃ c : ℝ, 0 < c ∧
    (Chebyshev.psi - id) =O[atTop]
      (fun x : ℝ => x * exp (-c * (log x) ^ ((1 : ℝ) / 10)))

private lemma log_exp_small {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (B : ℕ) :
    ∀ᶠ x : ℝ in atTop, exp (-c*(log x)^(1/10:ℝ))*(log x)^B ≤ ε := by
  have hu := (tendsto_rpow_atTop (by norm_num : 0 < (1/10:ℝ))).comp tendsto_log_atTop
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10*(B:ℝ)) c hc).comp hu
  filter_upwards [ht.eventually_le_const hε,tendsto_log_atTop.eventually_ge_atTop 0] with x hx hl
  change ((log x)^(1/10:ℝ))^(10*(B:ℝ)) * exp (-c*(log x)^(1/10:ℝ)) ≤ ε at hx
  rw [←rpow_mul hl, show (1/10:ℝ)*(10*(B:ℝ)) = B by ring,rpow_natCast] at hx
  simpa only [mul_comm] using hx

theorem theta_error (h : PNTInput) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x-x| *(log x)^B ≤ ε*x := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  have he := log_exp_small hc (div_pos hε (show 0 < 2*C by positivity)) B
  have hs := (isLittleO_log_rpow_rpow_atTop (B+1) (by norm_num : (0:ℝ)<1/2)).bound
    (by positivity : (0:ℝ) < ε/4)
  filter_upwards [hb.bound,he,hs,eventually_ge_atTop 2] with x hp he hs hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl := log_nonneg hx1
  change ‖Chebyshev.psi x - x‖ ≤ C*‖x * exp (-c*(log x)^(1/10:ℝ))‖ at hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_pos (mul_pos hx0 (Real.exp_pos _))] at hp
  change ‖(log x)^((B:ℝ)+1)‖ ≤ ε/4*‖x^(1/2:ℝ)‖ at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),] at hs
  have hs' : (log x)^(B+1) ≤ ε/4*√x := by
    rw [show (B:ℝ)+1 = ((B+1:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast,←sqrt_eq_rpow] at hs
    exact hs
  have hψ : |Chebyshev.psi x-x| *(log x)^B ≤ (ε/2)*x := calc
    _ ≤ (C*(x*exp (-c*(log x)^(1/10:ℝ))))*(log x)^B :=
      mul_le_mul_of_nonneg_right hp (pow_nonneg hl _)
    _ = (C*x)*(exp (-c*(log x)^(1/10:ℝ))*(log x)^B) := by ring
    _ ≤ (C*x)*(ε/(2*C)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp
  have hθ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  have hsqrt : (2*√x*log x)*(log x)^B ≤ (ε/2)*x := calc
    _ = 2*√x*(log x)^(B+1) := by rw [pow_succ]; ring
    _ ≤ 2*√x*(ε/4*√x) := mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = _ := by nlinarith [Real.sq_sqrt hx0.le]
  have htri : |Chebyshev.theta x-x| ≤ |Chebyshev.psi x-Chebyshev.theta x|+
      |Chebyshev.psi x-x| := by
    rw [abs_sub_comm (Chebyshev.psi x) (Chebyshev.theta x)]
    exact abs_sub_le _ _ _
  have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg hl B)
  have ha := (mul_le_mul_of_nonneg_right hθ (pow_nonneg hl B)).trans hsqrt
  linarith

noncomputable def width (B : ℕ) (x : ℝ) := x / (log x)^B

noncomputable def shortBand (n B : ℕ) :=
  (Nat.primesLE ⌊(n:ℝ)+width B n⌋₊) \ Nat.primesLE n

theorem short_supply (H : PNTInput) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, width B n ≤ 4*(shortBand n B).card*log n := by
  have ht := theta_error H B (by norm_num : (0:ℝ) < 1/8)
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp ht
  filter_upwards [cast.eventually_ge_atTop T,(tendsto_log_atTop.comp cast).eventually_ge_atTop 1,
    eventually_ge_atTop 2] with n hn hl hn2
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change 1 ≤ log (n:ℝ) at hl
  let w := width B n
  let y := (n:ℝ)+w
  have hpow : 1 ≤ (log (n:ℝ))^B := one_le_pow₀ hl
  have hw : 0 < w := by dsimp [w,width]; positivity
  have hw' : w ≤ n := (div_le_self hnR.le hpow)
  have hny : (n:ℝ) ≤ y := by dsimp [y]; linarith
  have hy2 : y ≤ 2*(n:ℝ) := by dsimp [y]; linarith
  have hyl : log (n:ℝ) ≤ log y := log_le_log hnR hny
  have h1 := hT n hn
  have h2 := hT y (hn.trans hny)
  have h1' : |Chebyshev.theta n - n| ≤ w/8 := by
    dsimp [w,width]; rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have h2' : |Chebyshev.theta y - y| ≤ w/4 := by
    dsimp [w,width]; rw [div_div, le_div_iff₀ (by positivity)]
    have hlog := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ log (n:ℝ)) hyl B) (abs_nonneg (Chebyshev.theta y-y))
    linarith
  have hd : w/2 ≤ Chebyshev.theta y - Chebyshev.theta n := by
    have hy : y = (n:ℝ)+w := rfl
    linarith [(abs_le.mp h1').2,(abs_le.mp h2').1]
  have hs : Nat.primesLE n ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.le_floor hny),hpr⟩
  have hsum : Chebyshev.theta y - Chebyshev.theta n =
      ∑ p ∈ shortBand n B, log (p:ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE_log]
    exact sub_eq_of_eq_add (Finset.sum_sdiff hs).symm
  have hlog' : log y ≤ 2*log n := calc
    _ ≤ log (2*(n:ℝ)) := log_le_log (hnR.trans_le hny) hy2
    _ ≤ _ := by
      rw [log_mul (by norm_num) hnR.ne']
      linarith [log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn2 : (2:ℝ) ≤ n)]
  have hsum' : (∑ p ∈ shortBand n B, log (p:ℝ)) ≤ (shortBand n B).card*(2*log n) := calc
    _ ≤ ∑ _p ∈ shortBand n B, 2*log n := Finset.sum_le_sum fun p hp => by
      obtain ⟨hp',_⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp'
      exact (log_le_log (by exact_mod_cast hpr.pos)
        ((Nat.cast_le.mpr hle).trans (Nat.floor_le (hnR.trans_le hny).le))).trans hlog'
    _ = _ := by simp
  change w ≤ _
  linarith

end H1ShortPrimes

namespace H1PrimeSupply

theorem supply (B : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    H1ShortPrimes.width B n ≤ 4*(H1ShortPrimes.shortBand n B).card*Real.log n :=
  H1ShortPrimes.short_supply MediumPNT B

end H1PrimeSupply

theorem OMA.PNT.h1 (δ : ℝ) (hδ : 0<δ) : ∃ T : ℕ, ∀ n : ℕ, T≤n →
    ∃ p : ℕ, p.Prime ∧ n<p ∧ (p:ℝ) ≤ (1+δ)*(n:ℝ) := by
  have cast : Filter.Tendsto (fun n : ℕ => (n:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  apply Filter.eventually_atTop.mp
  filter_upwards [H1PrimeSupply.supply 1,(Real.tendsto_log_atTop.comp cast).eventually_ge_atTop (δ⁻¹+1),
    Filter.eventually_ge_atTop 2] with n h hl hn
  change δ⁻¹+1 ≤ Real.log (n:ℝ) at hl
  have hh : 0 < Real.log (n:ℝ) := by linarith [inv_pos.mpr hδ]
  let w := H1ShortPrimes.width 1 n
  have hw : 0<w := by dsimp [w,H1ShortPrimes.width]; positivity
  have hc : 0<(H1ShortPrimes.shortBand n 1).card := by
    by_contra! hz
    have hz' : (H1ShortPrimes.shortBand n 1).card=0 := by omega
    rw [hz'] at h
    simp only [Nat.cast_zero,mul_zero,zero_mul] at h
    change w ≤ 0 at h
    linarith
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  obtain ⟨hpy,hpn⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hpy
  have hp' : n<p := by by_contra! he; exact hpn (Nat.mem_primesLE.mpr ⟨he,hpr⟩)
  have hscale : w≤δ*n := by
    dsimp [w,H1ShortPrimes.width]; rw [pow_one,div_le_iff₀ hh]
    have hh' := mul_le_mul_of_nonneg_left (show δ⁻¹≤Real.log (n:ℝ) by linarith) hδ.le
    rw [mul_inv_cancel₀ hδ.ne'] at hh'
    nlinarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg n)]
  refine ⟨p,hpr,hp',?_⟩
  have hcast := (Nat.cast_le.mpr hle : (p:ℝ) ≤ ⌊(n:ℝ)+w⌋₊)
  have htop := hcast.trans (Nat.floor_le (by positivity))
  nlinarith

namespace OMA.Erdos137Low

/-- Every prime power in a binomial coefficient is bounded by its top index. -/
lemma choose_upper {N w b : ℕ} (hN : 0 < N) (hw : w ≤ N)
    (hall : ∀ p ∈ (N.choose w).primeFactors, p ≤ b) :
    N.choose w ≤ N ^ Nat.primeCounting b := by
  have hnz := (Nat.choose_pos hw).ne'
  have hsub : (N.choose w).primeFactors ⊆ Nat.primesLE b := fun p hp =>
    Nat.mem_primesLE.mpr ⟨hall p hp, Nat.prime_of_mem_primeFactors hp⟩
  calc
    N.choose w = ∏ p ∈ (N.choose w).primeFactors, p ^ (N.choose w).factorization p :=
      (Nat.prod_factorization_pow_eq_self hnz).symm
    _ ≤ ∏ _p ∈ (N.choose w).primeFactors, N :=
      Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le hN
    _ = N ^ (N.choose w).primeFactors.card := Finset.prod_const _
    _ ≤ N ^ Nat.primeCounting b := Nat.pow_le_pow_right hN
      (by simpa only [Nat.primesLE_card_eq_primeCounting] using Finset.card_le_card hsub)

/-- Compare the descending product with its smallest factor, and bound the factorial by w^w. -/
lemma choose_lower {t w K : ℕ} (hw : 0 < w) (hK : K * w ≤ t) :
    K ^ w ≤ (t + w).choose w := by
  have h1 := Nat.pow_sub_le_descFactorial (t + w) w
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : (K * w) ^ w ≤ (t + w + 1 - w) ^ w :=
    Nat.pow_le_pow_left (by omega) w
  rw [mul_pow] at h2
  have h3 := Nat.mul_le_mul_right ((t + w).choose w) (Nat.factorial_le_pow w)
  have h4 : w ^ w * K ^ w ≤ w ^ w * (t + w).choose w := by
    rw [Nat.mul_comm (w ^ w) (K ^ w)]
    exact h2.trans (h1.trans h3)
  exact Nat.le_of_mul_le_mul_left h4 (pow_pos hw w)

lemma of_large_factor {t w b p : ℕ} (hbig : b < p)
    (hp : p ∈ ((t+w).choose w).primeFactors) :
    ∃ x q : ℕ, t < x ∧ x ≤ t+w ∧ b < q ∧ q.Prime ∧ q ∣ x := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ (t+w).descFactorial w := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hp) _
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hpi⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  rw [Finset.mem_range] at hi
  exact ⟨t+w-i, p, by omega, by omega, hbig, hprime, hpi⟩

theorem low_height : ∀ a : ℕ, 0 < a → ∀ᶠ b in Filter.atTop, ∀ t : ℕ, b ≤ t → t + b / a ≤ b ^ 2 →
    ∃ x p : ℕ, t < x ∧ x ≤ t + b / a ∧ b < p ∧ p.Prime ∧ p ∣ x := by
  intro a ha
  let C : ℝ := Real.log 4 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (4 * (a : ℝ) * C))
  have hKpos : 0 < (K : ℝ) := (Real.exp_pos _).trans hK
  have hlogK : 4 * (a : ℝ) * C < Real.log K := by
    simpa using Real.log_lt_log (Real.exp_pos _) hK
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  let δ : ℝ := 1 / (2 * a * K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T, hT⟩ := OMA.PNT.h1 δ hδ
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have hpc := hcast.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  filter_upwards [hpc, Filter.eventually_ge_atTop (max (max T a) 2)] with b hπ hb
  intro t hbt htop
  let w := b / a
  have hw : 0 < w := Nat.div_pos (by omega) ha
  have hwb : w ≤ b := Nat.div_le_self _ _
  have hround : b ≤ 2 * a * w := by
    have h1 : b < a * (w + 1) := Nat.lt_mul_div_succ b ha
    have h2 := Nat.mul_le_mul_left a (show w + 1 ≤ 2*w by omega)
    nlinarith only [h1, h2]
  have hroundR : (b : ℝ) ≤ 2 * a * w := by exact_mod_cast hround
  by_cases ht : t ≤ K * b
  · obtain ⟨p, hp, htp, hpend⟩ := hT t (by omega)
    have hscale : (t : ℝ) ≤ (2 * (a : ℝ) * K) * w := calc
      (t : ℝ) ≤ K * (b : ℝ) := by exact_mod_cast ht
      _ ≤ K * (2 * (a : ℝ) * w) := mul_le_mul_of_nonneg_left hroundR hKpos.le
      _ = _ := by ring
    have hstep : δ * (t : ℝ) ≤ w := by
      dsimp [δ]
      rw [one_div, ← div_eq_inv_mul]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hscale])
    refine ⟨p, p, htp, ?_, hbt.trans_lt htp, hp, dvd_rfl⟩
    change p ≤ t + w
    exact_mod_cast (show (p : ℝ) ≤ t + (w : ℝ) by nlinarith only [hpend, hstep])
  · by_contra hnone
    have hmax (p : ℕ) (hp : p ∈ ((t+w).choose w).primeFactors) : p ≤ b :=
      le_of_not_gt fun h => hnone (of_large_factor h hp)
    have hlow := choose_lower hw ((Nat.mul_le_mul_left K hwb).trans (by omega : K*b ≤ t))
    have hupp := choose_upper (by omega : 0 < t+w) (by omega : w ≤ t+w) hmax
    have hpow : K ^ w ≤ (b ^ 2) ^ Nat.primeCounting b :=
      hlow.trans (hupp.trans (Nat.pow_le_pow_left htop _))
    have hpR : (K : ℝ) ^ w ≤ ((b : ℝ) ^ 2) ^ Nat.primeCounting b := by exact_mod_cast hpow
    have hlog := Real.log_le_log (pow_pos hKpos w) hpR
    simp only [Real.log_pow] at hlog
    change (Nat.primeCounting ⌊(b : ℝ)⌋₊ : ℝ) ≤ C * b / Real.log b at hπ
    rw [Nat.floor_natCast] at hπ
    have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have hπ' := (le_div_iff₀ (Real.log_pos hbR)).mp hπ
    have hbad := mul_lt_mul_of_pos_left hlogK (show 0 < (w : ℝ) by exact_mod_cast hw)
    have hroundC := mul_le_mul_of_nonneg_left hroundR hC.le
    norm_num at hlog
    nlinarith only [hlog, hπ', hbad, hroundC]

end OMA.Erdos137Low

/- An unconditional cubic-height case of the long-block conjecture.
Above the square threshold a binomial coefficient forces many distinct prime divisors.
If a prime p larger than the interval length occurs twice, its unique multiple is d*p^2.
The same d cannot account for two such primes, since successive squares are too far apart. -/

namespace Erdos137Cubic

open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

lemma square_count {m n b Q : ℕ} {s : Finset ℕ} (hb : 0 < b) (hnb : n ≤ b) (ht : m+n ≤ b^2*Q)
    (hlarge : ∀ p ∈ s, b < p)
    (hw : ∀ p ∈ s, ∃ d : ℕ, m < p^2*d ∧ p^2*d ≤ m+n) :
    s.card ≤ Q := by
  classical
  choose d hleft hright using (fun p : s => hw p p.property)
  have hpos (p : s) : 0 < d p := by
    by_contra! h
    have hz : d p = 0 := by omega
    have := hleft p
    simp [hz] at this
  have hle (p : s) : d p ≤ Q := by
    have hbig := hlarge p p.property
    have hprod := Nat.mul_le_mul_right (d p) (Nat.pow_le_pow_left hbig.le 2)
    exact Nat.le_of_mul_le_mul_left (hprod.trans ((hright p).trans ht)) (pow_pos hb _)
  let f (p : s) : Fin Q := ⟨d p - 1, by have := hpos p; have := hle p; omega⟩
  have different (p q : s) (hpq : (p : ℕ) < q) (heq : d p = d q) : False := by
    have hp := hnb.trans_lt (hlarge p p.property)
    have hgap : (p : ℕ)^2+(n+1) ≤ (q : ℕ)^2 := by
      nlinarith only [Nat.mul_self_le_mul_self (show (p : ℕ)+1 ≤ q by omega),hp]
    have hg := Nat.mul_le_mul_right (d p) hgap
    rw [Nat.add_mul] at hg
    have hh : n+1 ≤ (n+1)*d p := Nat.le_mul_of_pos_right _ (hpos p)
    have h1 := hleft p
    have h2 := hright q
    rw [← heq] at h2
    omega
  have hinj : Function.Injective f := by
    intro p q h
    have h' : d p - 1 = d q - 1 := congrArg Fin.val h
    have he : d p = d q := by have := hpos p; have := hpos q; omega
    apply Subtype.ext
    rcases lt_trichotomy (p : ℕ) q with hlt | heq | hgt
    · exact (different p q hlt he).elim
    · exact heq
    · exact (different q p hgt he.symm).elim
  simpa using Fintype.card_le_of_injective f hinj

lemma large_support {m n : ℕ} (hn : 8 ≤ n) (hl : n^2 < m+n) (hu : m+n ≤ n^4) :
    n ≤ 8 * ((m+n).choose n).primeFactors.card := by
  let B := (m+n).choose n
  let F := B.primeFactors
  have hn' : 1 < n := by omega
  have hhalf : n ≤ (n/2)^2 := by
    have ha : 3 ≤ n/2 := by omega
    have hb : n ≤ 2*(n/2)+1 := by omega
    nlinarith only [ha, hb, Nat.mul_le_mul_left (n/2) ha]
  have hsmall : n/2*n ≤ m := by
    have h1 : n/2+1 ≤ n := by omega
    nlinarith only [Nat.mul_le_mul_right n h1, hl]
  have hlow := OMA.Erdos137Low.choose_lower (by omega : 0 < n) hsmall
  have hupper : B ≤ (m+n)^F.card := calc
    B = ∏ p ∈ F, p ^ B.factorization p :=
      (Nat.prod_factorization_pow_eq_self (Nat.choose_pos (by omega : n ≤ m+n)).ne').symm
    _ ≤ ∏ _p ∈ F, (m+n) :=
      Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
    _ = _ := Finset.prod_const _
  have hpow : n ^ n ≤ n ^ (8 * F.card) := calc
    n^n ≤ ((n/2)^2)^n := Nat.pow_le_pow_left hhalf _
    _ = ((n/2)^n)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ B^2 := Nat.pow_le_pow_left hlow _
    _ ≤ ((n^4)^F.card)^2 := Nat.pow_le_pow_left
      (hupper.trans (Nat.pow_le_pow_left hu _)) _
    _ = n^(8*F.card) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_right hn' h).not_ge hpow

lemma term_of_factor {m n p : ℕ} (hp : p ∈ ((m+n).choose n).primeFactors) :
    ∃ x ∈ Finset.Ioc m (m+n), p ∣ x := by
  have hd : p ∣ (m+n).descFactorial n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hp) _
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hpi⟩ := ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff _).mp hd
  rw [Finset.mem_range] at hi
  exact ⟨m+n-i, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpi⟩

lemma high_interval {m n b k Q : ℕ} (hn : 8 ≤ n) (hnb : n ≤ b) (hlo : n^2 < m+n)
    (hhi : m+n ≤ n^4) (hq : m+n ≤ b^2*Q)
    (hcount : 8 * (Nat.primeCounting b + Q + k) ≤ n) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ (∏ x ∈ Finset.Ioc m (m+n), x) ∧ ¬ p^2 ∣ (∏ x ∈ Finset.Ioc m (m+n), x) := by
  classical
  let F := ((m+n).choose n).primeFactors
  let s := F.filter (fun p => p ≤ b)
  let L := F.filter (fun p => ¬p ≤ b)
  let repeated (p : ℕ) := ∃ x ∈ Finset.Ioc m (m+n), p^2 ∣ x
  let bad := L.filter repeated
  let good := L.filter (fun p => ¬repeated p)
  have hs : s.card ≤ Nat.primeCounting b := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,hpn⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpn,Nat.prime_of_mem_primeFactors hp⟩
  have hb : bad.card ≤ Q := by
    apply square_count (m := m) (n := n) (by omega) hnb hq
    · intro p hp
      exact lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp
      obtain ⟨x,hx,d,hd⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hx
      exact ⟨d,hd ▸ hl,hd ▸ hr⟩
  have hsplit : s.card + L.card = F.card := Finset.card_filter_add_card_filter_not ..
  have hsplit' : bad.card + good.card = L.card := Finset.card_filter_add_card_filter_not ..
  have hF : n ≤ 8*F.card := large_support hn hlo hhi
  obtain ⟨P,hsub,hcard⟩ := Finset.exists_subset_card_eq (show k ≤ good.card by omega)
  refine ⟨P,hcard,?_⟩
  intro p hp
  obtain ⟨hpL,hgood⟩ := Finset.mem_filter.mp (hsub hp)
  obtain ⟨hpF,hpn⟩ := Finset.mem_filter.mp hpL
  obtain ⟨x,hx,hd⟩ := term_of_factor hpF
  have hprime := Nat.prime_of_mem_primeFactors hpF
  exact ⟨hprime,transfer_factor (Or.inl (hnb.trans (le_of_lt (lt_of_not_ge hpn)))) hx hprime hd
    (fun h => hgood ⟨x,hx,h⟩)⟩

/-- The packing argument in the first reduction, with its square-threshold hypothesis discharged. -/
theorem low_interval (k : ℕ) : ∀ᶠ n in Filter.atTop, ∀ m : ℕ, 0 < m → m+n ≤ n^2 →
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ (∏ x ∈ Finset.Ioc m (m+n), x) ∧ ¬ p^2 ∣ (∏ x ∈ Finset.Ioc m (m+n), x) := by
  classical
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 (OMA.Erdos137Low.low_height (k+1) (by omega))
  apply Filter.eventually_atTop.2
  refine ⟨max (2*B) 8, ?_⟩
  intro n hn m hm hwhole
  let b := min n ((m + n) / 2)
  let s := m + n - b
  let w := b / (k + 1)
  have hbn : b ≤ n := min_le_left _ _
  have hbh : b ≤ (m + n) / 2 := min_le_right _ _
  have hBb : B ≤ b := le_min (by omega) (by omega)
  have hsb : b ≤ s := by dsimp [s]; omega
  have hsm : m ≤ s := by dsimp [s]; omega
  have htop : s + b = m + n := by dsimp [s]; omega
  have hthreshold : m+n ≤ b^2 := by
    by_cases h : n ≤ (m+n)/2
    · simpa [b,min_eq_left h] using hwhole
    · have heq : b = (m+n)/2 := min_eq_right (by omega)
      have hge : 3 ≤ b := by omega
      have hmax : m+n ≤ 2*b+1 := by omega
      nlinarith only [Nat.mul_le_mul_right b hge,hge,hmax]
  have hblock (t : ℕ) (ht : b ≤ t) (hfit : t+w ≤ m+n) :
      ∃ x p : ℕ, t < x ∧ x ≤ t+w ∧ b < p ∧ p.Prime ∧ p ∣ x ∧ ¬ p^2 ∣ x := by
    obtain ⟨x,p,hx,hx',hb,hp,hd⟩ := hB b hBb t ht (hfit.trans hthreshold)
    refine ⟨x,p,hx,hx',hb,hp,hd,?_⟩
    intro h
    have h1 := Nat.le_of_dvd (by omega : 0 < x) h
    have h2 : b^2 < p^2 := Nat.pow_lt_pow_left hb (by decide)
    omega
  have hpack : k * w ≤ b := calc
    k * w ≤ (k + 1) * w := Nat.mul_le_mul_right w (by omega)
    _ ≤ b := by simpa [w, Nat.mul_comm] using Nat.div_mul_le_self b (k + 1)
  have hblocks (i : Fin k) := hblock (s + i.val * w) (by omega) (by
    have hi := (Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.isLt)).trans hpack
    rw [Nat.succ_mul] at hi
    omega)
  choose x p hleft hright hbig hprime hd hsq using hblocks
  have hmem (i : Fin k) : x i ∈ Finset.Ioc m (m + n) := by
    have hstop := Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hstop
    exact Finset.mem_Ioc.mpr ⟨by have := hleft i; omega, by have := hright i; omega⟩
  have hsize (i : Fin k) : n ≤ p i ∨ m + n < 2 * p i := by
    have hi := hbig i
    by_cases h : n ≤ (m + n) / 2
    · rw [show b = n from min_eq_left h] at hi
      exact Or.inl (by omega)
    · rw [show b = (m + n) / 2 from min_eq_right (by omega)] at hi
      exact Or.inr (by omega)
  have hmono : StrictMono x := by
    intro i j hij
    have hstep := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (show i.val < j.val from hij))
    rw [Nat.succ_mul] at hstep
    have hi := hright i
    have hj := hleft j
    omega
  have hinj : Function.Injective p := by
    intro i j heq
    exact hmono.injective (unique_multiple (hsize i) (hmem i) (hmem j) (hd i) (heq ▸ hd j))
  refine ⟨Finset.univ.image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hprime i, transfer_factor (hsize i) (hmem i) (hprime i) (hd i) (hsq i)⟩

/-- A convenient natural-number form of the elementary prime-counting upper estimate. -/
lemma sparse_primes (M : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, M * Nat.primeCounting n ≤ n := by
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hpc := hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop ((M : ℝ)*(Real.log 4+1))
  filter_upwards [hpc,hlog,Filter.eventually_ge_atTop 2] with n hp hl hn
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change (M : ℝ)*(Real.log 4+1) ≤ Real.log (n : ℝ) at hl
  change (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) ≤ (Real.log 4+1) * n / Real.log n at hp
  rw [Nat.floor_natCast] at hp
  have hp' := (le_div_iff₀ hlogpos).mp hp
  have hlt := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Nat.primeCounting n) : (0:ℝ) ≤ _)
  have hpos : 0 < Real.log 4+1 := by positivity
  exact_mod_cast (le_of_mul_le_mul_right (a := Real.log 4+1) (b := (M : ℝ)*Nat.primeCounting n)
    (c := (n : ℝ)) (by nlinarith only [hp',hlt]) hpos)

/-- For each fixed multiplier A and requested count k, the full exponent-one conclusion
holds for every sufficiently long interval ending at most A times the cube of its length. -/
theorem cubic_height (A k : ℕ) : ∀ᶠ n in Filter.atTop, ∀ m : ℕ, 0 < m → m+n ≤ A*n^3 →
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ (∏ x ∈ Finset.Ioc m (m+n), x) ∧ ¬ p^2 ∣ (∏ x ∈ Finset.Ioc m (m+n), x) := by
  let C := 32*(A+1)
  have hc : 0 < C := by dsimp [C]; omega
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 (sparse_primes (C*32))
  filter_upwards [low_interval k,Filter.eventually_ge_atTop (max (max T A) (32*(k+1)))] with n low hn
  intro m hm ht
  by_cases h : m+n ≤ n^2
  · exact low m hm h
  have hnb : n ≤ C*n := Nat.le_mul_of_pos_left _ hc
  have hπ : 32*Nat.primeCounting (C*n) ≤ n := by
    apply Nat.le_of_mul_le_mul_left (c := C) _ hc
    simpa [Nat.mul_assoc] using hT (C*n) (by omega)
  have hhi : m+n ≤ n^4 := calc
    m+n ≤ A*n^3 := ht
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  apply high_interval (b := C*n) (Q := n/32+1) (by omega) hnb (by omega) hhi ?_ (by omega)
  have hr : n ≤ 32*(n/32+1) := by omega
  have hcoeff : 32*A ≤ C^2 := calc
    32*A ≤ C := by dsimp [C]; omega
    _ ≤ C^2 := Nat.le_self_pow (by decide) _
  have hm' : 32*(m+n) ≤ 32*((C*n)^2*(n/32+1)) := calc
    32*(m+n) ≤ 32*(A*n^3) := Nat.mul_le_mul_left _ ht
    _ = (32*A)*n^2*n := by ring
    _ ≤ C^2*n^2*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
    _ ≤ C^2*n^2*(32*(n/32+1)) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring
  omega

end Erdos137Cubic

/- Divided differences on integer nodes, for a reciprocal and a squared reciprocal. -/
namespace H1Divided

noncomputable def dd (u : ℕ → ℕ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => v i
  | r+1, i => (dd u v r (i+1)-dd u v r i) / ((u (i+r+1):ℝ) - u i)

private lemma gap_ge {u : ℕ → ℕ} (hu : StrictMono u) (i r : ℕ) :
    (1:ℝ) ≤ (u (i+r+1):ℝ) - u i := by
  have h := hu (show i < i+r+1 by omega)
  have h' : u i+1 ≤ u (i+r+1) := h
  have hc : (u i:ℝ)+1 ≤ u (i+r+1) := by exact_mod_cast h'
  linarith

theorem error_bound {u : ℕ → ℕ} (hu : StrictMono u) (v z : ℕ → ℝ) (δ : ℝ)
    (r i : ℕ) (h : ∀ k ≤ r, |v (i+k)-z (i+k)| ≤ δ) :
    |dd u v r i-dd u z r i| ≤ 2^r*δ := by
  induction r generalizing i with
  | zero => simpa [dd] using h 0 (by omega)
  | succ r ih =>
    let g := (u (i+r+1):ℝ) - u i
    have hg : 1 ≤ g := gap_ge hu _ _
    have h1 := ih (i+1) (by
      intro k hk
      rw [show i+1+k=i+(k+1) by omega]
      exact h (k+1) (by omega))
    have h0 := ih i (fun k hk => h k (by omega))
    have hid : dd u v (r+1) i-dd u z (r+1) i =
        ((dd u v r (i+1)-dd u z r (i+1))-(dd u v r i-dd u z r i))/g := by
      simp only [dd,g]; ring
    rw [hid,abs_div,abs_of_pos (by linarith : 0 < g)]
    refine (div_le_self (abs_nonneg _) hg).trans ?_
    exact (abs_sub _ _).trans (by rw [pow_succ]; linarith only [h1,h0])

theorem integral_scaled {u : ℕ → ℕ} (hu : StrictMono u) (z : ℕ → ℤ) (L : ℕ)
    (r i : ℕ) (h : ∀ a b : ℕ, i ≤ a → a < b → b ≤ i+r → u b-u a ∣ L) :
    ∃ w : ℤ, (L:ℝ)^r * dd u (fun j => (z j:ℝ)) r i = w := by
  induction r generalizing i with
  | zero => exact ⟨z i,by simp [dd]⟩
  | succ r ih =>
    obtain ⟨z1,h1⟩ := ih (i+1) (fun a b ha hab hb => h a b (by omega) hab (by omega))
    obtain ⟨z0,h0⟩ := ih i (fun a b ha hab hb => h a b ha hab (by omega))
    obtain ⟨q,hq⟩ := h i (i+r+1) (by omega) (by omega) (by omega)
    have hnat := hu (show i < i+r+1 by omega)
    have hqR : (L:ℝ) = ((u (i+r+1):ℝ)-u i)*q := by
      rw [←Nat.cast_sub hnat.le, ←Nat.cast_mul, hq]
    have hg : (u (i+r+1):ℝ)-u i ≠ 0 := by have := gap_ge hu i r; linarith
    refine ⟨(q:ℤ)*(z1-z0),?_⟩
    push_cast
    simp only [dd,pow_succ]
    rw [mul_div_assoc',div_eq_iff hg,←h1,←h0]
    linear_combination ((L:ℝ)^r*(dd u (fun j => (z j:ℝ)) r (i+1) - dd u (fun j => (z j:ℝ)) r i)) * hqR

noncomputable def invProduct (x : ℕ → ℝ) (i r : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (r+1), (x (i+k))⁻¹

noncomputable def invSum (x : ℕ → ℝ) (i r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r+1), (x (i+k))⁻¹

private lemma end_products (x : ℕ → ℝ) (hx : ∀ i, x i ≠ 0) (i r : ℕ) :
    invProduct x (i+1) r = invProduct x i (r+1)*x i ∧
    invProduct x i r = invProduct x i (r+1)*x (i+r+1) := by
  constructor
  · simp only [invProduct,Finset.prod_range_succ' (n := r+1)]
    simp [Nat.add_assoc,Nat.add_comm 1, hx]
  · simp only [invProduct,Finset.prod_range_succ (n := r+1)]
    rw [Nat.add_assoc]
    field_simp [hx]

private lemma end_sums (x : ℕ → ℝ) (i r : ℕ) :
    invSum x (i+1) r = invSum x i (r+1)-(x i)⁻¹ ∧
    invSum x i r = invSum x i (r+1)-(x (i+r+1))⁻¹ := by
  constructor
  · simp only [invSum,Finset.sum_range_succ' (n := r+1)]
    simp [Nat.add_assoc,Nat.add_comm 1]
  · simp only [invSum,Finset.sum_range_succ (n := r+1)]
    simp [Nat.add_assoc]

/-- The two exact divided differences, for all orders. The factors in each
product have the same sign when the affine denominator is positive. -/
theorem reciprocal_differences {u : ℕ → ℕ} (hu : StrictMono u) {a h : ℝ}
    (hx : ∀ i, a+h*u i ≠ 0) (N : ℝ) (r i : ℕ) :
    let x := fun i => a+h*u i
    dd u (fun j => N/(x j)) r i = N*(-h)^r*invProduct x i r ∧
    dd u (fun j => N/(x j)^2) r i = N*(-h)^r*invProduct x i r*invSum x i r := by
  let x := fun i => a+h*u i
  change dd u (fun j => N/(x j)) r i = N*(-h)^r*invProduct x i r ∧
    dd u (fun j => N/(x j)^2) r i = N*(-h)^r*invProduct x i r*invSum x i r
  induction r generalizing i with
  | zero => simp [dd,invProduct,invSum,div_eq_mul_inv,pow_two,mul_assoc]
  | succ r ih =>
    let g := (u (i+r+1):ℝ) - u i
    have hg : g ≠ 0 := by have hh : 1 ≤ g := gap_ge hu i r; linarith
    have hid : x (i+r+1)-x i = h*g := by dsimp [x,g]; ring
    obtain ⟨p1,p0⟩ := end_products x hx i r
    obtain ⟨s1,s0⟩ := end_sums x i r
    obtain ⟨ia,ib⟩ := ih (i+1)
    obtain ⟨ja,jb⟩ := ih i
    constructor
    · change (_ - _)/g = _
      rw [ia,ja,p1,p0,div_eq_iff hg,pow_succ]
      linear_combination -(N*(-h)^r*invProduct x i (r+1))*hid
    · change (_ - _)/g = _
      rw [ib,jb,p1,p0,s1,s0,div_eq_iff hg,pow_succ]
      have ha := mul_inv_cancel₀ (hx i)
      have hb := mul_inv_cancel₀ (hx (i+r+1))
      linear_combination -(N*(-h)^r*invProduct x i (r+1)*invSum x i (r+1))*hid -
        (N*(-h)^r*invProduct x i (r+1))*ha + (N*(-h)^r*invProduct x i (r+1))*hb

end H1Divided

/-- Spacing constant for the common denominator: the per-difference-class
AM-GM factors $\prod_{d=1}^r (d/(r+1-d))^{r+1-d} \le 1$. -/
noncomputable def classFactor (r : ℕ) : ℝ :=
  ∏ d ∈ Finset.Ioc 0 r, ((d : ℝ) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d)

lemma classFactor_nonneg (r : ℕ) : 0 ≤ classFactor r :=
  Finset.prod_nonneg fun d _ => by positivity

lemma prod_le_pow_mean_aux {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hs : s.Nonempty) :
    ∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ s.card := by
  have hcard : 0 < s.card := Finset.card_pos.mpr hs
  have key := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) a
    (fun _ _ => by norm_num)
    (by simp [Finset.sum_const, hcard])
    ha
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, Real.rpow_one] at key
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg ha) _) key s.card
  rwa [Real.rpow_inv_natCast_pow (Finset.prod_nonneg ha) hcard.ne'] at h

lemma sum_diff_le_aux {u : ℕ → ℕ} {r M : ℕ} (hb : ∀ i ≤ r, u i ≤ M)
    {d : ℕ} (hd1 : 1 ≤ d) (hdr : d ≤ r) :
    ∑ i ∈ Finset.range (r + 1 - d), (((u (i + d) : ℕ) : ℝ) - ((u i : ℕ) : ℝ))
      ≤ (d : ℝ) * (M : ℝ) := by
  set f : ℕ → ℝ := fun j => ((u j : ℕ) : ℝ) with hf
  have htop : ∑ j ∈ Finset.Ico (r + 1 - d) (r + 1), f j ≤ (d : ℝ) * (M : ℝ) := by
    calc _ ≤ ∑ _j ∈ Finset.Ico (r + 1 - d) (r + 1), (M : ℝ) :=
          Finset.sum_le_sum fun j hj => by
            have hj2 := Finset.mem_Ico.mp hj
            show ((u j : ℕ) : ℝ) ≤ (M : ℝ)
            exact_mod_cast hb j (by omega)
      _ = (d : ℝ) * (M : ℝ) := by
          have hcard : (r + 1) - (r + 1 - d) = d := by omega
          rw [Finset.sum_const, Nat.card_Ico, hcard]
          simp [nsmul_eq_mul]
  have hbot : 0 ≤ ∑ j ∈ Finset.range d, f j :=
    Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h1 : ∑ i ∈ Finset.range (r + 1 - d), f (i + d)
      = ∑ j ∈ Finset.Ico d (r + 1), f j := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm]
  have h2 : ∑ j ∈ Finset.range (r + 1), f j
      = ∑ j ∈ Finset.range d, f j + ∑ j ∈ Finset.Ico d (r + 1), f j :=
    (Finset.sum_range_add_sum_Ico f (by omega)).symm
  have h3 : ∑ j ∈ Finset.range (r + 1), f j
      = ∑ j ∈ Finset.range (r + 1 - d), f j + ∑ j ∈ Finset.Ico (r + 1 - d) (r + 1), f j :=
    (Finset.sum_range_add_sum_Ico f (by omega)).symm
  show ∑ i ∈ Finset.range (r + 1 - d), (f (i + d) - f i) ≤ (d : ℝ) * (M : ℝ)
  rw [Finset.sum_sub_distrib]
  linarith [htop, hbot, h1, h2, h3]

lemma class_prod_le {u : ℕ → ℕ} {r M : ℕ} (hu : StrictMono u) (hb : ∀ i ≤ r, u i ≤ M)
    {d : ℕ} (hd : d ∈ Finset.Ioc 0 r) :
    ∏ i ∈ Finset.range (r + 1 - d), (((u (i + d) - u i : ℕ)) : ℝ)
      ≤ (((d : ℝ) * (M : ℝ)) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d) := by
  obtain ⟨hd0, hdr⟩ := Finset.mem_Ioc.mp hd
  have hnn : ∀ i ∈ Finset.range (r + 1 - d), (0 : ℝ) ≤ (((u (i + d) - u i : ℕ)) : ℝ) :=
    fun i _ => Nat.cast_nonneg _
  have hsne : (Finset.range (r + 1 - d)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  have hsum : ∑ i ∈ Finset.range (r + 1 - d), (((u (i + d) - u i : ℕ)) : ℝ)
      ≤ (d : ℝ) * (M : ℝ) := by
    calc ∑ i ∈ Finset.range (r + 1 - d), (((u (i + d) - u i : ℕ)) : ℝ)
        = ∑ i ∈ Finset.range (r + 1 - d), (((u (i + d) : ℕ) : ℝ) - ((u i : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun i _ =>
            Nat.cast_sub (hu.monotone (Nat.le_add_right i d))
      _ ≤ (d : ℝ) * (M : ℝ) := sum_diff_le_aux hb hd0 hdr
  have hpos : (0 : ℝ) < ((r + 1 - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + 1 - d)
  calc ∏ i ∈ Finset.range (r + 1 - d), (((u (i + d) - u i : ℕ)) : ℝ)
      ≤ ((∑ i ∈ Finset.range (r + 1 - d), (((u (i + d) - u i : ℕ)) : ℝ))
          / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d) := by
        simpa only [Finset.card_range] using prod_le_pow_mean_aux hnn hsne
    _ ≤ (((d : ℝ) * (M : ℝ)) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d) :=
        pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg hnn) (Nat.cast_nonneg _))
          ((div_le_div_iff_of_pos_right hpos).mpr hsum) _

lemma classFactor_factor_le_one {r d : ℕ} (hd : d ∈ Finset.Ioc 0 r) :
    ((d : ℝ) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d)
      * (((r + 1 - d : ℕ) : ℝ) / (d : ℝ)) ^ d ≤ 1 := by
  obtain ⟨hd0, hdr⟩ := Finset.mem_Ioc.mp hd
  set e : ℕ := r + 1 - d with he
  have hed : d + e = r + 1 := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hepos : (0 : ℝ) < (e : ℝ) := by
    have : 0 < e := by omega
    exact_mod_cast this
  by_cases hde : d ≤ e
  · have ht0 : (0 : ℝ) ≤ (d : ℝ) / (e : ℝ) := div_nonneg hdpos.le hepos.le
    have ht1 : (d : ℝ) / (e : ℝ) ≤ 1 := by
      rw [div_le_one hepos]
      exact_mod_cast hde
    have hfactor : ((d : ℝ) / (e : ℝ)) ^ e * (((e : ℝ)) / (d : ℝ)) ^ d
        = ((d : ℝ) / (e : ℝ)) ^ (e - d) := by
      nth_rewrite 2 [show e = (e - d) + d from (Nat.sub_add_cancel hde).symm]
      rw [pow_add]
      have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
      have hene : (e : ℝ) ≠ 0 := hepos.ne'
      field_simp
      rw [← mul_pow]
      have h1 : ((d : ℝ) / (e : ℝ)) * ((e : ℝ) / (d : ℝ)) = 1 := by field_simp
      rw [h1, one_pow]
    rw [hfactor]
    exact pow_le_one₀ ht0 ht1
  · have hlt : e < d := by omega
    have hs0 : (0 : ℝ) ≤ (e : ℝ) / (d : ℝ) := div_nonneg hepos.le hdpos.le
    have hs1 : (e : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hdpos]
      exact_mod_cast hlt.le
    have hfactor : ((d : ℝ) / (e : ℝ)) ^ e * (((e : ℝ)) / (d : ℝ)) ^ d
        = (((e : ℝ)) / (d : ℝ)) ^ (d - e) := by
      nth_rewrite 3 [show d = (d - e) + e from (Nat.sub_add_cancel hlt.le).symm]
      rw [pow_add, ← inv_div, inv_pow,
        mul_comm (((e : ℝ) / (d : ℝ)) ^ (d - e)) (((e : ℝ) / (d : ℝ)) ^ e),
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (div_ne_zero hepos.ne' hdpos.ne')), one_mul]
    rw [hfactor]
    exact pow_le_one₀ hs0 hs1

lemma classFactor_reindex (r : ℕ) :
    classFactor r = ∏ d ∈ Finset.Ioc 0 r, (((r + 1 - d : ℕ) : ℝ) / (d : ℝ)) ^ d := by
  unfold classFactor
  apply Finset.prod_bij (fun d _ => r + 1 - d)
  · intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hd
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro d1 hd1 d2 hd2 h
    obtain ⟨-, h1⟩ := Finset.mem_Ioc.mp hd1
    obtain ⟨-, h2⟩ := Finset.mem_Ioc.mp hd2
    omega
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp he
    exact ⟨r + 1 - e, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hd
    have he : r + 1 - (r + 1 - d) = d := by omega
    rw [he]

lemma classFactor_le_one (r : ℕ) : classFactor r ≤ 1 := by
  have hnn := classFactor_nonneg r
  have hsq : (classFactor r) ^ 2 ≤ 1 := by
    calc (classFactor r) ^ 2
        = ∏ d ∈ Finset.Ioc 0 r,
            (((d : ℝ) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d)
              * (((r + 1 - d : ℕ) : ℝ) / (d : ℝ)) ^ d) := by
          rw [pow_two]
          nth_rewrite 2 [classFactor_reindex r]
          unfold classFactor
          rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ _d ∈ Finset.Ioc 0 r, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun d _ => by positivity) (fun d hd => classFactor_factor_le_one hd)
      _ = 1 := by simp
  by_contra hcon
  push_neg at hcon
  have h2 := one_lt_pow₀ hcon (show (2 : ℕ) ≠ 0 by norm_num)
  linarith

/- Integer divided differences rule out dense clusters of near-integer values. -/
namespace H1Cell
open H1Divided

def commonDen (u : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∏ d ∈ Finset.Ioc 0 r, ∏ i ∈ Finset.range (r+1-d), (u (i+d)-u i)

lemma den_pos {u : ℕ → ℕ} (hu : StrictMono u) (r : ℕ) : 0 < commonDen u r :=
  Finset.prod_pos fun d hd => Finset.prod_pos fun i _ =>
    Nat.sub_pos_of_lt (hu (by have := (Finset.mem_Ioc.mp hd).1; omega))

lemma den_dvd {u : ℕ → ℕ} (hu : StrictMono u) {r i j : ℕ} (hij : i < j) (hj : j ≤ r) :
    u j-u i ∣ commonDen u r := by
  have h₁ := Finset.dvd_prod_of_mem (fun b => u (b+(j-i))-u b)
    (Finset.mem_range.mpr (by omega : i < r+1-(j-i)))
  rw [Nat.add_sub_cancel' hij.le] at h₁
  exact h₁.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))

lemma den_bound {u : ℕ → ℕ} (hu : StrictMono u) {r M : ℕ} (hM : 1 ≤ M)
    (hb : ∀ i ≤ r, u i ≤ M) :
    (((commonDen u r : ℕ)) : ℝ)^r
      ≤ (classFactor r)^r * (M : ℝ)^((r*(r+1)/2)*r) := by
  have hsumIoc : ∑ d ∈ Finset.Ioc 0 r, (r+1-d) = r*(r+1)/2 := by
    have hIoc : Finset.Ioc 0 r = Finset.Ico 1 (r+1) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    calc ∑ d ∈ Finset.Ioc 0 r, (r+1-d) = ∑ i ∈ Finset.range r, (r-i) := by
          rw [hIoc, Finset.sum_Ico_eq_sum_range]
          apply Finset.sum_congr rfl
          intro i hi
          have := Finset.mem_range.mp hi
          omega
      _ = ∑ i ∈ Finset.range r, (r-1-i+1) :=
          Finset.sum_congr rfl fun i hi => by
            have := Finset.mem_range.mp hi
            omega
      _ = ∑ j ∈ Finset.range r, (j+1) := Finset.sum_range_reflect (fun j => j+1) r
      _ = r*(r+1)/2 := by
          have hrr : r*(r+1) = r*(r-1)+2*r := by
            rcases Nat.eq_zero_or_pos r with h | h
            · simp [h]
            · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
              simp
              ring
          simp only [Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const,
            Finset.card_range, smul_eq_mul, mul_one]
          omega
  have hprod : ((commonDen u r : ℕ) : ℝ)
      ≤ ∏ d ∈ Finset.Ioc 0 r, (((d : ℝ) * (M : ℝ)) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d) := by
    unfold commonDen
    simp only [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun d _ => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
      (fun d hd => class_prod_le hu hb hd)
  have halg : ∏ d ∈ Finset.Ioc 0 r, (((d : ℝ) * (M : ℝ)) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d)
      = classFactor r * (M : ℝ) ^ (r*(r+1)/2) := by
    unfold classFactor
    calc ∏ d ∈ Finset.Ioc 0 r, (((d : ℝ) * (M : ℝ)) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d)
        = ∏ d ∈ Finset.Ioc 0 r,
            (((d : ℝ) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d) * (M : ℝ) ^ (r + 1 - d)) :=
          Finset.prod_congr rfl fun d _ => by rw [div_pow, mul_pow, div_pow]; ring
      _ = (∏ d ∈ Finset.Ioc 0 r, ((d : ℝ) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d))
            * ∏ d ∈ Finset.Ioc 0 r, (M : ℝ) ^ (r + 1 - d) := Finset.prod_mul_distrib
      _ = (∏ d ∈ Finset.Ioc 0 r, ((d : ℝ) / ((r + 1 - d : ℕ) : ℝ)) ^ (r + 1 - d))
            * (M : ℝ) ^ (r*(r+1)/2) := by rw [Finset.prod_pow_eq_pow_sum, hsumIoc]
  calc (((commonDen u r : ℕ)) : ℝ)^r
      ≤ (classFactor r * (M : ℝ) ^ (r*(r+1)/2)) ^ r :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hprod.trans_eq halg) r
    _ = (classFactor r)^r * (M : ℝ)^((r*(r+1)/2)*r) := by rw [mul_pow, ←pow_mul]

/-- The rounded divided difference either vanishes or has absolute value
at least the reciprocal of a controlled integer. -/
theorem impossible {u : ℕ → ℕ} (hu : StrictMono u) {r M : ℕ} (hM : 1 ≤ M)
    (hb : ∀ i ≤ r, u i ≤ M) (f : ℕ → ℝ) (z : ℕ → ℤ) (δ : ℝ)
    (hz : ∀ i ≤ r, |f i - (z i:ℝ)| ≤ δ)
    (lower : 2^r*δ < |dd u f r 0|)
    (upper : (classFactor r)^r*(M:ℝ)^((r*(r+1)/2)*r)*(|dd u f r 0|+2^r*δ) < 1) : False := by
  let L := commonDen u r
  have hL : 0 < L := den_pos hu _
  have herr := error_bound hu f (fun i => (z i:ℝ)) δ r 0 (by simpa using hz)
  obtain ⟨w,hw⟩ := integral_scaled hu z L r 0 (fun a b ha hab hb => den_dvd hu hab (by omega))
  let v := dd u (fun i => (z i:ℝ)) r 0
  have hv : v ≠ 0 := by
    intro h
    change |dd u f r 0-v| ≤ _ at herr
    rw [h,sub_zero] at herr
    linarith
  have hLr : 0 < (L:ℝ)^r := by exact_mod_cast pow_pos hL r
  have hw' : w ≠ 0 := by
    intro h
    change (L:ℝ)^r*v = _ at hw
    rw [h,Int.cast_zero] at hw
    exact (mul_ne_zero hLr.ne' hv) hw
  have h1 : (1:ℝ) ≤ |(w:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |w| from (abs_pos.mpr hw' : 0 < |w|))
  have hvb : |v| ≤ |dd u f r 0|+2^r*δ := by
    have h := abs_sub (dd u f r 0) (dd u f r 0-v)
    rw [sub_sub_cancel] at h
    linarith
  have hdb : (L:ℝ)^r ≤ (classFactor r)^r * (M:ℝ)^((r*(r+1)/2)*r) :=
    den_bound hu hM hb
  rw [←hw,abs_mul,abs_of_pos hLr] at h1
  exact upper.not_ge (h1.trans (mul_le_mul hdb hvb (abs_nonneg _)
    (mul_nonneg (pow_nonneg (classFactor_nonneg r) r) (by positivity))))

private lemma prod_bounds {x : ℕ → ℝ} {n : ℝ} {r : ℕ} (hn : 0 < n)
    (hx : ∀ i ≤ r, n ≤ x i ∧ x i ≤ 2*n) :
    ((2*n)^(r+1))⁻¹ ≤ invProduct x 0 r ∧ invProduct x 0 r ≤ (n^(r+1))⁻¹ := by
  constructor
  · calc
      _ = ∏ _k ∈ Finset.range (r+1), (2*n)⁻¹ := by rw [Finset.prod_const,Finset.card_range,inv_pow]
      _ ≤ ∏ k ∈ Finset.range (r+1), (x k)⁻¹ := Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k hk =>
        inv_le_inv₀ (by positivity : 0 < 2*n) (hn.trans_le (hx k (by have := Finset.mem_range.mp hk; omega)).1) |>.mpr (by simpa using (hx k (by have := Finset.mem_range.mp hk; omega)).2))
      _ = _ := by simp [invProduct]
  · calc
      _ ≤ ∏ _k ∈ Finset.range (r+1), n⁻¹ := by
        unfold invProduct
        simp only [Nat.zero_add]
        apply Finset.prod_le_prod₀
        · intro k hk
          have hh := hn.trans_le (hx k (by have := Finset.mem_range.mp hk; omega)).1
          positivity
        · intro k hk
          obtain ⟨lo,_⟩ := hx k (by have := Finset.mem_range.mp hk; omega)
          exact (inv_le_inv₀ (hn.trans_le lo) hn).mpr lo
      _ = _ := by simp

private lemma sum_bounds {x : ℕ → ℝ} {n : ℝ} {r : ℕ} (hn : 0 < n)
    (hx : ∀ i ≤ r, n ≤ x i ∧ x i ≤ 2*n) :
    (2*n)⁻¹ ≤ invSum x 0 r ∧ invSum x 0 r ≤ (r+1:ℕ)*n⁻¹ := by
  unfold invSum
  simp only [Nat.zero_add]
  have one : (2*n)⁻¹ ≤ (x 0)⁻¹ :=
    (inv_le_inv₀ (by positivity : 0 < 2*n) (hn.trans_le (hx 0 (by omega)).1)).mpr (hx 0 (by omega)).2
  constructor
  · refine one.trans (Finset.single_le_sum (f := fun t => (x t)⁻¹) (fun k hk => ?_) (Finset.mem_range.mpr (by omega : 0 < r+1)))
    have hh := hn.trans_le (hx k (by have := Finset.mem_range.mp hk; omega)).1
    positivity
  · calc
      _ ≤ ∑ _k ∈ Finset.range (r+1), n⁻¹ := Finset.sum_le_sum (fun k hk => by
        obtain ⟨lo,_⟩ := hx k (by have := Finset.mem_range.mp hk; omega)
        exact (inv_le_inv₀ (hn.trans_le lo) hn).mpr lo)
      _ = _ := by simp

theorem reciprocal_bounds {u : ℕ → ℕ} (hu : StrictMono u) {N a h n : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hh : 0 < h) (hn : 0 < n) (r j : ℕ)
    (hj : j = 1 ∨ j = 2) (hx : ∀ i ≤ r, n ≤ a+h*u i ∧ a+h*u i ≤ 2*n) :
    let v := fun i => N/(a+h*u i)^j
    (N*h^r)/(2*n)^(r+j) ≤ |dd u v r 0| ∧
     |dd u v r 0| ≤ (r+1:ℕ)*(N*h^r)/n^(r+j) := by
  let x := fun i => a+h*u i
  have hxp (i : ℕ) : 0 < x i := by dsimp [x]; positivity
  have hr := reciprocal_differences hu (fun i => (hxp i).ne') N r 0
  have hp := prod_bounds (x := x) hn hx
  have hs := sum_bounds (x := x) hn hx
  have hP : 0 ≤ invProduct x 0 r := (by positivity : 0 ≤ ((2*n)^(r+1))⁻¹).trans hp.1
  have hS : 0 ≤ invSum x 0 r := (by positivity : 0 ≤ (2*n)⁻¹).trans hs.1
  have hcoef : 0 < N*h^r := by positivity
  have hrr : 1 ≤ (r+1:ℕ) := by omega
  have hr1 : dd u (fun i => N/x i) r 0 = N*(-h)^r*invProduct x 0 r := hr.1
  have hr2 : dd u (fun i => N/(x i)^2) r 0 = N*(-h)^r*invProduct x 0 r*invSum x 0 r := hr.2
  have hrR : (1:ℝ) ≤ (r+1:ℕ) := by exact_mod_cast hrr
  rcases hj with rfl|rfl
  · change _ ≤ |dd u (fun i => N/(x i)^1) r 0| ∧ |dd u (fun i => N/(x i)^1) r 0| ≤ _
    simp only [pow_one]
    rw [hr1]
    simp only [abs_mul,abs_pow,abs_neg,abs_of_pos hN,abs_of_pos hh,abs_of_nonneg hP,
      div_eq_mul_inv]
    exact ⟨mul_le_mul_of_nonneg_left hp.1 hcoef.le,
      (mul_le_mul_of_nonneg_left hp.2 hcoef.le).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hcoef.le hrR) (by positivity))⟩
  · change _ ≤ |dd u (fun i => N/(x i)^2) r 0| ∧ |dd u (fun i => N/(x i)^2) r 0| ≤ _
    rw [hr2]
    simp only [abs_mul,abs_pow,abs_neg,abs_of_pos hN,abs_of_pos hh,abs_of_nonneg hP,abs_of_nonneg hS]
    constructor
    · calc
        _ = N*h^r*((2*n)^(r+1))⁻¹*(2*n)⁻¹ := by rw [pow_succ (2*n) (r+1)]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hp.1 hcoef.le) hs.1 (by positivity)
          (mul_nonneg hcoef.le hP)
    · calc
        _ ≤ N*h^r*(n^(r+1))⁻¹*((r+1:ℕ)*n⁻¹) := mul_le_mul
          (mul_le_mul_of_nonneg_left hp.2 hcoef.le) hs.2 hS (by positivity)
        _ = _ := by rw [pow_succ n (r+1)]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

end H1Cell

namespace H1Count
open H1Divided

def Near (N p j : ℕ) (δ : ℝ) : Prop := ∃ z : ℤ, |(N:ℝ)/(p:ℝ)^j-z| ≤ δ

noncomputable def bad (N n H j : ℕ) (δ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioc n (n+H)).filter (fun p => Near N p j δ)

theorem cell_card {N n a s M r j : ℕ} {δ : ℝ} (hN : 0 < N) (hn : 0 < n)
    (ha : 0 < a) (hs : 0 < s) (hM : 0 < M) (hj : j = 1 ∨ j = 2)
    (lo : 2^r*δ < (N:ℝ)*(s:ℝ)^r/(2*n)^(r+j))
    (hi : (classFactor r)^r*(M:ℝ)^((r*(r+1)/2)*r)*((r+1:ℕ)*((N:ℝ)*(s:ℝ)^r)/(n:ℝ)^(r+j)+2^r*δ) < 1)
    (S : Finset ℕ) (hS : ∀ v ∈ S, v < M ∧ n ≤ a+s*v ∧ a+s*v ≤ 2*n ∧ Near N (a+s*v) j δ) :
    S.card ≤ r := by
  classical
  by_contra! hc
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (show r+1 ≤ S.card by omega)
  let e := T.orderEmbOfFin hT
  have hem (i : Fin (r+1)) := hS (e i) (hTS (T.orderEmbOfFin_mem hT i))
  let u (i : ℕ) := if h : i<r+1 then e ⟨i,h⟩ else M+i
  have hu : StrictMono u := by
    intro i j hij
    by_cases hj' : j < r+1
    · have hi' : i < r+1 := by omega
      simp only [u,dif_pos hi',dif_pos hj']
      exact e.strictMono (show (⟨i,hi'⟩ : Fin (r+1)) < ⟨j,hj'⟩ from hij)
    · by_cases hi' : i < r+1
      · simp only [u,dif_pos hi',dif_neg hj']
        have hh := (hem ⟨i,hi'⟩).1
        omega
      · simp only [u,dif_neg hi',dif_neg hj']
        omega
  have hall (i : ℕ) (hi : i ≤ r) : u i < M ∧ n ≤ a+s*u i ∧ a+s*u i ≤ 2*n ∧ Near N (a+s*u i) j δ := by
    have hh : i < r+1 := by omega
    simpa only [u,dif_pos hh] using hem ⟨i,hh⟩
  let z (i : ℕ) := if hi : i ≤ r then (hall i hi).2.2.2.choose else 0
  let f (i : ℕ) := (N:ℝ)/((a:ℝ)+(s:ℝ)*u i)^j
  have hfb := H1Cell.reciprocal_bounds (u := u) hu (N := (N:ℝ)) (a := (a:ℝ)) (h := (s:ℝ))
    (n := (n:ℝ)) (by exact_mod_cast hN) (by exact_mod_cast ha) (by exact_mod_cast hs)
    (by exact_mod_cast hn) r j hj (fun i hi => by
      exact ⟨by exact_mod_cast (hall i hi).2.1, by exact_mod_cast (hall i hi).2.2.1⟩)
  apply H1Cell.impossible hu hM (fun i hi => (hall i hi).1.le) f z δ
  · intro i hi
    simpa only [z,dif_pos hi,f,Nat.cast_add,Nat.cast_mul] using (hall i hi).2.2.2.choose_spec
  · exact lo.trans_le hfb.1
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add hfb.2 le_rfl)
      (mul_nonneg (pow_nonneg (classFactor_nonneg r) r) (by positivity))) hi

theorem bad_card {N n H s M r j : ℕ} {δ : ℝ} (hN : 0 < N) (hn : 0 < n)
    (hH : H ≤ n) (hs : 0 < s) (hM : 0 < M) (hj : j = 1 ∨ j = 2)
    (lo : 2^r*δ < (N:ℝ)*(s:ℝ)^r/(2*n)^(r+j))
    (hi : (classFactor r)^r*(M:ℝ)^((r*(r+1)/2)*r)*((r+1:ℕ)*((N:ℝ)*(s:ℝ)^r)/(n:ℝ)^(r+j)+2^r*δ) < 1) :
    ((bad N n H j δ).card:ℝ) ≤ r*((H:ℝ)/M+s) := by
  classical
  let A (b v : ℕ) := n+1+b*M*s+v
  let S (b v : ℕ) := (Finset.range M).filter (fun u => A b v+s*u ∈ bad N n H j δ)
  let F (b v : ℕ) := (S b v).image (fun u => A b v+s*u)
  have hF (b v : ℕ) : (F b v).card ≤ r := by
    apply Finset.card_image_le.trans
    apply cell_card hN hn (show 0 < A b v by dsimp [A]; omega) hs hM hj lo hi
    intro u hu
    obtain ⟨hum,hp⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp,hnear⟩ := Finset.mem_filter.mp (show A b v+s*u ∈ bad N n H j δ from hp)
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hp
    exact ⟨Finset.mem_range.mp hum,h1.le,by omega,hnear⟩
  let B := H/(s*M)+1
  have cover : bad N n H j δ ⊆ (Finset.range B).biUnion (fun b => (Finset.range s).biUnion (F b)) := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    let t := p-(n+1)
    let q := t/s
    let b := q/M
    let u := q%M
    let v := t%s
    have ht : t ≤ H := by dsimp [t]; omega
    have hb : b < B := by
      dsimp [b,q,B]
      rw [Nat.div_div_eq_div_mul]
      have hh := Nat.div_le_div_right (c := s*M) ht
      omega
    have hv : v < s := Nat.mod_lt _ hs
    have hu : u < M := Nat.mod_lt _ hM
    have ht' : v+s*q = t := Nat.mod_add_div t s
    have hq : u+M*b = q := Nat.mod_add_div q M
    have he : A b v+s*u = p := by
      have ht2 : v+s*u+b*M*s=t := by rw [←ht',←hq]; ring
      dsimp [A,t] at *
      omega
    refine Finset.mem_biUnion.mpr ⟨b,Finset.mem_range.mpr hb,?_⟩
    refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_range.mpr hv,?_⟩
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,he ▸ hp⟩,he⟩
  have hbc : (bad N n H j δ).card ≤ B*(s*r) := by
    refine (Finset.card_le_card cover).trans ?_
    simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul (Finset.range B)
      (fun b => (Finset.range s).biUnion (F b)) (s*r) (fun b _ => by
        simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul (Finset.range s)
          (F b) r (fun v _ => hF b v))
  have hq := Nat.div_mul_le_self H (s*M)
  have hqR : (H/(s*M):ℕ)*(s:ℝ)*(M:ℝ) ≤ H := by exact_mod_cast (by simpa [Nat.mul_assoc] using hq : H/(s*M)*s*M ≤ H)
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hh := (le_div_iff₀ hM').mpr hqR
  calc
    _ ≤ (B:ℝ)*((s:ℝ)*r) := by exact_mod_cast hbc
    _ = (r:ℝ)*((H/(s*M):ℕ)*(s:ℝ)+s) := by dsimp [B]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) (by positivity)

end H1Count

namespace H1Scale
open Filter Real

lemma log_power_small (A : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (log (n:ℝ))^A ≤ n := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num : (0:ℝ)<1)).bound (inv_pos.mpr hC)
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually h,eventually_ge_atTop 1] with n hn hn1
  change ‖(log (n:ℝ))^(A:ℝ)‖ ≤ C⁻¹*‖(n:ℝ)^(1:ℝ)‖ at hn
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn1)
  rw [rpow_natCast,rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hn
  have hh := mul_le_mul_of_nonneg_left hn hC.le
  rwa [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at hh

lemma stride {n N W : ℝ} {r j : ℕ} (hn : 0<n) (hN : 0<N) (hW : 0<W) (hr : 0<r)
    (big : 2^r*(4*(r+1:ℕ)*W*N) ≤ n^(r+j)) :
    ∃ s : ℕ, 0<s ∧
      (4*(r+1:ℕ)*W)*(N*(s:ℝ)^r/n^(r+j)) ≤ 1 ∧
      1 ≤ (4*(r+1:ℕ)*W)*2^r*(N*(s:ℝ)^r/n^(r+j)) := by
  let C : ℝ := 4*(r+1:ℕ)*W
  let Z := n^(r+j)/(C*N)
  let X := Z^((r:ℝ)⁻¹)
  have hC : 0<C := by dsimp [C]; positivity
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hX : 0<X := by dsimp [X]; positivity
  have hx : X^r=Z := rpow_inv_natCast_pow hZ.le hr.ne'
  have hb : (2:ℝ)^r ≤ Z := (le_div_iff₀ (mul_pos hC hN)).mpr big
  have h2 : 2 ≤ X := (pow_le_pow_iff_left₀ (by norm_num) hX.le hr.ne').mp (hx ▸ hb)
  let s := ⌊X⌋₊
  have hs : (s:ℝ) ≤ X := Nat.floor_le hX.le
  have h2s : X ≤ 2*(s:ℝ) := by have := Nat.lt_floor_add_one X; dsimp [s]; linarith
  have hs' : 0 < s := by exact Nat.lt_of_lt_of_le (by decide : 0<2) (Nat.le_floor h2)
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ (s:ℝ)) hs r
  have hl := pow_le_pow_left₀ hX.le h2s r
  rw [hx] at hu hl
  rw [mul_pow] at hl
  have hnP : 0<n^(r+j) := pow_pos hn _
  have hu' := (le_div_iff₀ (mul_pos hC hN)).mp hu
  have hl' := (div_le_iff₀ (mul_pos hC hN)).mp hl
  refine ⟨s,hs',?_,?_⟩
  · change C*(N*(s:ℝ)^r/n^(r+j)) ≤ 1
    rw [mul_div_assoc',div_le_iff₀ hnP,one_mul]
    linarith only [show C*(N*(s:ℝ)^r)=(s:ℝ)^r*(C*N) by ring,hu']
  · change 1 ≤ C*2^r*(N*(s:ℝ)^r/n^(r+j))
    rw [mul_div_assoc',le_div_iff₀ hnP,one_mul]
    linarith only [show C*2^r*(N*(s:ℝ)^r)=2^r*(s:ℝ)^r*(C*N) by ring,hl']

lemma stride_short {n N W T : ℝ} {s r j : ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W)
    (hT : 0 < T) (hTn : T^r ≤ n) (hr : 0 < r) (hj : j ≤ 2)
    (hN : n^3 ≤ N) (upper : (4*(r+1:ℕ)*W)*(N*(s:ℝ)^r/n^(r+j)) ≤ 1) :
    (s:ℝ)*T ≤ n := by
  have hn' : 0<n := by linarith
  have hN' : 0<N := (pow_pos hn' 3).trans_le hN
  have hC : (1:ℝ) ≤ 4*(r+1:ℕ)*W := by
    have ha : (1:ℝ) ≤ (r+1:ℕ) := by exact_mod_cast (show 1 ≤ r+1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : 0≤W)]
  have hy : N*(s:ℝ)^r/n^(r+j) ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) hC).trans upper
  have hy' := (div_le_one (pow_pos hn' _)).mp hy
  have hctrl : n^3*((s:ℝ)*T)^r ≤ n^3*n^r := calc
    _ = (n^3*(s:ℝ)^r)*T^r := by rw [mul_pow]; ring
    _ ≤ (N*(s:ℝ)^r)*n := mul_le_mul (mul_le_mul_of_nonneg_right hN (by positivity)) hTn (by positivity) (by positivity)
    _ ≤ n^(r+j)*n := mul_le_mul_of_nonneg_right hy' hn'.le
    _ ≤ n^(r+2)*n := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega)) hn'.le
    _ = n^3*n^r := by rw [pow_add]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) hn'.le hr.ne').mp (le_of_mul_le_mul_left hctrl (pow_pos hn' 3))

def K (r : ℕ) := (r*(r+1)/2)*r
def B (r : ℕ) := 3*K r+1

theorem bad_small (D : ℕ) :
    let r := max D 1
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n^3 ≤ N → N ≤ n^D → ∀ j : ℕ, (j=1 ∨ j=2) →
      ((H1Count.bad N n ⌊H1ShortPrimes.width (B r) n⌋₊ j ((log (n:ℝ))^(B r))⁻¹).card:ℝ)*
        (100*log n) ≤ 2*H1ShortPrimes.width (B r) n := by
  let r := max D 1
  let k := K r
  let b := B r
  let C : ℝ := 4*(r+1:ℕ)
  let A : ℝ := 2^r*C*2^k
  let E : ℝ := C*2^r*2^(r+2)*2^r*2^k
  have hr : 0<r := by dsimp [r]; omega
  have hC : 0<C := by dsimp [C]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  have hE : 0<E := by dsimp [E]; positivity
  have hnr : 0 < (r:ℝ) := by exact_mod_cast hr
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logs := tendsto_log_atTop.comp cast
  filter_upwards [logs.eventually_ge_atTop (100*(r:ℝ)+1),eventually_ge_atTop 2,
    log_power_small (2*k) A hA, log_power_small ((b+1)*r) ((100*(r:ℝ))^r) (by positivity),
    ((tendsto_pow_atTop (show k+1 ≠ 0 by omega)).comp logs).eventually_gt_atTop E]
    with n hlog hn2 hbig hshort hEpow
  intro N hlo hhi j hj
  let L := log (n:ℝ)
  change 100*(r:ℝ)+1 ≤ L at hlog
  have hL1 : 1 ≤ L := by linarith
  have hL : 0<L := by linarith
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hn' : (0:ℝ)<n := by linarith
  have hN : (n:ℝ)^3 ≤ (N:ℝ) := by exact_mod_cast hlo
  have hN' : (0:ℝ)<N := (pow_pos hn' 3).trans_le hN
  let M := ⌈L^2⌉₊
  let W := (M:ℝ)^k
  have hMlo : L^2 ≤ (M:ℝ) := Nat.le_ceil _
  have hM1 : (1:ℝ) ≤ M := (one_le_pow₀ hL1).trans hMlo
  have hM : 0<M := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hM1)
  have hMhi : (M:ℝ) ≤ 2*L^2 := by
    have hm := Nat.ceil_lt_add_one (by positivity : 0 ≤ L^2)
    dsimp [M]; linarith [one_le_pow₀ (n:=2) hL1]
  have hW : 1 ≤ W := one_le_pow₀ hM1
  have hW' : 0 < W := by linarith
  have hWb : W ≤ 2^k * L^(2*k) := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤M) hMhi k
    simpa only [mul_pow,←pow_mul] using hh
  have hj2 : j≤2 := by omega
  have hsz : 2^r*(C*W*(N:ℝ)) ≤ (n:ℝ)^(r+j) := calc
    _ = (2^r*C*W)*N := by ring
    _ ≤ (A*L^(2*k))*N := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_left hWb (show 0 ≤ 2^r*C by positivity)]
    _ ≤ (n:ℝ)*(n:ℝ)^D := mul_le_mul hbig (by exact_mod_cast hhi) (by positivity) hn'.le
    _ = (n:ℝ)^(D+1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ hn (by dsimp [r]; omega)
  obtain ⟨s,hs,hu,hl⟩ := stride hn' hN' hW' hr hsz
  let y := (N:ℝ)*(s:ℝ)^r/(n:ℝ)^(r+j)
  change C*W*y ≤ 1 at hu
  change 1 ≤ C*W*2^r*y at hl
  let δ := (L^b)⁻¹
  have hd : 0<δ := by dsimp [δ]; positivity
  have herr : C*W*2^r*2^(r+j)*(2^r*δ) < 1 := by
    dsimp [δ]
    rw [←mul_assoc,←div_eq_mul_inv,div_lt_one (pow_pos hL _)]
    have hp : (2:ℝ)^(r+j) ≤ 2^(r+2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hh : C*W*2^r*2^(r+j)*2^r ≤ E*L^(2*k) := calc
      _ ≤ C*(2^k*L^(2*k))*2^r*2^(r+2)*2^r := by gcongr
      _ = _ := by dsimp [E]; ring
    have hEb : E<L^(k+1) := hEpow
    change _ < L^(3*k+1)
    calc _ ≤ E*L^(2*k) := hh
      _ < L^(k+1)*L^(2*k) := mul_lt_mul_of_pos_right hEb (pow_pos hL (2*k))
      _ = L^(3*k+1) := by rw [← pow_add]; congr 1; ring
  have hfactor : 0 < C*W*2^r := by positivity
  have hlow : 2^r*δ < (N:ℝ)*(s:ℝ)^r/(2*n)^(r+j) := by
    have hy : 2^(r+j)*(2^r*δ)<y := by
      apply lt_of_mul_lt_mul_left (a := C*W*2^r)
      · calc
          _ = C*W*2^r*2^(r+j)*(2^r*δ) := by ring
          _ < _ := herr.trans_le hl
      · positivity
    rw [mul_pow]
    change _ < _ / (2^(r+j)*(n:ℝ)^(r+j))
    rw [lt_div_iff₀ (by positivity)]
    have hz := (lt_div_iff₀ (pow_pos hn' (r+j))).mp hy
    linarith only [hz,show 2^r*δ*(2^(r+j)*(n:ℝ)^(r+j)) = (2^(r+j)*(2^r*δ))*(n:ℝ)^(r+j) by ring]
  have hsmallW : W*(2^r*δ) < 1/2 := by
    have hC4 : 4 ≤ C := by dsimp [C]; push_cast; linarith
    have hbase : 2 ≤ C*2^r*(2:ℝ)^(r+j) :=
      (show (2:ℝ)≤C by linarith).trans ((le_mul_of_one_le_right hC.le (one_le_pow₀ (by norm_num))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
    have haux := mul_le_mul_of_nonneg_right hbase (show 0 ≤ W*(2^r*δ) by positivity)
    nlinarith only [haux,herr]
  have hupper : W*((r+1:ℕ)*((N:ℝ)*(s:ℝ)^r)/(n:ℝ)^(r+j)+2^r*δ)<1 := by
    have hz : W*((r+1:ℕ)*((N:ℝ)*(s:ℝ)^r)/(n:ℝ)^(r+j)) = C*W*y/4 := by dsimp [C,y]; ring
    rw [mul_add,hz]; linarith
  have hupper_cf : (classFactor r)^r*W*((r+1:ℕ)*((N:ℝ)*(s:ℝ)^r)/(n:ℝ)^(r+j)+2^r*δ)<1 := by
    have hF1 : (classFactor r)^r ≤ 1 :=
      pow_le_one₀ (classFactor_nonneg r) (classFactor_le_one r)
    calc (classFactor r)^r*W*((r+1:ℕ)*((N:ℝ)*(s:ℝ)^r)/(n:ℝ)^(r+j)+2^r*δ)
        = (classFactor r)^r*(W*((r+1:ℕ)*((N:ℝ)*(s:ℝ)^r)/(n:ℝ)^(r+j)+2^r*δ)) := by ring
      _ ≤ 1*(W*((r+1:ℕ)*((N:ℝ)*(s:ℝ)^r)/(n:ℝ)^(r+j)+2^r*δ)) :=
          mul_le_mul_of_nonneg_right hF1 (by positivity)
      _ < 1 := by simpa using hupper
  let w := H1ShortPrimes.width b n
  have hwidth : w ≤ n := div_le_self hn'.le (one_le_pow₀ hL1)
  have hH : ⌊w⌋₊ ≤ n := Nat.floor_le_of_le hwidth
  have count := H1Count.bad_card (N:=N) (H:=⌊w⌋₊) (n:=n) (s:=s) (M:=M) (r:=r) (j:=j) (δ:=δ)
    (by exact_mod_cast hN') (by omega) hH hs hM hj hlow hupper_cf
  let T := 100*(r:ℝ)*L^(b+1)
  have hT : 0<T := by dsimp [T]; positivity
  have hTn : T^r ≤ n := by simpa only [T,mul_pow,←pow_mul] using hshort
  have hsT := stride_short hn hW hT hTn hr hj2 hN hu
  have hsTerm : (s:ℝ)*(100*r*L) ≤ w := by
    change _ ≤ (n:ℝ)/L^b
    rw [le_div_iff₀ (pow_pos hL _)]
    calc
      _ = (s:ℝ)*T := by dsimp [T]; rw [pow_succ]; ring
      _ ≤ _ := hsT
  have hcoef : 100*(r:ℝ)*L ≤ M := by
    have hh := hlog
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 100*(r:ℝ)≤L) hL.le]
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have hw : 0<w := by change 0<(n:ℝ)/L^b; positivity
  have hterm : ((⌊w⌋₊:ℕ):ℝ)/M*(100*r*L) ≤ w := calc
    _ ≤ (w/M)*(M:ℝ) := mul_le_mul (div_le_div_of_nonneg_right (Nat.floor_le hw.le) hMr.le)
      hcoef (by positivity) (by positivity)
    _ = w := div_mul_cancel₀ _ hMr.ne'
  change _ * (100*L) ≤ 2*w
  calc
    _ ≤ ((r:ℝ)*(((⌊w⌋₊:ℕ):ℝ)/M+s))*(100*L) := mul_le_mul_of_nonneg_right count (by positivity)
    _ ≤ _ := by linarith only [show ((r:ℝ)*(((⌊w⌋₊:ℕ):ℝ)/M+s))*(100*L) =
                    ((⌊w⌋₊:ℕ):ℝ)/M*(100*r*L)+(s:ℝ)*(100*r*L) by ring, hterm,hsTerm]

end H1Scale

namespace H1Finish
open H1Count H1Scale H1ShortPrimes Filter Real
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

lemma good_prime {n m p : ℕ} {δ : ℝ} (hn : 0<n) (hp : p.Prime) (hnp : n<p)
    (hpw : (p:ℝ) ≤ n+(n:ℝ)*δ) (hδ : 0 ≤ δ) (hδn : 1 ≤ (n:ℝ)*δ)
    (h1 : ¬ Near (m+n) p 1 δ) (h2 : ¬ Near (m+n) p 2 δ) :
    p ∣ (∏ y ∈ Finset.Ioc m (m+n), y) ∧ ¬p^2 ∣ (∏ y ∈ Finset.Ioc m (m+n), y) := by
  let N := m+n
  let i := N%p
  let q := N/p
  let x := p*q
  have hei : i+p*q=N := Nat.mod_add_div N p
  have hi := Nat.mod_lt N hp.pos
  have hpr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnp' : (n:ℝ)≤p := by exact_mod_cast hnp.le
  have hxr : (i:ℝ)+(p:ℝ)*(q:ℝ)=(N:ℝ) := by exact_mod_cast hei
  have hit : i<n := by
    by_contra! hmiss
    apply h1
    refine ⟨(q:ℤ)+1,?_⟩
    change |(N:ℝ)/(p:ℝ)^1-((q:ℤ)+1:ℤ)| ≤ δ
    push_cast
    rw [pow_one,abs_le]
    have hi' : (i:ℝ)<p := by exact_mod_cast hi
    have hmiss' : (n:ℝ) ≤ i := by exact_mod_cast hmiss
    have hpδ := mul_le_mul_of_nonneg_right hnp' hδ
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hpr]
      nlinarith only [hxr,hmiss',hpw,hpδ]
    · rw [sub_le_iff_le_add,div_le_iff₀ hpr]
      nlinarith only [hxr,hi',mul_nonneg hpr.le hδ]
  have hx : x ∈ Finset.Ioc m (m+n) := by
    apply Finset.mem_Ioc.mpr
    change m < p*q ∧ p*q ≤ m+n
    change i+p*q=m+n at hei
    omega
  apply transfer_factor (Or.inl hnp.le) hx hp (dvd_mul_right p q)
  rintro ⟨d,hd⟩
  apply h2
  refine ⟨(d:ℤ),?_⟩
  have he : i+p^2*d=N := by change x=p^2*d at hd; simpa only [←hd] using hei
  have he' : (i:ℝ)+(p:ℝ)^2*(d:ℝ)=(N:ℝ) := by exact_mod_cast he
  have hp2 := pow_pos hpr 2
  have hev : (N:ℝ)/(p:ℝ)^2-d=(i:ℝ)/(p:ℝ)^2 := by field_simp; linarith only [he']
  change |(N:ℝ)/(p:ℝ)^2-((d:ℤ):ℝ)|≤δ
  rw [Int.cast_natCast,hev,abs_of_nonneg (by positivity),div_le_iff₀ hp2]
  have hn2 : (n:ℝ)^2 ≤ (p:ℝ)^2 := pow_le_pow_left₀ hnr.le hnp' 2
  have hi' : (i:ℝ)≤n := by exact_mod_cast hit.le
  nlinarith only [hi',mul_le_mul_of_nonneg_left hδn hnr.le,mul_le_mul_of_nonneg_right hn2 hδ]

theorem high (D k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n^3 ≤ m+n → m+n ≤ n^D →
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ (∏ y ∈ Finset.Ioc m (m+n), y) ∧ ¬p^2 ∣ (∏ y ∈ Finset.Ioc m (m+n), y) := by
  classical
  let b := B (max D 1)
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [H1PrimeSupply.supply b,bad_small D,
    log_power_small (b+1) (100*(k+1:ℕ)) (by positivity),log_power_small b 1 (by norm_num),
    (tendsto_log_atTop.comp cast).eventually_ge_atTop 1,eventually_ge_atTop 2] with n supply ctrl hk hdelta hL hn
  intro m hlo hhi
  let N := m+n
  let L := log (n:ℝ)
  let w := width b n
  let δ := (L^b)⁻¹
  let H := ⌊w⌋₊
  let A := shortBand n b
  let F := bad N n H 1 δ
  let G := bad N n H 2 δ
  let good := A \ (F ∪ G)
  change 1 ≤ L at hL
  have hL' : 0<L := by linarith
  have hw : 0<w := by dsimp [w,width]; change 0 < (n:ℝ)/L^b; positivity
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδn : 1 ≤ (n:ℝ)*δ := by
    change 1 ≤ (n:ℝ)*(L^b)⁻¹
    rw [←div_eq_mul_inv,one_le_div (pow_pos hL' _)]
    simpa only [one_mul] using hdelta
  have hbound : (k:ℝ)*(100*L) ≤ w := by
    change _ ≤ (n:ℝ)/L^b
    rw [le_div_iff₀ (pow_pos hL' _)]
    have hh : (k:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast (Nat.le_succ k)
    calc
      _ = 100*(k:ℝ)*L^(b+1) := by rw [pow_succ]; ring
      _ ≤ 100*(k+1:ℕ)*L^(b+1) := by gcongr
      _ ≤ _ := hk
  have hf : (F.card:ℝ)*(100*L)≤2*w := ctrl N hlo hhi 1 (Or.inl rfl)
  have hg : (G.card:ℝ)*(100*L)≤2*w := ctrl N hlo hhi 2 (Or.inr rfl)
  have hdis : A.card ≤ good.card+(F.card+G.card) := by
    have hpart := Finset.card_sdiff_add_card_inter A (F ∪ G)
    have hs := (Finset.card_le_card (Finset.inter_subset_right (s₁:=A) (s₂:=F ∪ G))).trans (Finset.card_union_le F G)
    dsimp [good]; omega
  have hsize : k ≤ good.card := by
    change w ≤ 4*(A.card:ℝ)*L at supply
    have hpart : (A.card:ℝ)≤good.card+(F.card+G.card:ℕ) := by exact_mod_cast hdis
    push_cast at hpart
    by_contra! ht
    have hlt : (good.card:ℝ)<k := by exact_mod_cast ht
    have hpos : 0<100*L := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hpart hpos.le,mul_lt_mul_of_pos_right hlt hpos,
      hbound,hf,hg,supply,hw]
  obtain ⟨P,hP,hcard⟩ := Finset.exists_subset_card_eq hsize
  refine ⟨P,hcard,?_⟩
  intro p hp
  obtain ⟨hA,hbad⟩ := Finset.mem_sdiff.mp (hP hp)
  obtain ⟨hy,hn'⟩ := Finset.mem_sdiff.mp hA
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hy
  have hnp : n<p := by by_contra! h; exact hn' (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
  have htop : ⌊(n:ℝ)+w⌋₊=n+H := by rw [add_comm,Nat.floor_add_natCast hw.le,add_comm]
  have hpio : p ∈ Finset.Ioc n (n+H) := Finset.mem_Ioc.mpr ⟨hnp,htop ▸ hle⟩
  have hpw : (p:ℝ) ≤ n+(n:ℝ)*δ := by
    have hh := (Nat.cast_le.mpr hle : (p:ℝ) ≤ ⌊(n:ℝ)+w⌋₊)
    exact hh.trans (by simpa only [w,width,δ,L,div_eq_mul_inv] using Nat.floor_le (by positivity : 0 ≤ (n:ℝ)+w))
  refine ⟨hpr,good_prime (by omega) hpr hnp hpw hδ.le hδn ?_ ?_⟩
  · intro hh
    exact hbad (Finset.mem_union_left G (Finset.mem_filter.mpr ⟨hpio,hh⟩))
  · intro hh
    exact hbad (Finset.mem_union_right F (Finset.mem_filter.mpr ⟨hpio,hh⟩))

theorem polynomial : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H1 := by
  intro D k
  let E := max D 1+1
  filter_upwards [Erdos137Cubic.cubic_height 1 k, high E k,eventually_ge_atTop 2] with n low large hn
  intro m hm hD
  by_cases h : m+n ≤ n^3
  · exact low m hm (by simpa using h)
  · apply large m (by omega)
    have hn1 : 1 ≤ n := by omega
    have hn' : n ≤ n^(max D 1) := by simpa only [pow_one] using Nat.pow_le_pow_right hn1 (le_max_right D 1)
    have hm' := hD.trans (Nat.pow_le_pow_right hn1 (le_max_left D 1))
    dsimp [E]; rw [pow_succ]
    nlinarith only [hm',hn',Nat.mul_le_mul_left (n^(max D 1)) hn]

end H1Finish

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H1 :=
  H1Finish.polynomial
