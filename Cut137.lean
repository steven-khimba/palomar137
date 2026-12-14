module

public import OAI.NumberTheory.ABC.FiniteObstruction
public import OAI.NumberTheory.ABC.Rational.Reduction
public import OAI.NumberTheory.ABC.Rational.Deduction
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Window137


@[expose] public section

/-! Specialise the OpenAI finite obstruction to defect 1/8.
The exceptional height argument adapts OAI.NumberTheory.ABC.Rational.Deduction. -/
namespace Cut137
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
private theorem exceptional_bound (hf : Forbidden) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1 - η) * t.H → t.H ≤ B := by
  obtain ⟨P, hP, rfl, _⟩ := Param.choose hη hη'
  by_contra! hu
  have h : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B, hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y, hyR, hyH⟩ := hu (max ((P.k : ℝ) ^ 3) B)
    exact ⟨y, ⟨le_trans (le_max_left ..) hyH.le, hyR⟩, fun t ht =>
      le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hyH.le)⟩
  obtain ⟨t, hbad, hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) h
  exact hf P hP (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

private theorem cutoff (hf : Forbidden) :
    ∀ᶠ c : ℕ in atTop, ∀ b : ℕ, 0 < b → 1 + b = c →
      c ^ 7 < radical (b * c) ^ 8 := by
  obtain ⟨B,hB⟩ := exceptional_bound hf (η := 1/8) (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp B)
  filter_upwards [eventually_ge_atTop N] with c hc
  intro b hb he
  by_contra! h
  let t : Triple := ⟨1,b,c,one_pos,hb,he,Nat.coprime_one_left _⟩
  have hr : 0 < radical (b*c) := Finset.prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hl := Real.log_le_log (by exact_mod_cast (pow_pos hr 8) :
      (0 : ℝ) < (radical (b*c) : ℝ)^8)
      (by exact_mod_cast h : (radical (b*c) : ℝ)^8 ≤ (c : ℝ)^7)
  rw [Real.log_pow, Real.log_pow] at hl
  have ht : t.R ≤ (1 - 1 / 8) * t.H := by
    change Real.log (radical (1*b*c)) ≤ (1 - 1 / 8) * Real.log c
    rw [one_mul]
    norm_num at hl
    linarith
  have hg : Real.exp B < (c : ℝ) := hN.trans_le (by exact_mod_cast hc)
  exact (not_lt_of_ge (hB t ht)) ((Real.lt_log_iff_exp_lt (by exact_mod_cast t.cpos)).mpr hg)


theorem consecutive : FixedDefect137.ConsecutiveCutoff := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cutoff (forbidden finite_obstruction))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with b hb hp
  rw [Nat.radical_eq_prod_primeFactors]
  exact hN (b+1) (by omega) b hp (Nat.add_comm 1 b)

theorem largeWindow : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H2 := FixedDefect137.window consecutive
#print axioms largeWindow
end Cut137
