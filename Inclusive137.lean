module

public import Block137

@[expose] public section

open Filter

/-! Erdős's inclusive interval m through m+n, including m = 1. -/
def Inclusive137 : Prop := ∀ k : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ, 0 < m →
  let N := ∏ x ∈ Finset.Icc m (m+n), x
  ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N

theorem inclusive_of_target (h : Target137) : Inclusive137 := by
  intro k
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h k)
  filter_upwards [eventually_ge_atTop B] with n hn
  intro m hm
  by_cases he : m = 1
  · subst m
    have eq : Finset.Icc 1 (1+n) = insert 1 (Finset.Ioc 1 (1+n)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    dsimp only
    rw [eq, Finset.prod_insert (by simp), one_mul]
    exact hB n hn 1 (by decide)
  · have eq : Finset.Icc m (m+n) = Finset.Ioc (m-1) (m-1+(n+1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    dsimp only
    rw [eq]
    exact hB (n+1) (by omega) (m-1) (by omega)
