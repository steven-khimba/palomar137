module

public import Cut137
public import Inclusive137
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.Interval.Finset.Nat


@[expose] public section

/-! A consequence for the original question. Both length and starting offset
are bounded. No explicit numerical bound or exhaustion is claimed. -/
open Filter
def Nat.Full (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Nat.Powerful : ℕ → Prop := (2).Full

namespace Blocks137
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1

theorem finite_of_inclusive (hi : Inclusive137) :
    {z : ℕ × ℕ | 3 ≤ z.1 ∧ (∏ x ∈ Finset.Ioc z.2 (z.2+z.1), x).Powerful}.Finite := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hi 1)
  have tri := FixedDefect137.triple Cut137.consecutive
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (three (tri.mono fun _ h _ => h) (tri.mono fun _ h _ => h))
  let S := (Finset.Ioc 0 K).filter Nat.Prime
  let M := (∏ p ∈ S, p) ^ 8
  apply ((Set.finite_Iic K).prod (Set.finite_Iic (max T M))).subset
  rintro ⟨k,m⟩ ⟨hk,hp⟩
  change 3 ≤ k at hk
  let N := ∏ x ∈ Finset.Ioc m (m+k), x
  change N.Powerful at hp
  have hn : N ≠ 0 := (Finset.prod_pos fun i hi => lt_of_le_of_lt
    (Nat.zero_le m) (Finset.mem_Ioc.mp hi).1).ne'
  have impossible (p : ℕ) (pr : p.Prime) (hd : p ∣ N) (hs : ¬ p^2 ∣ N) : False :=
    hs (hp p (pr.mem_primeFactors hd hn))
  have hkK : k ≤ K := by
    by_contra! h
    have eq : Finset.Icc (m+1) (m+1+(k-1)) = Finset.Ioc m (m+k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    obtain ⟨P,hP,hp'⟩ := hK (k-1) (by omega) (m+1) (by omega)
    rw [eq] at hp'
    obtain ⟨p,hpP⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    obtain ⟨pr,hd,hs⟩ := hp' p hpP
    exact impossible p pr hd hs
  refine ⟨hkK, show m ≤ max T M from ?_⟩
  by_contra! hm
  obtain ⟨x,hx,hl⟩ := hT m (by omega)
  have hx' : x ∈ Finset.Ioc m (m+k) := by
    simp only [Finset.mem_Ioc] at hx ⊢
    omega
  have sub : x.primeFactors.filter (fun p => ¬ p^2 ∣ x) ⊆ S := by
    intro p h
    obtain ⟨hpf,hs⟩ := Finset.mem_filter.mp h
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hpf
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pr.pos, ?_⟩, pr⟩
    by_contra! hbig
    obtain ⟨hd',hs'⟩ := transfer_factor (Or.inl (by omega : k ≤ p)) hx' pr hd hs
    exact impossible p pr hd' hs'
  have hdiv := Finset.prod_dvd_prod_of_subset _ S (fun p : ℕ => p) sub
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p h => (Finset.mem_filter.mp h).2.pos
  have : m < M := hl.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd hpos hdiv) 8)
  omega
end Blocks137
