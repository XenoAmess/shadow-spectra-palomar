module

public import Shadow.PairPad
public import Shadow.Relabel
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Shade
open Finset

/-- For a ground set of size k+3, condition on a point of a complementary
triple. The remaining pairs form a matching. -/
theorem triple_bound_zero {k : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range (k+3)) (hd : deficit k F = 0) :
    3 * F.card ≤ (k+3) * ((k+2)/2) := by
  let U := range (k+3)
  let L (i : ℕ) := F.filter fun x => i ∉ x
  have degree : ∀ i ∈ U, (L i).card ≤ (k+2)/2 := by
    intro i hi
    have hsub : L i ⊆ F := filter_subset _ _
    have hL : Uniform k (L i) := fun x hx => hf x (hsub hx)
    have hrest : Uniform k (F \ L i) := fun x hx => hf x (mem_sdiff.mp hx).1
    have hd' := deficit_union hL hrest disjoint_sdiff
    rw [union_sdiff_of_subset hsub, hd] at hd'
    have hu : (L i).biUnion id ⊆ U.erase i := by
      refine biUnion_subset_iff_forall_subset.mpr ?_
      intro x hx p hp
      have hn : i ∉ x := (mem_filter.mp hx).2
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hp), hb x (hsub hx) hp⟩
    have hsz : ((L i).biUnion id).card ≤ (range (k+2)).card := by
      refine (card_le_card hu).trans ?_
      rw [card_erase_of_mem hi, show U.card = k+3 from card_range _, card_range]
      omega
    obtain ⟨G, hg, hbg, hc, he, _⟩ := relabel hL hsz
    have hmatch := pair_bound_zero hk hg hbg (by omega)
    omega
  have total : ∑ i ∈ U, (L i).card = 3 * F.card := by
    unfold L
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ F, 3 := by
        refine sum_congr rfl ?_
        intro x hx
        rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset (hb x hx),
          card_range, hf x hx]
        omega
      _ = _ := by simp [Nat.mul_comm]
  rw [← total]
  exact (sum_le_sum degree).trans (by simp [U])

end Shade
