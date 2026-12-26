module

public import Shadow.Relabel
public import Shadow.Blocks

@[expose] public section

namespace Shade
open Finset

/-- Two families can be realized on disjoint ground sets. For k ≥ 2 even
their shadows are then disjoint, so the two deficits add. -/
theorem add_realized {k r s d e : ℕ} (hk : 2 ≤ k) (hd : Realized k r d) (he : Realized k s e) :
    Realized k (r+s) (d+e) := by
  obtain ⟨F, hf, hr, hfd⟩ := hd
  obtain ⟨G, hg, hs, hge⟩ := he
  let U := F.biUnion id
  let T := range ((G.biUnion id).card + U.card) \ U
  have hroom : (G.biUnion id).card ≤ T.card := by
    have H := card_le_card_sdiff_add_card (s := range ((G.biUnion id).card + U.card)) (t := U)
    rw [card_range] at H
    unfold T
    omega
  obtain ⟨B, hb, hbt, hsize, hdef, _⟩ := relabel hg hroom
  have hsep : ∀ x ∈ F, ∀ y ∈ B, Disjoint x y := by
    intro x hx y hy
    exact disjoint_left.mpr fun _ hu hv =>
      (mem_sdiff.mp (hbt y hy hv)).2 (mem_biUnion.mpr ⟨x, hx, hu⟩)
  have hdis : Disjoint F B := by
    refine disjoint_left.mpr ?_
    intro x hx hxb
    have hc := hf x hx
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < x.card by omega)
    exact disjoint_left.mp (hsep x hx x hxb) hu hu
  have hfaces : Disjoint (shadow F) (shadow B) := by
    refine disjoint_left.mpr ?_
    intro Y hyf hyb
    obtain ⟨x, hx, hyx, hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hyf
    obtain ⟨z, hz, hyz, _⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hyb
    have hcard := hf x hx
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < Y.card by omega)
    exact disjoint_left.mp (hsep x hx z hz) (hyx hu) (hyz hu)
  refine ⟨F ∪ B, ?_, ?_, ?_⟩
  · intro x hx
    exact (mem_union.mp hx).elim (hf x) (hb x)
  · rw [card_union_of_disjoint hdis, hr, hsize, hs]
  · rw [deficit_union hf hb hdis, hfd, hdef, hge, disjoint_iff_inter_eq_empty.mp hfaces,
      card_empty, add_zero]

end Shade
