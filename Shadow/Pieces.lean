module

public import Shadow.Growth

@[expose] public section

namespace Shade
open Finset

/-- Each new set in a growing family contributes at most one new point. -/
theorem Grow.union_bound {k : ℕ} {A : Family} (g : Grow A) (hu : Uniform k A) :
    A.Nonempty ∧ (A.biUnion id).card + 1 ≤ k + A.card := by
  induction g with
  | start x =>
    refine ⟨singleton_nonempty _, ?_⟩
    rw [singleton_biUnion, id_eq, hu x (mem_singleton_self x), card_singleton]
  | @step A x _ fresh touch ih =>
    have hsize := (ih (fun y hy => hu y (mem_insert_of_mem hy))).2
    obtain ⟨z, hz⟩ := touch
    obtain ⟨hleft, hright⟩ := mem_inter.mp hz
    obtain ⟨y, hy, hzy⟩ := exists_subset_of_mem_shadow hleft
    obtain ⟨x', hx', v, hv, he⟩ := mem_shadow_iff.mp hright
    rw [mem_singleton.mp hx'] at hv he
    have hzA : z ⊆ A.biUnion id := Subset.trans hzy (subset_biUnion_of_mem id hy)
    have hx : x ⊆ insert v (A.biUnion id) := by
      conv_lhs => rw [← insert_erase hv, he]
      exact insert_subset_insert v hzA
    have hcard := (card_le_card (union_subset hx (subset_insert v (A.biUnion id)))).trans
      (card_insert_le _ _)
    refine ⟨insert_nonempty _ _, ?_⟩
    rw [biUnion_insert, id_eq, card_insert_of_notMem fresh]
    omega

/-- A largest growing subfamily cannot share a face with any set left outside it. -/
theorem extract_piece {k : ℕ} {F : Family} (hf : Uniform k F) (hne : F.Nonempty) :
    ∃ A ⊆ F, Grow A ∧ A.Nonempty ∧ (A.biUnion id).card ≤ k+A.card-1 ∧
      Disjoint (shadow A) (shadow (F \ A)) := by
  classical
  let pieces := F.powerset.filter Grow
  have hp : pieces.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), Grow.start x⟩⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image pieces Finset.card hp
  obtain ⟨hpA, g⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp hpA
  obtain ⟨ha, hsize⟩ := g.union_bound (k := k) (fun x hx => hf x (hsub hx))
  refine ⟨A, hsub, g, ha, by omega, disjoint_left.mpr ?_⟩
  intro z hz hz'
  obtain ⟨x, hx, v, hv, he⟩ := mem_shadow_iff.mp hz'
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hx
  have ht : (shadow A ∩ shadow {x}).Nonempty :=
    ⟨z, mem_inter.mpr ⟨hz, mem_shadow_iff.mpr ⟨x, mem_singleton_self _, v, hv, he⟩⟩⟩
  have hnew : insert x A ∈ pieces :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hin hsub), g.step hout ht⟩
  have h := hmax _ hnew
  rw [card_insert_of_notMem hout] at h
  omega

end Shade
