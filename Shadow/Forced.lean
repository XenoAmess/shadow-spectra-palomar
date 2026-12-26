module

public import Shadow.Cross
public import Shadow.Blocks

@[expose] public section

namespace Shade
open Finset

private theorem coface_ext {k : ℕ} {X U : Finset ℕ} (hx : X.card = k)
    (hu : U.card = k+1) (hs : X ⊆ U) :
    ∃ p, p ∉ X ∧ U = insert p X := by
  obtain ⟨p, he⟩ := card_eq_one.mp
    (show (U \ X).card = 1 by rw [card_sdiff_of_subset hs, hu, hx, Nat.add_sub_cancel_left])
  have hp := mem_sdiff.mp (show p ∈ U \ X from he.symm ▸ mem_singleton_self p)
  exact ⟨p, hp.2, ((union_sdiff_of_subset hs).symm.trans
    ((congrArg (X ∪ ·) he).trans (union_singleton p X)))⟩

private theorem cross_card {X A : Finset ℕ} (ha : A ⊆ X) :
    (block X A).card = A.card :=
  card_image_iff.mpr fun _ h _ _ he => (erase_inj X (ha h)).mp he

theorem forced {k : ℕ} {F : Family} {U V : Finset ℕ} (_hk : 2 ≤ k) (hf : Uniform k F)
    (hu : U.card = k+1) (hv : V.card = k+1) (hne : U ≠ V) :
    let A := part F U
    let B := part (F \ A) V
    let c := (shadow A ∩ shadow B).card
    c ≤ 1 ∨ B.card ≤ c ∨ A.card + B.card ≤ k+c := by
  let X := U ∩ V
  have hxu : X ⊆ U := inter_subset_left
  have hxv : X ⊆ V := inter_subset_right
  have hx : X.card ≤ k := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le hxu (by omega)).symm.trans
      (eq_of_subset_of_card_le hxv (by omega)))
  by_cases hsmall : X.card < k
  · left
    have uniq : ∀ Z ∈ shadow (part F U) ∩ shadow (part (F \ part F U) V), Z = X := by
      intro Z h
      obtain ⟨y, hy, hzy, hyz⟩ := mem_shadow_iff_exists_mem_card_add_one.mp (mem_inter.mp h).1
      obtain ⟨w, hw, hzw, _⟩ := mem_shadow_iff_exists_mem_card_add_one.mp (mem_inter.mp h).2
      have hzy' := Subset.trans hzy (mem_filter.mp hy).2
      have hzw' := Subset.trans hzw (mem_filter.mp hw).2
      have hky := hf _ (mem_filter.mp hy).1
      exact eq_of_subset_of_card_le (subset_inter hzy' hzw') (by omega)
    exact card_le_one.mpr fun _ h _ h' => (uniq _ h).trans (uniq _ h').symm
  have hxe : X.card = k := by omega
  obtain ⟨p, hp, hU⟩ := coface_ext hxe hu hxu
  obtain ⟨q, hq, hV⟩ := coface_ext hxe hv hxv
  have hpq : p ≠ q := fun e => hne (hU.trans ((congrArg (fun z => insert z X) e).trans hV.symm))
  obtain ⟨A, ha, hA⟩ := part_block hf hu
  have hd : Uniform k (F \ part F U) := fun _ h => hf _ (mem_sdiff.mp h).1
  obtain ⟨B, hb, hB⟩ := part_block hd hv
  have hnq : q ∉ B := by
    intro h
    have hxB : X ∈ part (F \ part F U) V := by
      rw [hB, hV]
      exact mem_image.mpr ⟨q, h, erase_insert hq⟩
    have hm := mem_sdiff.mp (mem_filter.mp hxB).1
    exact hm.2 (mem_filter.mpr ⟨hm.1, hxu⟩)
  rw [hV] at hb
  rw [hU] at ha
  have hb' : B ⊆ X := fun _ h => (mem_insert.mp (hb h)).resolve_left fun e => hnq (e ▸ h)
  dsimp only
  rw [hB, hA, hU, hV, (cross_eq hp hq hpq ha hb').2, cross_card ha, cross_card hb]
  right
  split
  · left
    exact le_of_eq (cross_card hb').symm
  · rename_i h
    right
    have ha' : A ⊆ X := fun _ h' => (mem_insert.mp (ha h')).resolve_left fun e => h (e ▸ h')
    rw [cross_card (Subset.trans inter_subset_right hb'), ← card_union_add_card_inter]
    exact Nat.add_le_add_right (hxe ▸ card_le_card (union_subset ha' hb')) _

end Shade
