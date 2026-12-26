module

public import Shadow.Cross
public import Shadow.Blocks

@[expose] public section

namespace Shade
open Finset

/-- Join three blocks in supports obtained by omitting respectively q, p, w
from the same set of k+2 points.  The third block has two independent
contributions to the crossing deficit. -/
theorem three_blocks_spec {k : ℕ} {X A B C : Finset ℕ} {p q w : ℕ}
    (hx : X.card = k) (hp : p ∉ X) (hq : q ∉ X) (hne : p ≠ q)
    (hw : w ∈ X) (ha : A ⊆ insert p X) (hpa : p ∈ A)
    (hb : B ⊆ X.erase w) (hc : C ⊆ X.erase w) :
    let F := block (insert p X) A ∪ block (insert q X) B ∪
      block (insert q (insert p (X.erase w))) C
    Uniform k F ∧ F.card = A.card + B.card + C.card ∧ deficit k F =
      (tri A.card + tri (B.card + 1) + tri C.card +
        (if w ∈ A then C.card else (A ∩ C).card) + (B ∩ C).card) := by
  have hwp : w ≠ p := by rintro rfl; exact hp hw
  have hwq : w ≠ q := by rintro rfl; exact hq hw
  have hbX := hb.trans (erase_subset w X)
  let Y := X.erase w
  have hpy : p ∉ Y := fun h => hp (mem_of_mem_erase h)
  have hqy : q ∉ Y := fun h => hq (mem_of_mem_erase h)
  have hwy : w ∉ Y := notMem_erase _ _
  have hy : Y.card + 1 = k := (card_erase_add_one hw).trans hx
  have huc : (insert p X).card = k+1 := by rw [card_insert_of_notMem hp, hx]
  have hvc : (insert q X).card = k+1 := by rw [card_insert_of_notMem hq, hx]
  have hwc : (insert q (insert p Y)).card = k+1 := by
    rw [card_insert_of_notMem (by simp [hne.symm, hqy]), card_insert_of_notMem hpy, hy]
  have hcp : C ⊆ insert p Y := hc.trans (subset_insert _ _)
  have hcq : C ⊆ insert q Y := hc.trans (subset_insert _ _)
  obtain ⟨ua, ca, da⟩ := block_spec huc ha
  obtain ⟨ub, cb, db⟩ := block_spec hvc (hbX.trans (subset_insert _ _))
  obtain ⟨uc, cc, dc⟩ := block_spec hwc (hcp.trans (subset_insert _ _))
  -- Each pair shares a k-set of support points. Express all three intersections
  -- by deleting points in these common k-sets.
  obtain ⟨dab, ab⟩ := cross_eq hp hq hne ha hbX
  rw [ite_eq_left hpa] at ab
  have hyw : insert w Y = X := insert_erase hw
  have hwu : insert w (insert p Y) = insert p X := by rw [insert_comm, hyw]
  have hwv : insert w (insert q Y) = insert q X := by rw [insert_comm, hyw]
  have hwa : A ⊆ insert w (insert p Y) := by rw [hwu]; exact ha
  have hwb : B ⊆ insert w (insert q Y) := by rw [hwv]; exact hbX.trans (subset_insert _ _)
  obtain ⟨dac, ac⟩ := cross_eq (by simp [hwp, hwy]) (by simp [hne.symm, hqy]) hwq hwa hcp
  obtain ⟨dbc, bc⟩ := cross_eq (by simp [hwq, hwy]) (by simp [hne, hpy]) hwp hwb hcq
  rw [hwu] at dac ac
  rw [hwv, insert_comm p q] at dbc bc
  rw [ite_eq_right (show w ∉ B from fun h => hwy (hb h))] at bc
  have hca : (if w ∈ A then C else A ∩ C) ⊆ Y := by
    split
    · exact hc
    · exact inter_subset_right.trans hc
  have hcb : B ∩ C ⊆ Y := inter_subset_right.trans hc
  -- Every face on the A-side contains p, and no face on the B-side does.
  have dis : Disjoint (block (insert p Y) (if w ∈ A then C else A ∩ C))
      (block (insert q Y) (B ∩ C)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hxc, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, he⟩ := mem_image.mp hz'
    have hpx : p ≠ x := by rintro rfl; exact hpy (hca hxc)
    have hmem : p ∈ (insert p Y : Finset ℕ).erase x :=
      mem_erase.mpr ⟨hpx, mem_insert_self _ _⟩
    rw [← he] at hmem
    exact hpy ((mem_insert.mp (mem_of_mem_erase hmem)).resolve_left hne)
  have bcard {Z D : Finset ℕ} (hd : D ⊆ Z) : (block Z D).card = D.card :=
    card_image_of_injOn (fun _ hx' _ _ he => (erase_inj Z (hd hx')).mp he)
  have uab : Uniform k (block (insert p X) A ∪ block (insert q X) B) := by
    intro z hz
    exact (mem_union.mp hz).elim (ua z) (ub z)
  have dabc := disjoint_union_left.mpr ⟨dac, dbc⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact (mem_union.mp hz).elim (uab z) (uc z)
  · rw [card_union_of_disjoint dabc, card_union_of_disjoint dab, ca, cb, cc]
  · rw [deficit_union uab uc dabc, deficit_union ua ub dab, da, db, dc, ab, shadow_union,
      union_inter_distrib_right, ac, bc, card_union_of_disjoint dis, bcard hbX,
      bcard (hca.trans (subset_insert p Y)), bcard (hcb.trans (subset_insert q Y)),
      tri_step]
    split <;> omega

theorem three_blocks {k : ℕ} {X A B C : Finset ℕ} {p q w : ℕ}
    (hx : X.card = k) (hp : p ∉ X) (hq : q ∉ X) (hne : p ≠ q)
    (hw : w ∈ X) (ha : A ⊆ insert p X) (hpa : p ∈ A)
    (hb : B ⊆ X.erase w) (hc : C ⊆ X.erase w) :
    Realized k (A.card + B.card + C.card)
      (tri A.card + tri (B.card + 1) + tri C.card +
        (if w ∈ A then C.card else (A ∩ C).card) + (B ∩ C).card) := by
  exact ⟨_,three_blocks_spec hx hp hq hne hw ha hpa hb hc⟩

end Shade
