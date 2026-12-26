module

public import Shadow.Blocks
public import Shadow.Cross

@[expose] public section

namespace Shade
open Finset

/-- Choose a subset with prescribed size and prescribed intersection with a given subset. -/
theorem pick_inter {P C : Finset ℕ} {a y : ℕ} (hc : C ⊆ P) (hy : y ≤ C.card)
    (hya : y ≤ a) (hylo : a + C.card ≤ P.card + y) :
    ∃ A ⊆ P, A.card = a ∧ (A ∩ C).card = y := by
  obtain ⟨D, hd, hdy⟩ := exists_subset_card_eq hy
  have hrest : a - y ≤ (P \ C).card := by
    rw [card_sdiff_of_subset hc]
    omega
  obtain ⟨E, he, hea⟩ := exists_subset_card_eq hrest
  have hce : Disjoint C E := disjoint_sdiff.mono_right he
  refine ⟨D ∪ E, union_subset (hd.trans hc) (he.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint (hce.mono_left hd), hdy, hea]
    omega
  · rw [inter_comm, inter_union_distrib_left, inter_eq_right.mpr hd,
      disjoint_iff_inter_eq_empty.mp hce, union_empty, hdy]

/-- For k ≥ 2, a fresh disjoint member has only private faces. -/
theorem padding {k n t d : ℕ} (hk : 2 ≤ k) (h : Realized k n d) (hnt : n ≤ t) :
    Realized k t d := by
  induction t, hnt using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨F, hf, hm, hd⟩ := ih
    let U := F.biUnion id
    have hmore : k ≤ (range (k + U.card) \ U).card := by
      have H := card_le_card_sdiff_add_card (s := range (k + U.card)) (t := U)
      rw [card_range] at H
      omega
    obtain ⟨S, hs, he⟩ := exists_subset_card_eq hmore
    have hsep : ∀ x ∈ F, Disjoint x S := by
      intro x hx
      exact disjoint_left.mpr (fun _ ha hb =>
        (mem_sdiff.mp (hs hb)).2 (mem_biUnion.mpr ⟨x, hx, ha⟩))
    have hdis : Disjoint F {S} := by
      refine disjoint_singleton_right.mpr fun hsf => ?_
      obtain ⟨u, hu⟩ := card_pos.mp (show 0 < S.card by omega)
      exact disjoint_left.mp (hsep S hsf) hu hu
    have hfaces : Disjoint (shadow F) (shadow {S}) := by
      refine disjoint_left.mpr ?_
      intro Y hY hY'
      obtain ⟨x, hx, hy, hxy⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hY
      obtain ⟨z, hz, hy', _⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hY'
      obtain rfl := mem_singleton.mp hz
      have hcard := hf x hx
      obtain ⟨u, hu⟩ := card_pos.mp (show 0 < Y.card by omega)
      exact disjoint_left.mp (hsep x hx) (hy hu) (hy' hu)
    have huni : Uniform k {S} := by
      intro x hx
      rwa [mem_singleton.mp hx]
    refine ⟨F ∪ {S}, ?_, ?_, ?_⟩
    · intro x hx
      exact (mem_union.mp hx).elim (hf x) (huni x)
    · rw [card_union_of_disjoint hdis, hm, card_singleton]
    · have hz : deficit k {S} = 0 := by
        unfold deficit
        rw [shadow_single_card, he, card_singleton, one_mul, Nat.sub_self]
      rw [deficit_union hf huni hdis, hd, hz, disjoint_iff_inter_eq_empty.mp hfaces,
        card_empty, add_zero, add_zero]

/-- An unpadded realization on at most k+2 points. The part avoiding the
last point contains a block large enough to bound the entire deficit. -/
def Seed (k t d : ℕ) : Prop :=
  ∃ F A : Family, Uniform k F ∧ (∀ x ∈ F, x ⊆ range (k+2)) ∧ F.card ≤ t ∧
    deficit k F = d ∧ A ⊆ F ∧ (∀ x ∈ A, k+1 ∉ x) ∧ d ≤ A.card^2

theorem Seed.realized {k t d : ℕ} (h : Seed k t d) (hk : 2 ≤ k) : Realized k t d := by
  obtain ⟨F,_,hu,_,ht,hd,_⟩ := h
  exact padding hk ⟨_,hu,rfl,hd⟩ ht

theorem seed_square {j a c : ℕ} (hj : j ≤ a) (hc : c ≤ j) :
    tri a + tri j + c ≤ a^2 := by
  have h : tri j ≤ tri a :=
    Nat.div_le_div_right (Nat.mul_le_mul hj (Nat.sub_le_sub_right hj 1))
  have id : 2*tri a + a = a^2 := by
    clear h hj
    induction a with
    | zero => rfl
    | succ a ih => rw [tri_step]; nlinarith
  omega

theorem in_block {x U A : Finset ℕ} (hx : x ∈ block U A) : x ⊆ U := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact erase_subset _ _

/-- Two supports differing in one point. The first deletion set may contain the extra
point, in which case every deletion on the other side supplies a common face. -/
theorem two_seed {k t a j c : ℕ} (_hk : 2 ≤ k) (hhi : t ≤ 2*k) (hj : 1 ≤ j)
    (hja : j ≤ a) (ha : a ≤ k+1) (ht : a+j ≤ t) (hc : c ≤ j)
    (h : c = j ∨ a+j ≤ k+c) : Seed k t (tri a + tri j + c) := by
  let X := range k
  have hx : X.card = k := card_range k
  have hp : k ∉ X := by simp [X]
  have hq : k+1 ∉ X := by simp [X]
  have hjx : j ≤ X.card := by omega
  obtain ⟨B, hb, hbj⟩ := exists_subset_card_eq hjx
  have hA : ∃ A ⊆ insert k X, A.card = a ∧ (if k ∈ A then B else A ∩ B).card = c := by
    rcases h with rfl | hsum
    · obtain ⟨D, hd, hda⟩ := exists_subset_card_eq (show a-1 ≤ X.card by omega)
      refine ⟨insert k D, insert_subset_insert k hd, ?_, ?_⟩
      · rw [card_insert_of_notMem (notMem_mono hd hp), hda]
        omega
      · simp [hbj]
    · obtain ⟨D, hd, hda, hdc⟩ := pick_inter (a := a) (y := c) hb
        (by omega) (by omega) (by omega)
      exact ⟨D, hd.trans (subset_insert k X), hda, by rwa [ite_eq_right (notMem_mono hd hp)]⟩
  obtain ⟨A, hA, hAa, hAc⟩ := hA
  obtain ⟨hd, he⟩ := cross_eq hp hq (by omega) hA hb
  obtain ⟨hF, hFa, hFd⟩ := block_spec
    (show (insert k X).card = k+1 by rw [card_insert_of_notMem hp, hx]) hA
  obtain ⟨hG, hGj, hGd⟩ := block_spec
    (show (insert (k+1) X).card = k+1 by rw [card_insert_of_notMem hq, hx])
    (hb.trans (subset_insert (k+1) X))
  have hl : insert k X ⊆ range (k+1) := by rw [range_add_one]
  have hr : insert (k+1) X ⊆ range (k+2) :=
    insert_subset (mem_range.mpr (by omega)) (range_mono (by omega))
  refine ⟨block (insert k X) A ∪ block (insert (k+1) X) B, block (insert k X) A,
    ?_, ?_, ?_, ?_, subset_union_left, ?_, ?_⟩
  · intro x hx'
    exact (mem_union.mp hx').elim (hF x) (hG x)
  · intro x hx'
    rcases mem_union.mp hx' with h' | h'
    · exact (in_block h').trans (hl.trans (range_mono (by omega)))
    · exact (in_block h').trans hr
  · rwa [card_union_of_disjoint hd, hFa, hGj, hAa, hbj]
  · have hsub : (if k ∈ A then B else A ∩ B) ⊆ X := by
      split
      · exact hb
      · exact inter_subset_right.trans hb
    have hsize := card_image_of_injOn ((erase_injOn X).mono (show
      ↑(if k ∈ A then B else A ∩ B : Finset ℕ) ⊆ (X : Set ℕ) from hsub))
    rw [deficit_union hF hG hd, hFd, hGd, he, hAa, hbj]
    unfold block
    rw [hsize, hAc]

  · exact fun _ h' hm => notMem_range_self (hl (in_block h' hm))
  · rw [hFa, hAa]
    exact seed_square hja hc

theorem two_blocks {k t a j c : ℕ} (hk : 2 ≤ k) (hhi : t ≤ 2*k) (hj : 1 ≤ j)
    (hja : j ≤ a) (ha : a ≤ k+1) (ht : a+j ≤ t) (hc : c ≤ j)
    (h : c = j ∨ a+j ≤ k+c) : Realized k t (tri a + tri j + c) := by
  exact (two_seed hk hhi hj hja ha ht hc h).realized hk

end Shade
