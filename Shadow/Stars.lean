module

public import Shadow.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Shade
open Finset

private def fibre (F : Family) (S : Finset ℕ) : Family :=
  F.filter (S ⊆ ·)

private def spokes (M : Family) (c x : Finset ℕ) : Family :=
  M.filter fun y => x ∈ M ∧ x ≠ y ∧ (x = c ∨ y = c)

private lemma spokes_sum {F M : Family} (h : M ⊆ F) {c : Finset ℕ} (hc : c ∈ M) :
    (∑ x ∈ F, (spokes M c x).card) + 2 = 2 * M.card := by
  rw [← sum_subset (f := fun x => (spokes M c x).card) h (by
    intro x _ hx
    simp [spokes, hx])]
  have hroot : spokes M c c = M.erase c := by
    ext y
    simp [spokes, hc, ne_comm, and_comm]
  have hleaves : ∑ x ∈ M.erase c, (spokes M c x).card = (M.erase c).card := by
    rw [card_eq_sum_ones (M.erase c)]
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨hne,hxM⟩ := mem_erase.mp hx
    have hs : spokes M c x = {c} := by
      ext y
      simp only [spokes, mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, _, _, hxc | hyc⟩
        · exact (hne hxc).elim
        · exact hyc
      · rintro rfl
        exact ⟨hc, hxM, hne, Or.inr rfl⟩
    rw [hs, card_singleton]
  rw [← sum_erase_add M (fun x => (spokes M c x).card) hc, hleaves, hroot]
  have := card_erase_add_one hc
  omega

private lemma face_size {k : ℕ} {F : Family} (hf : Uniform k F)
    {S : Finset ℕ} (hs : S ∈ shadow F) : S.card + 1 = k := by
  obtain ⟨x,hx,_,he⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hs
  exact he.symm.trans (hf x hx)

private lemma total_fibres {k : ℕ} {F : Family} (hf : Uniform k F) :
    ∑ S ∈ shadow F, (fibre F S).card = F.card * k := by
  have hcount (x : Finset ℕ) (hx : x ∈ F) :
      ((shadow F).filter (· ⊆ x)).card = k := by
    have he : (shadow F).filter (· ⊆ x) = x.image x.erase := by
      ext S
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨hs,hsx⟩
        have hs' : S ∈ shadow {x} :=
          mem_shadow_iff_exists_mem_card_add_one.mpr
            ⟨x,mem_singleton_self _,hsx,(hf x hx).trans (face_size hf hs).symm⟩
        simpa using (mem_shadow_iff.mp hs')
      · rintro ⟨u,hu,rfl⟩
        exact ⟨erase_mem_shadow hx hu, erase_subset _ _⟩
    rw [he, card_image_of_injOn (erase_injOn x), hf _ hx]
  simp only [fibre, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ F, k := by
      refine sum_congr rfl ?_
      intro x hx
      simpa only [card_filter] using hcount x hx
    _ = _ := by simp

private lemma unique_face {k : ℕ} {F : Family} (hf : Uniform k F)
    {x y S : Finset ℕ} (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y)
    (hs : S ∈ shadow F) (hsx : S ⊆ x) (hsy : S ⊆ y) : S = x ∩ y := by
  apply eq_of_subset_of_card_le (subset_inter hsx hsy)
  have hlt : (x ∩ y).card < x.card := by
    by_contra! h
    have hi := eq_of_subset_of_card_le inter_subset_left h
    apply hne
    apply eq_of_subset_of_card_le
    · exact hi ▸ (inter_subset_right (s₁ := x) (s₂ := y))
    · rw [hf _ hx, hf _ hy]
  rw [hf _ hx] at hlt
  have := face_size hf hs
  omega

/-- Put a star on the fibre of each shadow face. Each unordered edge belongs to
exactly one star. The construction also works below the stated uniformity range. -/
theorem stars {k : ℕ} {F : Family} (_hk : 2 ≤ k) (hf : Uniform k F) :
    ∃ N, AdjacentIn N F ∧ FaceStar N F ∧ ∑ x ∈ F, (N x).card = 2 * deficit k F := by
  have hchoose (S : Finset ℕ) : ∃ c, S ∈ shadow F → c ∈ fibre F S := by
    by_cases hs : S ∈ shadow F
    · obtain ⟨x,hx,hsx,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hs
      exact ⟨x, fun _ => mem_filter.mpr ⟨hx,hsx⟩⟩
    · exact ⟨∅,fun hc => (hs hc).elim⟩
  let c : Finset ℕ → Finset ℕ := fun S => (hchoose S).choose
  have hc (S : Finset ℕ) (hs : S ∈ shadow F) : c S ∈ fibre F S := (hchoose S).choose_spec hs
  let E (x S : Finset ℕ) := spokes (fibre F S) (c S) x
  let N (x : Finset ℕ) := (shadow F).biUnion (E x)
  have edge {x y S : Finset ℕ} :
      y ∈ E x S ↔ y ∈ F ∧ S ⊆ y ∧ x ∈ F ∧ S ⊆ x ∧ x ≠ y ∧ (x = c S ∨ y = c S) := by
    simp only [E, spokes, fibre, mem_filter, and_assoc]
  have incident {x y : Finset ℕ} :
      y ∈ N x ↔ ∃ S ∈ shadow F, y ∈ E x S := mem_biUnion
  refine ⟨N, ⟨?_,?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro x _ y hy
    obtain ⟨S,_,he⟩ := incident.mp hy
    exact (edge.mp he).1
  · intro x _ hx
    obtain ⟨S,_,he⟩ := incident.mp hx
    exact (edge.mp he).2.2.2.2.1 rfl
  · intro x _ y _
    constructor <;> intro h <;>
      obtain ⟨S,hs,he⟩ := incident.mp h <;>
      obtain ⟨ha,hsa,hb,hsb,hab,hor⟩ := edge.mp he <;>
      exact incident.mpr ⟨S,hs,edge.mpr ⟨hb,hsb,ha,hsa,hab.symm,hor.symm⟩⟩
  · intro x hx y hy
    obtain ⟨S,hs,he⟩ := incident.mp hy
    obtain ⟨hyF,hsy,_,hsx,hxy,_⟩ := edge.mp he
    have hi := unique_face hf hx hyF hxy hs hsx hsy
    have hlen := face_size hf hs
    refine ⟨hxy,?_,?_⟩
    · rw [card_sdiff, inter_comm, ← hi, hf _ hx]
      omega
    · rw [card_sdiff, ← hi, hf _ hyF]
      omega
  · intro S hs
    obtain ⟨hx,hsx⟩ := mem_filter.mp (hc S hs)
    refine ⟨c S,hx,hsx,?_⟩
    intro y hy hsy z hz hsz hzy
    obtain ⟨T,ht,he⟩ := incident.mp hzy
    obtain ⟨_,htz,_,hty,hyz,hor⟩ := edge.mp he
    have hi := (unique_face hf hy hz hyz hs hsy hsz).trans
      (unique_face hf hy hz hyz ht hty htz).symm
    exact hi.symm ▸ hor
  · have deg (x : Finset ℕ) (hx : x ∈ F) :
        (N x).card = ∑ S ∈ shadow F, (E x S).card := by
      apply card_biUnion
      intro S hs T ht hne
      apply disjoint_left.mpr
      intro y hys hyt
      obtain ⟨hy,hsy,_,hsx,hxy,_⟩ := edge.mp hys
      obtain ⟨_,hty,_,htx,_,_⟩ := edge.mp hyt
      exact hne ((unique_face hf hx hy hxy hs hsx hsy).trans
        (unique_face hf hx hy hxy ht htx hty).symm)
    have heq : (∑ x ∈ F, (N x).card) + (shadow F).card * 2 = 2 * (F.card * k) := by
      rw [sum_congr rfl deg, sum_comm, ← total_fibres hf, mul_sum]
      rw [show (shadow F).card * 2 = ∑ _ ∈ shadow F, (2 : ℕ) by simp, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro S hs
      exact spokes_sum (filter_subset _ _) (hc S hs)
    unfold deficit
    omega

end Shade
