module

public import Shadow.Graph

@[expose] public section

namespace Shade
open Finset

/-- A two-step walk in the Johnson graph bounds the directed difference by two.
At distance two, the two steps account for all the differences. -/
private theorem two_steps {x y z : Finset ℕ}
    (h1 : (x \ z).card = 1) (h2 : (z \ y).card = 1) (hd : 2 ≤ (x \ y).card) :
    (x \ y).card = 2 ∧ (x \ z) ∪ (z \ y) = x \ y := by
  have h : x \ y ⊆ (x \ z) ∪ (z \ y) := by
    intro a ha
    obtain ⟨hx, hy⟩ := mem_sdiff.mp ha
    by_cases hz : a ∈ z
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,hy⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hz⟩)
  have hle := card_union_le (x \ z) (z \ y)
  have := card_le_card h
  exact ⟨by omega, (eq_of_subset_of_card_le h (by omega)).symm⟩

private theorem recover_swap {x z : Finset ℕ} {a b : ℕ}
    (ha : x \ z = {a}) (hb : z \ x = {b}) : insert b (x.erase a) = z := by
  ext w
  have ha' : w ∈ x ∧ w ∉ z ↔ w = a := by
    rw [← mem_sdiff, ha, mem_singleton]
  have hb' : w ∈ z ∧ w ∉ x ↔ w = b := by
    rw [← mem_sdiff, hb, mem_singleton]
  rw [mem_insert, mem_erase, ne_eq, ← ha', ← hb']
  by_cases hx : w ∈ x <;> by_cases hz : w ∈ z <;> simp [hx,hz]

/-- At distance two a common neighbour is determined by one deleted and one
inserted point. Larger distances have no common neighbours. -/
private theorem far_codes {x y : Finset ℕ} {G : Family} (he : x.card = y.card)
    (hd : 2 ≤ (x \ y).card) (hg : ∀ z ∈ G, Close x z ∧ Close y z) :
    G.card ≤ 4 := by
  by_cases hn : G.Nonempty
  · obtain ⟨w, hw⟩ := hn
    obtain ⟨hx,hy⟩ := hg w hw
    have dx := (two_steps hx.2.1 hy.2.2 hd).1
    have dy := card_sdiff_comm he
    let D := (x \ y) ×ˢ (y \ x)
    let f := fun t : ℕ × ℕ => insert t.2 (x.erase t.1)
    have hsub : G ⊆ D.image f := by
      intro z hz
      obtain ⟨h1,h2⟩ := hg z hz
      obtain ⟨a,ha⟩ := card_eq_one.mp h1.2.1
      obtain ⟨b,hb⟩ := card_eq_one.mp h1.2.2
      refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨?_,?_⟩, recover_swap ha hb⟩
      · change a ∈ x \ y
        rw [← (two_steps h1.2.1 h2.2.2 hd).2, ha]
        exact mem_union_left _ (mem_singleton_self _)
      · change b ∈ y \ x
        rw [← (two_steps h2.2.1 h1.2.2 (by omega)).2, hb]
        exact mem_union_right _ (mem_singleton_self _)
    exact (card_le_card hsub).trans (card_image_le.trans (by
      unfold D
      rw [card_product, ← dy, dx]))
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

/-- If a common neighbour uses a point outside the union, its two inserted
points agree. Unless the endpoints coincide, it must retain the intersection. -/
private theorem common_outside {x y z : Finset ℕ} (hne : x ≠ y)
    (hx : Close x z) (hy : Close y z) (hout : ¬z ⊆ x ∪ y) : x ∩ y ⊆ z := by
  obtain ⟨b,hbz,hb⟩ := not_subset.mp hout
  simp only [mem_union, not_or] at hb
  intro a ha
  obtain ⟨hax, hay⟩ := mem_inter.mp ha
  by_contra haz
  have eq (u : Finset ℕ) (hu : Close u z) (hbu : b ∉ u) (hau : a ∈ u) :
      insert a (z.erase b) = u := by
    apply recover_swap
    · exact (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hbz,hbu⟩)) (by rw [hu.2.2,card_singleton])).symm
    · exact (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hau,haz⟩)) (by rw [hu.2.1,card_singleton])).symm
  exact hne ((eq x hx hb.1 hax).symm.trans (eq y hy hb.2 hay))

/-- Edges on a fixed face form a star. Off that face all possible common
neighbours belong to the block supported by the union of the two endpoints. -/
theorem code_bound {k m : ℕ} {F : Family} {N : Finset ℕ → Family} (hk : 2 ≤ k)
    (hf : Uniform k F) (hm : MaxBlock k F m) (hm2 : 2 ≤ m)
    (hn : AdjacentIn N F) (hs : FaceStar N F) : Codes N F m := by
  intro x hx y hy hne
  have ex := hf x hx
  have ey := hf y hy
  have hg : ∀ z ∈ N x ∩ N y, Close x z ∧ Close y z := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    exact ⟨hs.1 x hx z h1, hs.1 y hy z h2⟩
  by_cases hd : 2 ≤ (x \ y).card
  · have hny : y ∉ N x := fun h => by
      have := (hs.1 x hx y h).2.1
      omega
    rw [ite_eq_right hny]
    exact (far_codes (ex.trans ey.symm) hd hg).trans (le_max_left _ _)
  have hp : 0 < (x \ y).card := card_pos.mpr (sdiff_nonempty.mpr fun h =>
    hne (eq_of_subset_of_card_le h (by omega)))
  have hi := card_sdiff_add_card_inter x y
  have hu := card_union_add_card_inter x y
  have hinter : (x ∩ y).card = k-1 := by omega
  have hface : x ∩ y ∈ shadow F := mem_shadow_iff_exists_mem_card_add_one.mpr
    ⟨x,hx,inter_subset_left,by rw [hinter, Nat.sub_add_cancel (le_trans (by decide) hk), ex]⟩
  obtain ⟨c,_,_,hstar⟩ := hs.2 _ hface
  let B := part F (x ∪ y)
  let G := B \ {x,y}
  have he : ({x,y} : Family) ⊆ B := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact mem_filter.mpr ⟨hx,subset_union_left⟩
    · rw [mem_singleton.mp h]
      exact mem_filter.mpr ⟨hy,subset_union_right⟩
  have hb : B.card ≤ m := hm.2 _ (by omega)
  have hG : G.card ≤ m - 2 := by
    unfold G
    rw [card_sdiff_of_subset he, card_insert_of_notMem (by simpa using hne), card_singleton]
    omega
  have hall : ∀ z ∈ N x ∩ N y, z ∈ G ∨ (z = c ∧ y ∉ N x) := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    obtain ⟨h3,h4⟩ := hg z hz
    have hzf := hn.1 x hx h1
    by_cases hsub : z ⊆ x ∪ y
    · left
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨hzf,hsub⟩,?_⟩
      simp [Ne.symm h3.1, Ne.symm h4.1]
    · right
      have hzface := common_outside hne h3 h4 hsub
      have hcx := hstar x hx inter_subset_left z hzf hzface h1
      have hcy := hstar y hy inter_subset_right z hzf hzface h2
      have heq : z = c := hcx.resolve_left fun h =>
        hne (h.trans (hcy.resolve_right (fun e => h3.1 (h.trans e.symm))).symm)
      exact ⟨heq,fun hxy =>
        (hstar x hx inter_subset_left y hy inter_subset_right hxy).elim
          (fun h => h3.1 (h.trans heq.symm)) (fun h => h4.1 (h.trans heq.symm))⟩
  split
  next hxy =>
    have h : N x ∩ N y ⊆ G := fun z hz =>
      (hall z hz).resolve_right fun h => h.2 hxy
    exact (card_le_card h).trans hG
  next =>
    have h : N x ∩ N y ⊆ insert c G := by
      intro z hz
      exact mem_insert.mpr ((hall z hz).elim Or.inr (fun h => Or.inl h.1))
    have hcard := (card_le_card h).trans (card_insert_le c G)
    exact hcard.trans (le_trans (by omega) (le_max_right _ _))

end Shade
