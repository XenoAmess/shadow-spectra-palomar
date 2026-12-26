module

public import Shadow.Blocks

@[expose] public section

namespace Shade
open Finset

/-- On k+2 points a k-set avoids all old faces exactly when its
complementary pair avoids all old complementary pairs. -/
private theorem fresh_pair_iff {k : ℕ} {U x : Finset ℕ} {F : Family}
    (hk : 2 ≤ k) (hu : U.card = k+2) (hx : x ⊆ U) (hc : x.card = k)
    (hf : Uniform k F) (hb : ∀ y ∈ F, y ⊆ U) :
    Disjoint (U \ x) (F.biUnion (U \ ·)) ↔ Disjoint (shadow {x}) (shadow F) := by
  constructor
  · intro hd
    refine disjoint_left.mpr ?_
    intro z h hz
    obtain ⟨u, hu', hzx, hcz⟩ := mem_shadow_iff_exists_mem_card_add_one.mp h
    have heq := mem_singleton.mp hu'
    subst u
    obtain ⟨y, hy, hzy, _⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hz
    have sub : U ⊆ x ∪ y := by
      intro p hp
      by_contra hn
      have hnp := mt mem_union.mpr hn
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hp, fun hm => hnp (.inl hm)⟩)
        (mem_biUnion.mpr ⟨y, hy, mem_sdiff.mpr ⟨hp, fun hm => hnp (.inr hm)⟩⟩)
    have h1 := card_le_card sub
    have h2 := card_le_card (subset_inter hzx hzy)
    have h3 := card_union_add_card_inter x y
    have h4 := hf y hy
    omega
  · intro hd
    refine disjoint_left.mpr ?_
    intro p hx' hp'
    obtain ⟨hpu, hpx⟩ := mem_sdiff.mp hx'
    obtain ⟨y, hy, hpy⟩ := mem_biUnion.mp hp'
    have sub : x ∪ y ⊆ U.erase p := by
      intro q hq
      rcases mem_union.mp hq with hm | hm
      · exact mem_erase.mpr ⟨fun e => hpx (e ▸ hm), hx hm⟩
      · exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hpy).2 (e ▸ hm), hb y hy hm⟩
    have h1 := card_le_card sub
    rw [card_erase_of_mem hpu] at h1
    have h2 := card_union_add_card_inter x y
    have h3 := hf y hy
    obtain ⟨z, hz, hcz⟩ := exists_subset_card_eq (show k-1 ≤ (x ∩ y).card by omega)
    exact disjoint_left.mp hd
      (mem_shadow_iff_exists_mem_card_add_one.mpr
        ⟨x, mem_singleton_self _, hz.trans inter_subset_left, by omega⟩)
      (mem_shadow_iff_exists_mem_card_add_one.mpr
        ⟨y, hy, hz.trans inter_subset_right, by omega⟩)

/-- The complement edges of a zero-deficit family form a matching. -/
theorem pair_bound_zero {k : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hd : deficit k F = 0) : 2 * F.card ≤ k+2 := by
  let U := range (k+2)
  have hu : U.card = k+2 := card_range _
  have count : (F.biUnion (U \ ·)).card = 2 * F.card := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert x F hx ih =>
      have hcx := hf x (mem_insert_self _ _)
      have hbx := hb x (mem_insert_self _ _)
      have hf' : Uniform k F := fun y hy => hf y (mem_insert_of_mem hy)
      have hb' : ∀ y ∈ F, y ⊆ U := fun y hy => hb y (mem_insert_of_mem hy)
      have hsing : Uniform k {x} := by simpa [Uniform] using hcx
      rw [← singleton_union, deficit_union hsing hf' (disjoint_singleton_left.mpr hx)] at hd
      have hzero : (shadow {x} ∩ shadow F).card = 0 := by omega
      have hdis := (fresh_pair_iff hk hu hbx hcx hf' hb').mpr
        (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hzero))
      rw [biUnion_insert, card_union_of_disjoint hdis, ih hf' hb' (by omega),
        card_sdiff_of_subset hbx, hcx, card_range, card_insert_of_notMem hx]
      omega
  have sub : F.biUnion (U \ ·) ⊆ U :=
    biUnion_subset_iff_forall_subset.mpr fun _ _ => sdiff_subset
  rw [← count, ← hu]
  exact card_le_card sub

/-- Add unused complement pairs until reaching the prescribed size. -/
theorem pair_pad {k t : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hs : F.card ≤ t) (ht : 2*t ≤ k+2) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ range (k+2)) ∧
      G.card = t ∧ deficit k G = deficit k F := by
  let U := range (k+2)
  have hu : U.card = k+2 := card_range _
  induction t, hs using Nat.le_induction with
  | base => exact ⟨F,hf,hb,rfl,rfl⟩
  | succ m _ ih =>
    obtain ⟨G,hg,hb',hc,hd⟩ := ih (by omega)
    let used := G.biUnion (U \ ·)
    have hused : used.card ≤ 2*m := by
      refine card_biUnion_le.trans ?_
      calc
        _ = ∑ _x ∈ G, 2 := by
          apply sum_congr rfl
          intro x hx
          rw [card_sdiff_of_subset (hb' x hx), hg x hx, card_range]
          omega
        _ ≤ 2*m := by simp [hc, Nat.mul_comm]
    have hfree := card_le_card_sdiff_add_card (s := U) (t := used)
    obtain ⟨e, he, hce⟩ := exists_subset_card_eq (show 2 ≤ (U \ used).card by omega)
    have heu : e ⊆ U := he.trans sdiff_subset
    let x := U \ e
    have hcx : x.card = k := by rw [card_sdiff_of_subset heu, hce, hu, Nat.add_sub_cancel]
    have hdis : Disjoint (shadow {x}) (shadow G) := by
      apply (fresh_pair_iff hk hu sdiff_subset hcx hg hb').mp
      rw [show U \ x = e from Finset.sdiff_sdiff_eq_self heu]
      exact disjoint_left.mpr fun _ hp => (mem_sdiff.mp (he hp)).2
    have hx : x ∉ G := by
      intro hn
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < x.card by omega)
      exact disjoint_left.mp hdis (erase_mem_shadow (mem_singleton_self _) hp)
        (erase_mem_shadow hn hp)
    have hsing : Uniform k {x} := by simpa [Uniform] using hcx
    refine ⟨insert x G, ?_, ?_, by rw [card_insert_of_notMem hx, hc], ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact hcx
      · exact hg y h
    · intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact sdiff_subset
      · exact hb' y h
    · have dz : deficit k {x} = 0 := by simp [deficit, shadow_single_card, hcx]
      rw [← singleton_union, deficit_union hsing hg (disjoint_singleton_left.mpr hx),
        dz, hd, disjoint_iff_inter_eq_empty.mp hdis, card_empty, zero_add, add_zero]

end Shade
