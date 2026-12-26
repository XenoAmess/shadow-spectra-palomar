module

public import Shadow.Reservoir

@[expose] public section

namespace Shade
open Finset

/- Triple packings on the first k+1 points. Their complements in the
   full (k+3)-set contain the last two points. -/

private def triples8 : Family :=
  {{0, 1, 2}, {0, 3, 6}, {0, 4, 8}, {0, 5, 7},
   {1, 3, 8}, {1, 4, 7}, {1, 5, 6}, {2, 3, 7},
   {2, 4, 6}, {2, 5, 8}, {3, 4, 5}, {6, 7, 8}}

private def triples9 : Family :=
  {{0, 5, 6}, {1, 4, 6}, {2, 3, 6}, {1, 5, 7},
   {0, 2, 7}, {3, 4, 7}, {2, 5, 8}, {1, 3, 8},
   {0, 4, 8}, {3, 5, 9}, {2, 4, 9}, {0, 1, 9},
   {6, 7, 8}}

private def triples10 : Family :=
  {{0, 5, 6}, {1, 4, 6}, {2, 3, 6}, {1, 5, 7},
   {0, 2, 7}, {3, 4, 7}, {2, 5, 8}, {1, 3, 8},
   {0, 4, 8}, {3, 5, 9}, {2, 4, 9}, {0, 1, 9},
   {4, 5, 10}, {0, 3, 10}, {1, 2, 10}, {6, 7, 8},
   {6, 9, 10}}

private def complements (k : ℕ) (S : Family) : Family :=
  S.image fun x => range (k+3) \ x

private theorem separated_free {k : ℕ} {P : Family} (hu : Uniform k P)
    (hs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 ≤ (x \ y).card) : deficit k P = 0 := by
  induction P using Finset.induction_on with
  | empty => simp [deficit]
  | @insert x P hx ih =>
    have hu' : Uniform k P := fun _ hy => hu _ (mem_insert_of_mem hy)
    have hx' : Uniform k {x} := by
      intro y hy
      rw [mem_singleton.mp hy]
      exact hu _ (mem_insert_self _ _)
    have hp := ih hu'
      (fun _ hy _ hz => hs _ (mem_insert_of_mem hy) _ (mem_insert_of_mem hz))
    have dis : Disjoint (shadow {x}) (shadow P) := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨w, hw, a, _, he⟩ := mem_shadow_iff.mp hz
      rw [mem_singleton.mp hw] at he
      obtain ⟨y, hy, hzy⟩ := exists_subset_of_mem_shadow hz'
      have hxy : x ≠ y := by rintro rfl; exact hx hy
      have hsmall : x \ y ⊆ {a} := by
        intro b hb
        obtain ⟨hbx, hby⟩ := mem_sdiff.mp hb
        refine mem_singleton.mpr (by_contra fun h => ?_)
        apply hby
        apply hzy
        rw [← he]
        exact mem_erase.mpr ⟨h, hbx⟩
      have hcard := card_le_card hsmall
      rw [card_singleton] at hcard
      have := hs x (mem_insert_self _ _) y (mem_insert_of_mem hy) hxy
      omega
    have hd : deficit k {x} = 0 := by
      simp [deficit, shadow_single_card, hu x (mem_insert_self _ _)]
    rw [← singleton_union, deficit_union hx' hu' (disjoint_singleton_left.mpr hx),
      disjoint_iff_inter_eq_empty.mp dis, hd, hp, card_empty]

private theorem verify_short {k t : ℕ} (P : Family)
    (h : (∀ x ∈ P, x.card = k) ∧ (∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x) ∧
      (∀ x ∈ P, k+1 ∈ x) ∧ t ≤ P.card ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 ≤ (x \ y).card) :
    ∃ P : Family, Uniform k P ∧ (∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x) ∧
      (∀ x ∈ P, k+1 ∈ x) ∧ t ≤ P.card ∧ deficit k P = 0 := by
  obtain ⟨hu, hb, hc, ht, hs⟩ := h
  exact ⟨P, hu, hb, hc, ht, separated_free hu hs⟩

theorem short_reservoir {k : ℕ} (hk : 8 ≤ k) (hk' : k ≤ 10) :
    ∃ P : Family, Uniform k P ∧ (∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x) ∧
      (∀ x ∈ P, k+1 ∈ x) ∧ (if k=8 then 12 else if k=9 then 13 else 17) ≤ P.card ∧
      deficit k P = 0 := by
  rcases (show k = 8 ∨ k = 9 ∨ k = 10 by omega) with rfl | rfl | rfl
  · apply verify_short (complements 8 triples8)
    decide +kernel
  · apply verify_short (complements 9 triples9)
    decide +kernel
  · apply verify_short (complements 10 triples10)
    decide +kernel

end Shade
