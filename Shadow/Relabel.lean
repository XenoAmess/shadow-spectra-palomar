module

public import Shadow.Growth
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace Shade
open Finset

private def onSets (f : ℕ ↪ ℕ) : Finset ℕ ↪ Finset ℕ := ⟨map f, map_injective f⟩

private theorem shadow_map (f : ℕ ↪ ℕ) (F : Family) :
    shadow (F.map (onSets f)) = (shadow F).map (onSets f) := by
  ext Z
  constructor
  · intro h
    obtain ⟨Y, hy, z, hz, rfl⟩ := mem_shadow_iff.mp h
    obtain ⟨X, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨x, hxX, rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨_, erase_mem_shadow hx hxX, map_erase f X x⟩
  · intro h
    obtain ⟨Y, hy, rfl⟩ := mem_map.mp h
    obtain ⟨X, hx, x, hxX, rfl⟩ := mem_shadow_iff.mp hy
    exact mem_shadow_iff.mpr ⟨_, mem_map_of_mem (onSets f) hx, f x, mem_map_of_mem f hxX,
      (map_erase f X x).symm⟩

private theorem grow_map (f : ℕ ↪ ℕ) {F : Family} (g : Grow F) :
    Grow (F.map (onSets f)) := by
  induction g with
  | start x =>
    rw [map_singleton]
    exact .start _
  | @step A x _ fresh touch ih =>
    rw [map_insert]
    refine .step ih (fun h => fresh ((mem_map' _).mp h)) ?_
    rw [← map_singleton, shadow_map, shadow_map, ← map_inter, map_nonempty]
    exact touch

theorem relabel {k : ℕ} {F : Family} {T : Finset ℕ} (hf : Uniform k F)
    (h : (F.biUnion id).card ≤ T.card) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ T) ∧ G.card = F.card ∧
       deficit k G = deficit k F ∧ (Grow F → Grow G) := by
  obtain ⟨S, hS, he⟩ := le_card_iff_exists_subset_card.mp h
  let e := Finset.equivOfCardEq he.symm
  let f := e.extendSubtype.toEmbedding
  refine ⟨F.map (onSets f), ?_, ?_, card_map _, ?_, grow_map f⟩
  · intro Y hY
    obtain ⟨X, hX, rfl⟩ := mem_map.mp hY
    exact (card_map f).trans (hf X hX)
  · intro Y hY z hz
    obtain ⟨X, hX, rfl⟩ := mem_map.mp hY
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    exact hS (e.extendSubtype_mem x (mem_biUnion.mpr ⟨X, hX, hx⟩))
  · unfold deficit
    rw [shadow_map, card_map, card_map]

/-- Growing families with labels assigned in the order of first appearance. -/
inductive Canonical (k : ℕ) : Family → Prop where
  | start : Canonical k {range k}
  | step {A : Family} {x : Finset ℕ} (c : Canonical k A) (fresh : x ∉ A)
      (touch : (shadow A ∩ shadow {x}).Nonempty) (hx : x.card = k)
      (bound : x ⊆ range ((A.biUnion id).card + 1)) : Canonical k (insert x A)

theorem Canonical.grow {k : ℕ} {A : Family} (c : Canonical k A) : Grow A := by
  induction c with
  | start => exact .start _
  | step _ fresh touch _ _ ih => exact .step ih fresh touch

theorem Canonical.uniform {k : ℕ} {A : Family} (c : Canonical k A) : Uniform k A := by
  induction c with
  | start =>
    intro x hx
    rw [mem_singleton.mp hx, card_range]
  | step _ _ _ hx _ ih =>
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact hx
    · exact ih _ h

theorem Canonical.support {k : ℕ} {A : Family} (c : Canonical k A) :
    A.biUnion id = range (A.biUnion id).card := by
  induction c with
  | start => rw [singleton_biUnion, id_eq, card_range]
  | @step A x _ _ _ _ bound ih =>
    rw [biUnion_insert, id_eq]
    let U := A.biUnion id
    have hl : range U.card ⊆ x ∪ U := ih ▸ subset_union_right
    have hr : x ∪ U ⊆ range (U.card+1) :=
      union_subset bound (Subset.trans (le_of_eq ih) (range_subset_range.mpr (Nat.le_succ _)))
    by_cases h : (x ∪ U).card ≤ U.card
    · have he := eq_of_subset_of_card_le hl (by rw [card_range]; exact h)
      change x ∪ U = range (x ∪ U).card
      rw [← he, card_range]
    · have he := eq_of_subset_of_card_le hr (by rw [card_range]; omega)
      change x ∪ U = range (x ∪ U).card
      rw [he, card_range]

private theorem old_labels {k : ℕ} {A : Family} {f : ℕ ↪ ℕ}
    (c : Canonical k (A.map (onSets f))) {z : ℕ} (hz : z ∈ A.biUnion id) :
    f z < ((A.map (onSets f)).biUnion id).card := by
  obtain ⟨Y, hy, hzY⟩ := mem_biUnion.mp hz
  rw [← mem_range, ← c.support]
  exact mem_biUnion.mpr ⟨_, mem_map_of_mem (onSets f) hy, mem_map_of_mem f hzY⟩

private theorem extend_labels {k : ℕ} {A : Family} {f : ℕ ↪ ℕ}
    (c : Canonical k (A.map (onSets f))) (v : ℕ) :
    ∃ e : ℕ ↪ ℕ, A.map (onSets e) = A.map (onSets f) ∧
      e v ≤ ((A.map (onSets f)).biUnion id).card := by
  by_cases hv : v ∈ A.biUnion id
  · exact ⟨f, rfl, (old_labels c hv).le⟩
  let n := ((A.map (onSets f)).biUnion id).card
  let e := f.trans (Equiv.swap (f v) n).toEmbedding
  refine ⟨e, ?_, le_of_eq (Equiv.swap_apply_left (f v) n)⟩
  rw [map_eq_image, map_eq_image]
  refine image_congr ?_
  intro X hX
  change X.map e = X.map f
  rw [map_eq_image, map_eq_image]
  refine image_congr ?_
  intro x hx
  have hm : x ∈ A.biUnion id := mem_biUnion.mpr ⟨X, hX, hx⟩
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (f.injective h ▸ hm)) (old_labels c hm).ne

private theorem canonical_embedding {k : ℕ} {F : Family} (hf : Uniform k F) (g : Grow F) :
    ∃ f : ℕ ↪ ℕ, Canonical k (F.map (onSets f)) := by
  induction g with
  | start X =>
    have he : X.card = (range k).card := (hf _ (mem_singleton_self _)).trans (card_range k).symm
    let e := Finset.equivOfCardEq he
    let f := e.extendSubtype.toEmbedding
    have hr : onSets f X = range k := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
        exact e.extendSubtype_mem x hx
      · change (range k).card ≤ (X.map f).card
        rw [card_map, he]
    refine ⟨f, ?_⟩
    rw [map_singleton, hr]
    exact .start
  | @step A x _ fresh touch ih =>
    obtain ⟨f, cf⟩ := ih (fun y hy => hf y (mem_insert_of_mem hy))
    obtain ⟨z, hz⟩ := touch
    obtain ⟨hL, hR⟩ := mem_inter.mp hz
    obtain ⟨Y, hY, hsub⟩ := exists_subset_of_mem_shadow hL
    obtain ⟨Z, hZ, v, _, hdel⟩ := mem_shadow_iff.mp hR
    rw [mem_singleton.mp hZ] at hdel
    obtain ⟨e, he, hv⟩ := extend_labels cf v
    have ce : Canonical k (A.map (onSets e)) := he.symm ▸ cf
    refine ⟨e, ?_⟩
    rw [map_insert]
    refine .step ce (fun h => fresh ((mem_map' _).mp h)) ?_ ?_ ?_
    · rw [← map_singleton, shadow_map, shadow_map, ← map_inter, map_nonempty]
      exact ⟨z, hz⟩
    · exact (card_map e).trans (hf x (mem_insert_self _ _))
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      rw [mem_range]
      by_cases h : u = v
      · rw [h, he]
        exact Nat.lt_succ_of_le hv
      · have huz := hdel ▸ (mem_erase.mpr ⟨h, hu⟩ : u ∈ x.erase v)
        have hm : u ∈ A.biUnion id := mem_biUnion.mpr ⟨Y, hY, hsub huz⟩
        exact Nat.lt_succ_of_lt (old_labels ce hm)

/-- First-appearance labelling is induced by a single injection on the points. -/
theorem canonical_relabel_map {k : ℕ} {F : Family} (hf : Uniform k F) (g : Grow F) :
    ∃ f : ℕ ↪ ℕ, Canonical k (F.image (map f)) ∧ (F.image (map f)).card = F.card ∧
      deficit k (F.image (map f)) = deficit k F := by
  obtain ⟨f, hc⟩ := canonical_embedding hf g
  refine ⟨f, ?_⟩
  have hm : F.image (map f) = F.map (onSets f) := (map_eq_image (onSets f) F).symm
  rw [hm]
  refine ⟨hc, card_map _, ?_⟩
  unfold deficit
  rw [shadow_map, card_map, card_map]

theorem canonical_relabel {k : ℕ} {F : Family} (hf : Uniform k F) (g : Grow F) :
    ∃ G : Family, Canonical k G ∧ G.card = F.card ∧ deficit k G = deficit k F := by
  obtain ⟨f, h⟩ := canonical_relabel_map hf g
  exact ⟨F.image (map f), h⟩

end Shade
