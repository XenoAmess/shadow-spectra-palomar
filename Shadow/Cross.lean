module

public import Shadow.Basic

@[expose] public section

namespace Shade
open Finset

theorem cross_eq {X A B : Finset ℕ} {p q : ℕ} (hp : p ∉ X) (hq : q ∉ X)
    (hne : p ≠ q) (ha : A ⊆ insert p X) (hb : B ⊆ X) :
    Disjoint (block (insert p X) A) (block (insert q X) B) ∧
    shadow (block (insert p X) A) ∩ shadow (block (insert q X) B) =
      block X (if p ∈ A then B else A ∩ B) := by
  have outside : ∀ Y ∈ block (insert p X) A, q ∉ Y := by
    intro Y hY
    obtain ⟨a, _, rfl⟩ := mem_image.mp hY
    intro h
    exact (mem_insert.mp (mem_erase.mp h).2).elim (Ne.symm hne) hq
  have inside : ∀ b ∈ B, q ∈ (insert q X : Finset ℕ).erase b := by
    intro b h
    exact mem_erase.mpr ⟨fun e => hq (e.symm ▸ hb h), mem_insert_self q X⟩
  refine ⟨disjoint_left.mpr ?_, ?_⟩
  · intro Y hY hY'
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hY'
    exact outside _ hY (inside b hb')
  ext Z
  constructor
  · intro hz
    obtain ⟨hl, hr⟩ := mem_inter.mp hz
    obtain ⟨Y, hY, hZY, _⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hl
    have hqZ : q ∉ Z := fun h => outside _ hY (hZY h)
    obtain ⟨Y', hY', d, _, rfl⟩ := mem_shadow_iff.mp hr
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hY'
    have hqb := inside b hb'
    have hqd : q = d := by
      by_contra h
      exact hqZ (mem_erase.mpr ⟨h, hqb⟩)
    subst d
    rw [erase_insert_of_ne (mem_erase.mp hqb).1, erase_insert (fun h => hq (mem_erase.mp h).2)]
      at hZY ⊢
    refine mem_image.mpr ⟨b, ?_, rfl⟩
    split
    · exact hb'
    · rename_i hpa
      obtain ⟨a, ha', rfl⟩ := mem_image.mp hY
      have hab : a = b := by
        by_contra h
        have haX := (mem_insert.mp (ha ha')).resolve_left (fun e => hpa (e ▸ ha'))
        exact (mem_erase.mp (hZY (mem_erase.mpr ⟨h, haX⟩))).1 rfl
      exact mem_inter.mpr ⟨hab ▸ ha', hb'⟩
  · intro hz
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hz
    have hbB : b ∈ B := by
      split at hb'
      · exact hb'
      · exact (mem_inter.mp hb').2
    refine mem_inter.mpr ⟨?_, ?_⟩
    · by_cases h : p ∈ A
      · have hX : X ∈ block (insert p X) A := mem_image.mpr ⟨p, h, erase_insert hp⟩
        exact erase_mem_shadow hX (hb hbB)
      · rw [ite_eq_right h] at hb'
        have hpb : p ≠ b := fun e => h (e.symm ▸ (mem_inter.mp hb').1)
        refine mem_shadow_iff.mpr ⟨_, mem_image.mpr ⟨b, (mem_inter.mp hb').1, rfl⟩,
          p, mem_erase.mpr ⟨hpb, mem_insert_self p X⟩, ?_⟩
        rw [erase_insert_of_ne hpb, erase_insert (fun h => hp (mem_erase.mp h).2)]
    · have hqb := inside b hbB
      refine mem_shadow_iff.mpr ⟨_, mem_image.mpr ⟨b, hbB, rfl⟩, q, hqb, ?_⟩
      rw [erase_insert_of_ne (mem_erase.mp hqb).1, erase_insert (fun h => hq (mem_erase.mp h).2)]

end Shade
