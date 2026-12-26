module

public import Shadow.Pieces
public import Shadow.Join

@[expose] public section

namespace Shade
open Finset

theorem decompose {k : ℕ} {F : Family} (hf : Uniform k F) (hne : F.Nonempty) :
    Spectrum k F.card (deficit k F) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    obtain ⟨A,ha,g,hn,hs,hdis⟩ := extract_piece hf hne
    have hu : Uniform k A := fun x hx => hf x (ha hx)
    have hp : Spectrum k A.card (deficit k A) := by
      obtain ⟨G,hg,hsub,hsize,hd,hgrow⟩ :=
        relabel (T := range (k+A.card-1)) hu (by rw [card_range]; exact hs)
      have hx := Spectrum.piece (hgrow g) hg (by rw [hsize]; exact hsub)
      rwa [hsize,hd] at hx
    by_cases he : A = F
    · exact he ▸ hp
    have hb : (F \ A).Nonempty := sdiff_nonempty.mpr (fun h => he (Subset.antisymm ha h))
    have hub : Uniform k (F \ A) := fun x hx => hf x (mem_sdiff.mp hx).1
    have ht := hp.join (ih _ (sdiff_ssubset ha hn) hub hb)
    have hd := deficit_union hu hub disjoint_sdiff
    rw [union_sdiff_of_subset ha, disjoint_iff_inter_eq_empty.mp hdis, card_empty, add_zero] at hd
    rw [hd, ← show A.card + (F \ A).card = F.card by
      rw [card_sdiff_of_subset ha, Nat.add_sub_of_le (card_le_card ha)]]
    exact ht

theorem recurrence {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    Realized k t d ↔ Spectrum k t d := by
  constructor
  · rintro ⟨F,hf,rfl,rfl⟩
    exact decompose hf (card_pos.mp ht)
  · intro h
    clear ht
    induction h with
    | @piece A _ u _ => exact ⟨A,u,rfl,rfl⟩
    | join _ _ l r => exact add_realized hk l r

def ShadowSize (k t s : ℕ) := ∃ F : Family, Uniform k F ∧ F.card = t ∧ (shadow F).card = s

theorem to_shadow {k t s : ℕ} :
    ShadowSize k t s ↔ ∃ d, Realized k t d ∧ s + d = t*k := by
  constructor
  · rintro ⟨F,hf,rfl,rfl⟩
    exact ⟨_,⟨F,hf,rfl,rfl⟩,Nat.add_sub_of_le (shadow_le hf)⟩
  · rintro ⟨_,⟨F,hf,rfl,rfl⟩,h⟩
    refine ⟨F,hf,rfl,?_⟩
    have := shadow_le hf
    unfold deficit at h
    omega

end Shade
