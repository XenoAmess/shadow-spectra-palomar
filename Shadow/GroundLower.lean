module

public import Shadow.GroundDefs
public import Shadow.TripleBound
public import Shadow.TripleParity
public import Shadow.Classification

@[expose] public section

namespace Shade
open Finset

/-- In rank two every face is a singleton, so attaining zero deficit
already requires two points per member. -/
private theorem rank_two_lower {n : ℕ} {F : Family} (hf : Uniform 2 F)
    (hb : ∀ x ∈ F, x ⊆ range n) (hd : deficit 2 F = 0) : 2 * F.card ≤ n := by
  have hs : shadow F ⊆ powersetCard 1 (range n) := by
    intro y hy
    obtain ⟨x, hx, hs, hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hy
    have h := hf x hx
    exact mem_powersetCard.mpr ⟨hs.trans (hb x hx), by omega⟩
  have hl := card_le_card hs
  rw [card_powersetCard, card_range, Nat.choose_one_right] at hl
  unfold deficit at hd
  omega

private theorem no_one_support {k n : ℕ} {F : Family} (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range n) (hd : deficit k F = 0) (ht : 2 ≤ F.card) :
    k+2 ≤ n := by
  by_contra! h
  have hp : part F (range (k+1)) = F := by
    exact filter_true_of_mem (fun x hx => (hb x hx).trans (range_mono (by omega)))
  obtain ⟨A, ha, he⟩ := part_block hf (card_range (k+1))
  obtain ⟨_, hc, hd'⟩ := block_spec (card_range (k+1)) ha
  rw [← he, hp] at hc hd'
  have hpos : 2 ≤ A.card * (A.card - 1) := by
    have hm := Nat.mul_le_mul (show 2 ≤ A.card by omega) (show 1 ≤ A.card - 1 by omega)
    omega
  unfold tri at hd'
  omega

/-- Only these two parameter pairs require the second largest shadow. -/
def exceptional (k t : ℕ) : Prop := (k=4 ∧ t=7) ∨ (k=6 ∧ t=12)

instance (k t : ℕ) : Decidable (exceptional k t) := by
  unfold exceptional
  infer_instance

/-- For ranks 4 and 6 the matching bound allows equality. A family of
    deficit one rules out that last row. -/
private theorem cap3_lower {k t n : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k)
    (hc : exceptional k t → Bounded k t 1 n) {F : Family} (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range n) (hcard : F.card = t) (hd : deficit k F = 0)
    (hn : n ≤ k+3) :
    t ≤ cap3 k := by
  have hpack := triple_bound_zero (by omega) hf
    (fun x hx => (hb x hx).trans (range_mono hn)) hd
  by_cases hlarge : 8 ≤ k
  · unfold cap3
    split_ifs <;> omega
  have hnex : ¬exceptional k t := by
    intro hex
    obtain ⟨G, hg, hbg, hsize, hdef⟩ := hc hex
    have hs : 6*t = (k+3)*(k+2) ∧ k%2 = 0 := by
      rcases hex with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact triple_not_one (by omega) hg (fun x hx => (hbg x hx).trans (range_mono hn))
      (by rw [hsize, hs.1]) hs.2 hdef
  unfold exceptional at hnex
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num [cap3] at hpack hnex ⊢ <;> omega

theorem top_lower {k t n : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hh : t ≤ 2*k)
    (hzero : Bounded k t 0 n) (hc : exceptional k t → Bounded k t 1 n) :
    minimum k t ≤ n := by
  obtain ⟨F, hf, hb, hsize, hd⟩ := hzero
  unfold minimum
  split
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < F.card by omega)
    have h := card_le_card (hb x hx)
    rw [hf x hx, card_range] at h
    exact h
  split
  · subst k
    rw [← hsize]
    exact rank_two_lower hf hb hd
  split
  · exact no_one_support hf hb hd (by omega)
  have hint : k+3 ≤ n := by
    by_contra! h
    have hm := pair_bound_zero hk hf
      (fun x hx => (hb x hx).trans (range_mono (by omega))) hd
    omega
  split
  · exact hint
  · by_contra! h
    have := cap3_lower (by omega) (by omega) hh hc hf hb hsize hd (by omega)
    omega

end Shade
