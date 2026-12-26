module

public import Shadow.GroundLower
public import Shadow.GroundTable
public import Shadow.ReservePad
public import Shadow.SmallReserve

@[expose] public section

namespace Shade
open Finset

theorem test_seed {k t d : ℕ} (hk : 2 ≤ k) (hh : t ≤ 2*k)
    (h : Test k t d) : Seed k t d := by
  rcases h with ⟨hs,rfl⟩ | hg
  · have hsub : range t ⊆ range (k+1) := range_mono hs
    obtain ⟨hu,hc,hd⟩ := block_spec (card_range (k+1)) hsub
    rw [card_range] at hc hd
    refine ⟨_,_,hu,?_,hc.le,hd,Subset.rfl,?_,?_⟩
    · exact fun _ h => (in_block h).trans (range_mono (by omega))
    · exact fun _ h hx => notMem_range_self (in_block h hx)
    · rw [hc]
      simpa [tri] using (seed_square (j:=0) (c:=0) (Nat.zero_le t) le_rfl)
  · exact seed_good hk hh hg

private theorem trivial_ground {k t n : ℕ} (hsize : t*k ≤ n) :
    CompleteOn k t n := by
  rintro d ⟨F,hf,rfl,rfl⟩
  have h := card_biUnion_le_card_mul F id k (fun x hx => (hf x hx).le)
  obtain ⟨G,hu,hb,hc,hd,_⟩ := relabel hf (show (F.biUnion id).card ≤ (range n).card
    by rw [card_range]; exact h.trans hsize)
  exact ⟨G,hu,hb,hc,hd⟩

theorem ground_upper {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hh : t ≤ 2*k) :
    CompleteOn k t (minimum k t) := by
  by_cases h1 : t=1
  · apply trivial_ground
    simp [minimum,h1]
  by_cases h2 : k=2
  · apply trivial_ground
    simp [minimum,h1,h2,Nat.mul_comm]
  intro d hd
  have he := (full_test hk ht hh).mp hd
  obtain ⟨F,A,hf,hb,hs,hdf,ha,hmiss,hsq⟩ := test_seed hk hh he
  by_cases h : 2*t ≤ k+2
  · rw [minimum,ite_eq_right h1,ite_eq_right h2,ite_eq_left h,← hdf]
    exact pair_pad hk hf hb hs h
  by_cases hlo : k ≤ 7
  · exact ground_table (by omega) (by omega) ht hh (by omega) he (.inl hlo)
  have hmin : minimum k t = k+3 := by
    have hcap : t ≤ cap3 k := by unfold cap3; split_ifs <;> omega
    simp [minimum,h1,h2,h,hcap]
  by_cases hu : k ≤ 10
  · obtain ⟨P,hp,hbp,hsp,hc,hz⟩ := short_reservoir (by omega) hu
    by_cases hpad : t ≤ P.card+A.card
    · rw [hmin, ← hdf]
      exact reserve_pad_core hk hf hb hs hp hbp hpad hz ha hmiss hsp
    · apply ground_table (by omega) hu ht hh (by omega) he
      right
      dsimp only
      exact ⟨by omega,hsq.trans (Nat.pow_le_pow_left (by omega) 2)⟩
  have hcap : 6*t ≤ k*(k+1) := by
    have := Nat.mul_le_mul_left k (show 12 ≤ k+1 by omega)
    omega
  obtain ⟨P,hp,hbp,hc,hz⟩ := reservoir hk hcap
  rw [hmin,← hdf]
  exact reserve_pad hk hf hb hs hp hbp hc hz

/-- The sharp number of labels needed for all values of the spectrum. -/
theorem minimum_ground {k t n : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hh : t ≤ 2*k) :
    CompleteOn k t n ↔ minimum k t ≤ n := by
  constructor
  · intro hc
    apply top_lower hk ht hh
    · exact hc 0 (padding hk ⟨∅, by simp [Uniform], card_empty, by simp [deficit]⟩ (Nat.zero_le _))
    intro hex
    have : 2 ≤ t := by unfold exceptional at hex; omega
    refine hc 1 ((full_test hk ht hh).mpr (.inr ?_))
    exact ⟨1,1,1,t-2,by omega,le_rfl,by omega,by omega,le_rfl,.inl rfl,rfl⟩
  · intro hn d hd
    obtain ⟨F,hf,hb,hc,he⟩ := ground_upper hk ht hh d hd
    exact ⟨F,hf,fun x hx => (hb x hx).trans (range_mono hn),hc,he⟩

/-- The two largest shadow sizes alone detect the full spectrum. -/
theorem top_two {k t n : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k) :
    CompleteOn k t n ↔ Bounded k t 0 n ∧ Bounded k t 1 n := by
  constructor
  · intro hc
    constructor
    · exact hc 0 (padding hk ⟨∅, by simp [Uniform], card_empty, by simp [deficit]⟩ (Nat.zero_le _))
    · refine hc 1 ((full_test hk (by omega) hh).mpr (.inr ?_))
      exact ⟨1,1,1,t-2,by omega,le_rfl,by omega,by omega,le_rfl,.inl rfl,rfl⟩
  · rintro ⟨h0,h1⟩
    apply (minimum_ground hk (by omega) hh).mpr
    exact top_lower hk (by omega) hh h0 (fun _ => h1)

/-- Complements of the lines on seven and nine points attain the largest
shadow, although the next size is impossible on the same ground set. -/
theorem exceptional_pairs :
    (Bounded 4 7 0 7 ∧ ¬Bounded 4 7 1 7) ∧
    (Bounded 6 12 0 9 ∧ ¬Bounded 6 12 1 9) := by
  refine ⟨⟨familyCheck_sound (ms := [120,102,30,85,45,51,75]) (by decide +kernel), ?_⟩,
    ⟨familyCheck_sound (ms := [504,438,238,350,245,365,413,371,427,219,455,63])
      (by decide +kernel), ?_⟩⟩
  · rintro ⟨F,u,b,s,d⟩
    exact triple_not_one (by decide) u b (by rw [s]) (by decide) d
  · rintro ⟨F,u,b,s,d⟩
    exact triple_not_one (by decide) u b (by rw [s]) (by decide) d

end Shade
