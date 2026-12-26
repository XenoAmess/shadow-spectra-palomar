module

public import Shadow.Construct
public import Shadow.Padding

@[expose] public section

namespace Shade
open Finset

private theorem split_rem (c : ℕ) : ∃ i x : ℕ, x ≤ i ∧ i ≤ c ∧ c = tri (i+1) + x := by
  induction c with
  | zero => exact ⟨0, 0, le_rfl, le_rfl, rfl⟩
  | succ c ih =>
    obtain ⟨i, x, hx, hi, hc⟩ := ih
    by_cases he : x = i
    · refine ⟨i+1, 0, Nat.zero_le _, by omega, ?_⟩
      rw [tri_step (i+1)]
      omega
    · exact ⟨i, x+1, by omega, by omega, by omega⟩

private theorem choose_first {k i a y : ℕ} {X C : Finset ℕ} {p w : ℕ}
    (hx : X.card = k) (hp : p ∉ X) (hw : w ∈ X)
    (hc : C ⊆ X.erase w) (hci : C.card = i)
    (ha : a ≤ k+1) (hy : y ≤ i) (hya : y + 1 ≤ a)
    (hylo : a ≤ k → a + i ≤ k + y) (hforce : k < a → y = i) :
    ∃ A ⊆ insert p X, p ∈ A ∧ A.card = a ∧
      (if w ∈ A then C.card else (A ∩ C).card) = y := by
  by_cases h : k < a
  · refine ⟨insert p X, Subset.rfl, mem_insert_self _ _, ?_, ?_⟩
    · rw [card_insert_of_notMem hp]
      omega
    · rw [ite_eq_left (mem_insert_of_mem hw), hci, hforce h]
  have hcX := card_erase_of_mem hw
  obtain ⟨D, hD, hd, hdC⟩ := pick_inter (a := a-1) (y := y) hc (by omega) (by omega)
    (by have := hylo (by omega); omega)
  have hsub := hD.trans (erase_subset w X)
  have hwD : w ∉ insert p D := by
    intro hm
    rcases mem_insert.mp hm with hwp | hm'
    · exact hp (hwp ▸ hw)
    · exact (mem_erase.mp (hD hm')).1 rfl
  refine ⟨insert p D, insert_subset_insert p hsub, mem_insert_self _ _, ?_, ?_⟩
  · rw [card_insert_of_notMem (fun hpd => hp (hsub hpd))]
    omega
  · have hpC : p ∉ C := fun hpc => hp (erase_subset w X (hc hpc))
    have eq : insert p D ∩ C = D ∩ C := by
      ext z
      simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hz, hzc⟩ => ⟨hz.resolve_left (fun hzp => hpC (hzp ▸ hzc)), hzc⟩,
        fun ⟨hz, hzc⟩ => ⟨Or.inr hz, hzc⟩⟩
    rw [ite_eq_right hwD, eq, hdC]

private theorem distribute {k a j i x : ℕ} (hja : j ≤ a)
    (hx : x ≤ i) (hfit : min a k + j + i ≤ 2*k + x) :
    ∃ y z : ℕ, y ≤ i ∧ z ≤ i ∧ y+z = i+x ∧
      (a ≤ k → a+i ≤ k+y) ∧ (k < a → y = i) ∧ j+i ≤ k+z := by
  by_cases h : k < a
  · exact ⟨i, x, le_rfl, hx, rfl, by omega, fun _ => rfl, by omega⟩
  by_cases h' : a+i ≤ k+x
  · exact ⟨x, i, hx, le_rfl, Nat.add_comm _ _, fun _ => h', by omega, by omega⟩
  · exact ⟨a+i-k, k+x-a, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem realize_three {k t a j c i x : ℕ} (hk : 2 ≤ k)
    (hja : j ≤ a) (ha : a ≤ k+1) (hcj : c < j)
    (hx : x ≤ i) (hic : i ≤ c) (hcx : c = tri (i+1) + x)
    (hsize : a + j + i ≤ t + 1) (hfit : min a k + j + i ≤ 2*k + x) :
    Seed k t (tri a + tri j + c) := by
  obtain ⟨y, z, hy, hz, hyz, hylo, hforce, hzlo⟩ :=
    distribute hja hx hfit
  let X := range k
  have hX : X.card = k := card_range k
  have hp : k ∉ X := by simp [X]
  have hq : k+1 ∉ X := by simp [X]
  have hw : 0 ∈ X := mem_range.mpr (by omega)
  have hXw := card_erase_of_mem hw
  obtain ⟨C, hC, hci⟩ := exists_subset_card_eq (show i ≤ (X.erase 0).card by omega)
  obtain ⟨A, hA, hpa, hca, hAC⟩ :=
    choose_first hX hp hw hC hci ha hy (by omega) hylo hforce
  obtain ⟨B, hB, hcb, hBC⟩ := pick_inter (a := j-1) (y := z) hC (by omega)
    (by omega) (by omega)
  obtain ⟨hu,hm,h3⟩ := three_blocks_spec hX hp hq (by omega) hw hA hpa hB hC
  rw [hAC, hBC, hca, hcb, hci, show j-1+1 = j by omega] at h3
  have hsum : tri a + tri j + tri i + y + z = tri a + tri j + c := by
    rw [tri_step i] at hcx
    omega
  rw [hsum] at h3
  have hl : insert k X ⊆ range (k+1) := by rw [range_add_one]
  have hr : insert (k+1) X ⊆ range (k+2) :=
    insert_subset (mem_range.mpr (by omega)) (range_mono (by omega))
  have hw' : insert (k+1) (insert k (X.erase 0)) ⊆ range (k+2) :=
    insert_subset (mem_range.mpr (by omega))
      ((insert_subset_insert k (erase_subset _ _)).trans (hl.trans (range_mono (by omega))))
  refine ⟨_,block (insert k X) A,hu,?_,?_,h3,subset_union_left.trans subset_union_left,?_,?_⟩
  · intro u h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact (in_block h).trans (hl.trans (range_mono (by omega)))
      · exact (in_block h).trans hr
    · exact (in_block h).trans hw'
  · omega
  · exact fun _ h hm => notMem_range_self (hl (in_block h hm))
  · rw [(block_spec (show (insert k X).card = k+1 by rw [card_insert_of_notMem hp,hX]) hA).2.1,hca]
    exact seed_square hja hcj.le

/-- The arithmetic test gives a concrete witness. At the endpoint `t = 2*k`,
changing the two largest parameters by one may be necessary to fit the third block. -/
theorem seed_good {k t d : ℕ} (hk : 2 ≤ k) (hhi : t ≤ 2*k)
    (h : Good k t d) : Seed k t d := by
  obtain ⟨a, j, c, s, hj, hja, ha, ht, hc, hway, rfl⟩ := h
  by_cases htwo : c = j ∨ a + j ≤ k + c
  · exact two_seed hk hhi hj hja ha (by omega) hc htwo
  have hcj : c < j := by omega
  have hcs : c < tri (s+3) := by omega
  obtain ⟨i, x, hx, hic, hcx⟩ := split_rem c
  have mono : Monotone tri := monotone_nat_of_le_succ fun n => by rw [tri_step]; omega
  have hi : i ≤ s+1 := by
    by_contra hneg
    have := mono (show s+3 ≤ i+1 by omega)
    omega

  by_cases hfit : min a k + j + i ≤ 2*k + x
  · exact realize_three hk hja ha hcj hx hic hcx (by omega) hfit
  -- Here t = 2*k, i = s+1, x = 0, and a ≤ k. Keep a+j fixed and
  -- lower the triangular remainder strictly, so that the third block shrinks.
  let c' := c + j - (a + 1)
  have hlt : c' < c := by dsimp [c']; omega
  have he : tri a + tri j + c = tri (a+1) + tri (j-1) + c' := by
    have hj' := tri_step (j-1)
    rw [show j-1+1 = j by omega] at hj'
    rw [tri_step a]
    dsimp [c']
    omega
  obtain ⟨i', x', hx', hic', hcx'⟩ := split_rem c'
  have hii : i' < i := by
    by_contra hneg
    have := mono (show i+1 ≤ i'+1 by omega)
    omega
  rw [he]
  exact realize_three hk (by omega) (by omega) (by omega) hx' hic' hcx' (by omega) (by omega)

theorem sufficient {k t d : ℕ} (hk : 2 ≤ k) (hhi : t ≤ 2*k)
    (h : Good k t d) : Realized k t d :=
  (seed_good hk hhi h).realized hk

end Shade
