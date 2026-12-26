module

public import Shadow.Blocks

@[expose] public section

namespace Shade

/-- The two triangular summands with their size constraints, before imposing
the extra condition on the crossing term. -/
def Raw (k t d : ℕ) : Prop :=
  ∃ a j c s : ℕ, 1 ≤ j ∧ j ≤ a ∧ a ≤ k+1 ∧ a+j+s = t ∧ c ≤ j ∧
    d = tri a + tri j + c

private theorem four_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

/-- Transfer excess in the second parameter to the first, one unit at a time. -/
private theorem four_transfer {a b x y : ℕ}
    (hxy : y ≤ x) (hxa : x ≤ a) (hs : x+y ≤ a+b) :
    tri x + tri (y+1) ≤ tri a + tri (b+1) := by
  induction y generalizing x with
  | zero => exact Nat.add_le_add (four_mono hxa) (four_mono (by omega))
  | succ y ih =>
    by_cases h : y+1 ≤ b
    · exact Nat.add_le_add (four_mono hxa) (four_mono (by omega))
    have hh := ih (x := x+1) (by omega) (by omega) (by omega)
    rw [tri_step x] at hh
    rw [tri_step (y+1)]
    omega

private theorem four_split {r b : ℕ} (hr : r < tri b) :
    ∃ j c : ℕ, 1 ≤ j ∧ j < b ∧ c < j ∧ r = tri j + c := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ b ih =>
    by_cases h : r < tri b
    · obtain ⟨j, c, hj, hjb, hc, he⟩ := ih h
      exact ⟨j, c, hj, by omega, hc, he⟩
    rw [tri_step] at hr
    exact ⟨b, r - tri b, by omega, by omega, by omega, by omega⟩

/-- An inadmissible term with enough remainder to increase a has an
admissible representation with first parameter a+1. -/
private theorem four_shift {a b k : ℕ} (hb : 4 ≤ b) (hba : b ≤ a)
    (ht : a+b = k+4) (hr : a ≤ tri b + 3) :
    Good k (k+4) (tri a + tri b + 3) := by
  obtain ⟨j, c, hj, hjb, hc, he⟩ := four_split (r := tri b + 3 - a) (b := b) (by omega)
  let s := b - (j+1)
  have hs : a+1+j+s = k+4 := by dsimp [s]; omega
  refine ⟨a+1, j, c, s, hj, by omega, by omega, hs, by omega, ?_, ?_⟩
  · by_cases h : j+1 = b
    · rw [← h, tri_step] at he
      have hlo := four_mono (show 3 ≤ s+3 by omega)
      have : tri 3 = 3 := rfl
      exact Or.inr (Or.inl (by omega))
    have hlo := four_mono (show 3 ≤ s+3 by omega)
    have : tri 3 = 3 := rfl
    omega
  · rw [tri_step a]
    omega

private theorem four_bound {b : ℕ} (hb : 4 ≤ b) : 2*b ≤ tri b + 3 := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih => rw [tri_step]; omega

/-- Exactly the missing raw deficits when the excess is four. -/
theorem four_all {k d : ℕ} :
    (Raw k (k+4) d ∧ ¬Good k (k+4) d) ↔
    ∃ b : ℕ, 4 ≤ b ∧ tri (b+1) ≤ k ∧ d = tri (k+4-b) + tri b + 3 := by
  constructor
  · rintro ⟨⟨a, b, c, s, hb, hba, hak, ht, hc, rfl⟩, hn⟩
    have hbad : ¬(c = b ∨ c < tri (s+3) ∨ a+b ≤ k+c) :=
      fun h => hn ⟨a, b, c, s, hb, hba, hak, ht, hc, h, rfl⟩
    have hlo := four_mono (show 3 ≤ s+3 by omega)
    have : tri 3 = 3 := rfl
    obtain rfl : c = 3 := by omega
    have ht' : a+b = k+4 := by omega
    have hb' : 4 ≤ b := by omega
    have hsmall : tri b + 3 < a := by
      by_contra! h
      exact hn (four_shift hb' hba ht' h)
    exact ⟨b, hb', by rw [tri_step]; omega, by rw [show k+4-b = a by omega]⟩
  · rintro ⟨b, hb, hk', rfl⟩
    rw [tri_step] at hk'
    let a := k+4-b
    have hba := four_bound hb
    have ht : a+b = k+4 := by dsimp [a]; omega
    have ha : tri b + 3 < a := by omega
    refine ⟨⟨a, b, 3, 0, by omega, by omega, by omega, by omega, by omega, rfl⟩, ?_⟩
    rintro ⟨x, y, c, s, hy, hyx, hxk, hsum, hc, hgood, he⟩
    change tri a + tri b + 3 = tri x + tri y + c at he
    rcases lt_trichotomy x a with h | h | h
    · have hu := four_transfer (a := a-1) (b := b+1) hyx (by omega) (by omega)
      have hu' := tri_step (a-1)
      rw [show a-1+1 = a by omega] at hu'
      rw [tri_step (b+1), tri_step b, tri_step y] at hu
      omega
    · subst x
      have hyb : y = b := by
        by_contra h
        have hh := four_mono (show y+1 ≤ b by omega)
        rw [tri_step] at hh
        omega
      subst y
      obtain rfl : s = 0 := by omega
      have : tri (0+3) = 3 := rfl
      omega
    · have hh := four_mono (show a+1 ≤ x by omega)
      rw [tri_step] at hh
      omega

/-- Specialize to the excess-four column inside the theorem's range. -/
theorem four {k d : ℕ} (_hk : 4 ≤ k) :
    (Raw k (k+4) d ∧ ¬Good k (k+4) d) ↔
    ∃ b : ℕ, 4 ≤ b ∧ tri (b+1) ≤ k ∧ d = tri (k+4-b) + tri b + 3 :=
  four_all

/-- The listed gaps are strictly decreasing with their index. -/
theorem four_strict {k b y : ℕ} (hb : 4 ≤ b) (hby : b < y)
    (hy : tri (y+1) ≤ k) :
    tri (k+4-y) + tri y + 3 < tri (k+4-b) + tri b + 3 := by
  have hbk := (four_mono (show b+1 ≤ y+1 by omega)).trans hy
  rw [tri_step] at hbk hy
  have hb' := four_bound hb
  have hy' := four_bound (show 4 ≤ y by omega)
  let a := k+4-b
  have ha : a+b = k+4 := by dsimp [a]; omega
  have hu := four_transfer (a := a-1) (b := b+1) (x := k+4-y) (y := y)
    (by omega) (by omega) (by omega)
  have hu' := tri_step (a-1)
  rw [show a-1+1 = a by omega] at hu'
  rw [tri_step (b+1), tri_step b, tri_step y] at hu
  change tri (k+4-y) + tri y + 3 < tri a + tri b + 3
  omega

end Shade
