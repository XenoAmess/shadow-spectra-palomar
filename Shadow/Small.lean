module

public import Shadow.Basic

@[expose] public section

namespace Shade
open Finset

private theorem step (n : ℕ) : tri (n+1) = tri n + n := by
  unfold tri
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [show (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) by ring]
    omega

private theorem twice (n : ℕ) : 2 * tri n + n = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step]; nlinarith

private theorem decomp (d : ℕ) : ∃ j c, 1 ≤ j ∧ c < j ∧ d = tri j + c := by
  induction d with
  | zero => exact ⟨1, 0, by decide, by decide, rfl⟩
  | succ d ih =>
    obtain ⟨j,c,hj,hc,hd⟩ := ih
    by_cases h : c+1 < j
    · exact ⟨j,c+1,hj,h,by omega⟩
    · exact ⟨j+1,0,by omega,by omega,by rw [step]; omega⟩

private theorem up {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private theorem trile {j : ℕ} (hj : 1 ≤ j) : j ≤ tri j + 1 := by
  rcases eq_or_lt_of_le hj with he | hg
  · omega
  nlinarith [twice j]

theorem low_good {k t d : ℕ} (hhi : t ≤ 2*k) (hd : d < tri ((t+1)/2)) :
    Good k t d := by
  obtain ⟨a,b,ha,hb,he⟩ := decomp d
  have hA : a < (t+1)/2 := by
    by_contra! hh
    have := up hh
    omega
  obtain ⟨j,c,hj,hc,hf⟩ := decomp b
  have hja : j ≤ a := by have := trile hj; omega
  let s := t - a - j
  have hs : a+j+s = t := by dsimp [s]; omega
  refine ⟨a,j,c,s,hj,hja,by omega,hs,by omega,Or.inr (Or.inl ?_),by omega⟩
  have hi : s+3 ≤ tri (s+3) := by nlinarith [twice (s+3)]
  have hb' : 2*j ≤ tri j + 4 := by
    nlinarith [twice j, sq_nonneg (2*(j:ℤ)-5)]
  omega

private theorem walk_limit {t m d : ℕ} (ht : 128 ≤ t) (hm : 6*m ≤ t)
    (hw : 2*d^2 + (L m + 1 - m)*t*d ≤ t * L m * tri t) :
    200*d ≤ 41*t^2 := by
  have hl : 6*L m ≤ t := by unfold L; omega
  have hb : 2*d^2 ≤ t * L m * tri t := by omega
  have hd : 24*d^2 ≤ (t^2)^2 := by
    have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left t hl)
      (show 2*tri t ≤ t^2 by have := twice t; omega)
    linarith only [h₁,hb]
  by_contra! h
  have := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
  linarith only [hd, this, Nat.zero_le ((t^2)^2)]

private theorem block_limit {t m d : ℕ} (ht : 128 ≤ t) (hm : 3*m < t)
    (hmt : t ≤ 6*m) (hb : d ≤ tri m + (t-m) + (t-m)^2 / 4) :
    200*d ≤ 41*t^2 := by
  let b := t-m
  have he : b+m = t := by dsimp [b]; omega
  have hb' : 4*d ≤ 4*tri m + 4*b + b^2 := by dsimp [b]; omega
  have h16 : 16*d ≤ 3*t^2 + 16*t := by
    rw [← he] at hm hmt ⊢
    have h₁ : 2*m ≤ b := by omega
    have h₂ : b ≤ 5*m := by omega
    nlinarith only [hb', twice m, Nat.zero_le m, h₁, h₂]
  nlinarith only [ht,h16]

private theorem next_bound {t a j : ℕ} (ht : 128 ≤ t) (ha : t ≤ 2*a)
    (hd : 200*(tri a + tri j) ≤ 41*t^2) :
    12*j < 5*t := by
  by_contra! h
  have h₁ : t^2 ≤ 8*tri a + 2*t := by
    nlinarith only [twice a, ha, ht]
  have h₂ : 25*t^2 ≤ 288*tri j + 60*t := by
    nlinarith only [twice j, h, ht]
  nlinarith only [h₁, h₂, hd, ht]

theorem small_good {k t m d : ℕ} (hhi : t ≤ 2*k) (_hm2 : 2 ≤ m)
    (hm : 3*m < t) (hw : 2*d^2 + (L m + 1 - m)*t*d ≤ t * L m * tri t)
    (hb : d ≤ tri m + (t-m) + (t-m)^2 / 4) (ht : 128 ≤ t) :
    Good k t d := by
  have hd : 200*d ≤ 41*t^2 := by
    rcases le_total (6*m) t with hl | hr
    · exact walk_limit ht hl hw
    · exact block_limit ht hm hr hb
  let a := (t+1)/2
  rcases lt_or_ge d (tri a) with h | h
  · exact low_good hhi h
  obtain ⟨j,c,hj,hc,he⟩ := decomp (d-tri a)
  have ha : t ≤ 2*a ∧ 2*a ≤ t+1 := by dsimp [a]; omega
  have hJ := next_bound (a := a) (j := j) ht ha.1 (by omega)
  let s := t-a-j
  have hs : a+j+s=t := by dsimp [s]; omega
  refine ⟨a,j,c,s,hj,by omega,by omega,hs,by omega,Or.inr (Or.inl ?_),by omega⟩
  have hs' : 10 ≤ s := by omega
  have hgap : 5*(s+1) ≤ tri (s+3) := by nlinarith only [twice (s+3), hs']
  omega

end Shade
