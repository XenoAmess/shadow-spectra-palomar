module

public import Shadow.Basic

@[expose] public section

namespace Shade
open Finset

/- For each small t, set a = ⌈t/2⌉ + 1.  The row stores enough unused
   places s that the triangular intervals up to (but excluding) j=t-a-s
   are full.  Only the initial part of the last interval is needed. -/

private def slack (t : ℕ) : ℕ :=
  if t < 18 then 0 else if t < 28 then 1 else if t < 40 then 2 else
  if t < 54 then 3 else if t < 70 then 4 else if t < 88 then 5 else
  if t < 108 then 6 else 7

private def cap (a j s : ℕ) := tri a + tri j + (if j ≤ tri (s+3) then j+1 else tri (s+3))

private def checkRow (t : ℕ) : Bool :=
  let a := (t+1)/2+1
  let s := slack t
  let j := t-a-s
  let u := cap a j s
  decide (1 ≤ j ∧ j ≤ a ∧ a+j+s = t ∧ j ≤ tri (s+4)+1) &&
    ((List.range ((t-1)/3-1)).all fun i =>
      let m := i+2
      decide (tri m + (t-m) + (t-m)^2/4 < u ∨
              t * L m * tri t < 2*u^2 + (L m + 1 - m)*t*u))

set_option maxHeartbeats 3000000 in
private theorem check_table : (List.range 121).all (fun i => checkRow (i+7)) = true := by
  decide +kernel

private theorem tri_inc {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private theorem tri_next (n : ℕ) : tri (n+1) = tri n + n := by
  unfold tri
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [show (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) by ring]
    omega

private theorem split_tri (d : ℕ) : ∃ x y : ℕ, 1 ≤ x ∧ y < x ∧ d = tri x + y := by
  induction d with
  | zero => exact ⟨1, 0, by decide, by decide, rfl⟩
  | succ d ih =>
    obtain ⟨x,y,hx,hy,hd⟩ := ih
    by_cases h : y+1 < x
    · exact ⟨x,y+1,hx,h,by omega⟩
    · exact ⟨x+1,0,by omega,by omega,by rw [tri_next]; omega⟩

private theorem double_tri (n : ℕ) : 2*n ≤ tri n + 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · rw [tri_next (n+2)]; change 2*(n+2) ≤ tri (n+2)+3 at ih; omega

private theorem greedy {k t d : ℕ} (ht : 7 ≤ t) (hhi : t ≤ 2*k)
    (hd : d < tri ((t+1)/2+1)) : Good k t d := by
  obtain ⟨x,y,hx,hy,hxy⟩ := split_tri d
  have ha : x < (t+1)/2+1 := by
    by_contra! h
    have := tri_inc h
    omega
  obtain ⟨j,c,hj,hc,hjc⟩ := split_tri y
  have := double_tri j
  let r := t-x-j
  have hr : x+j+r = t := by dsimp [r]; omega
  have h3 := double_tri (r+3)
  exact ⟨x,j,c,r,hj,by omega,by omega,hr,by omega,Or.inr (Or.inl (by omega)),by omega⟩

private theorem cover {k t d a j s : ℕ} (ha : a ≤ k+1) (hj : 1 ≤ j) (hja : j ≤ a)
    (he : a+j+s = t) (hs : j ≤ tri (s+4)+1)
    (hlo : tri a ≤ d) (hd : d < cap a j s) : Good k t d := by
  by_cases h : tri a + tri j ≤ d
  · let c := d - (tri a + tri j)
    have ec : d = tri a + tri j + c := by dsimp [c]; omega
    unfold cap at hd
    split at hd
    · exact ⟨a,j,c,s,hj,hja,ha,he,by omega,by omega,ec⟩
    · exact ⟨a,j,c,s,hj,hja,ha,he,by omega,Or.inr (Or.inl (by omega)),ec⟩
  · obtain ⟨i,c,hi,hc,eq⟩ := split_tri (d-tri a)
    have hij : i < j := by
      by_contra! h'
      have := tri_inc h'
      omega
    let r := t-a-i
    have hr : a+i+r = t := by dsimp [r]; omega
    have := tri_inc (show s+4 ≤ r+3 by omega)
    exact ⟨a,i,c,r,hi,by omega,ha,hr,by omega,Or.inr (Or.inl (by omega)),by omega⟩

theorem small_table {k t m d : ℕ} (hhi : t ≤ 2*k) (hm2 : 2 ≤ m) (hm : 3*m < t)
    (hw : 2*d^2 + (L m + 1 - m)*t*d ≤ t * L m * tri t)
    (hb : d ≤ tri m + (t-m) + (t-m)^2 / 4) (ht : t < 128) : Good k t d := by
  have hrow := List.all_eq_true.mp check_table (t-7) (List.mem_range.mpr (by omega))
  rw [show t - 7 + 7 = t by omega] at hrow
  let a := (t+1)/2+1
  let s := slack t
  let j := t-a-s
  let u := cap a j s
  obtain ⟨hc,hm'⟩ := Bool.and_eq_true_iff.mp hrow
  obtain ⟨hj,hja,he,hs⟩ : 1 ≤ j ∧ j ≤ a ∧ a+j+s = t ∧ j ≤ tri (s+4)+1 :=
    of_decide_eq_true hc
  have htst := List.all_eq_true.mp hm' (m-2) (List.mem_range.mpr (by omega))
  dsimp only at htst
  rw [show m - 2 + 2 = m by omega] at htst
  have hd : d < u := by
    rcases of_decide_eq_true htst with h|h
    · exact lt_of_le_of_lt hb h
    · by_contra! hdu
      have h1 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdu 2)
      have h2 := Nat.mul_le_mul_left ((L m + 1 - m)*t) hdu
      exact (not_lt_of_ge (le_trans (Nat.add_le_add h1 h2) hw)) h
  by_cases hg : d < tri a
  · exact greedy (by omega) hhi hg
  · exact cover (by dsimp [a]; omega) hj hja he hs (by omega) hd

end Shade
