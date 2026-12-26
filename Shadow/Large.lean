module

public import Shadow.Basic

@[expose] public section

namespace Shade
open Finset

private theorem tri_succ_large (n : ℕ) : tri (n+1) = tri n + n := by
  unfold tri
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [show (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) by ring]
    omega

private theorem bracket {b q : ℕ} (hq : q < tri (b+1)) :
    ∃ j c : ℕ, j ≤ b ∧ c < j ∧ q = tri j + c := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero q hq)
  | succ b ih =>
    by_cases h : q < tri (b+1)
    · obtain ⟨j,c,hj,hc,he⟩ := ih h
      exact ⟨j,c,by omega,hc,he⟩
    · rw [tri_succ_large] at hq
      exact ⟨b+1,q-tri (b+1),le_rfl,by omega,by omega⟩

private theorem quad_large {m x y : ℕ} (hm : 2 ≤ m) (hx : 1 ≤ x) (hy : y ≤ m)
    (hyx : y ≤ 2*x) : m^2+m+y^2+3*y+2 ≤ (m+x+1)*(m+x+2) := by
  have h1 := Nat.mul_le_mul_left y (show y ≤ 2*x by omega)
  have h2 := Nat.mul_le_mul_right (2*x) hy
  have h3 := Nat.mul_le_mul_left (x-2) (show 1 ≤ x by omega)
  have h4 : 3*x ≤ x^2+2 := by
    by_cases he : x = 1
    · subst x; decide
    have hh : (x-2)+2 = x := by omega
    nlinarith only [h3,hh,congrArg (fun z : ℕ => z*x) hh]
  nlinarith only [h1,h2,h4,hyx,hm]

/-- After interchanging the first two parameters, the first need only fit into
a support of size k+1. This bound holds even at small uniformities. -/
private theorem residual_cap {m b k : ℕ} (hm : 2 ≤ m) (hk : k < b)
    (h1 : b ≤ 2*m) (h2 : m+b ≤ 2*k) :
    H b m + b < tri (k+1+1) := by
  let x := k-m
  let y := b-m
  have hx : 1 ≤ x := by unfold x; omega
  have hy : y ≤ m := by unfold y; omega
  have hyx : y ≤ 2*x := by unfold y x; omega
  have hb : m+y = b := by unfold y; omega
  have hkx : m+x = k := by unfold x; omega
  have hq := quad_large hm hx hy hyx
  rw [hkx] at hq
  have h3 : m*(m-1)+m = m^2 := by
    rw [← Nat.mul_succ, show (m-1).succ = m by omega, pow_two]
  have h4 : (y+1)*y = y^2+y := by ring
  unfold H tri
  simp only [Nat.add_sub_cancel]
  change m*(m-1)/2 + (y+1)*y/2 + b < (k+1+1)*(k+1)/2
  rw [Nat.mul_comm (k+1+1), show k+1+1 = k+2 by omega]
  omega

/-- The maximum-block case, with the second block forced whenever the
remainder cannot be supplied by a third support. -/
theorem large_good {k t m q : ℕ} (hlo : m < t) (hhi : t ≤ 2*k)
    (hm2 : 2 ≤ m) (hm : t ≤ 3*m) (hmk : m ≤ k+1)
    (hq : q ≤ tri (t-m+1))
    (hqb : t-m > k → q ≤ H (t-m) m + (t-m))
    (heq : q = tri (t-m+1) → t-m ≤ m)
    (hforce : ∀ j c s : ℕ, j+s = t-m → c < j → q = tri j+c → tri (s+3) ≤ c →
      j ≤ m ∧ m+j ≤ k+c) : Good k t (tri m + q) := by
  rcases hq.eq_or_lt with he | ht
  · have hb := heq he
    refine ⟨m,t-m,t-m,0,by omega,hb,hmk,by omega,le_rfl,.inl rfl,?_⟩
    rw [he, tri_succ_large (t-m)]
    omega
  obtain ⟨j,c,hj,hc,hdec⟩ := bracket ht
  let s := t-m-j
  have hs : j+s = t-m := by unfold s; omega
  by_cases forced : tri (s+3) ≤ c
  · obtain ⟨hj',hfit⟩ := hforce j c s hs hc hdec forced
    exact ⟨m,j,c,s,by omega,hj',hmk,by omega,hc.le,.inr (.inr hfit),by omega⟩
  have cheap : c < tri (s+3) := by omega
  by_cases hsmall : j ≤ m
  · exact ⟨m,j,c,s,by omega,hsmall,hmk,by omega,hc.le,.inr (.inl cheap),by omega⟩
  have hcap : j ≤ k+1 := by
    by_contra hlarge
    have hb : k < t-m := by omega
    have hbound := (hqb hb).trans_lt (residual_cap hm2 hb (by omega) (by omega))
    have hjk : k+1+1 ≤ j := by omega
    have hle : tri (k+1+1) ≤ tri j :=
      Nat.div_le_div_right (Nat.mul_le_mul hjk (Nat.sub_le_sub_right hjk 1))
    omega
  by_cases hswap : c ≤ m
  · exact ⟨j,m,c,s,hm2.trans' (by decide),by omega,hcap,by omega,hswap,
      .inr (.inl cheap),by omega⟩
  have hpos : 1 ≤ s := by
    by_contra hzero
    rw [show s = 0 by omega] at cheap
    have h3 : tri (0+3) = 3 := rfl
    omega
  have hrest : c-m < tri (s-1+3) := by
    rw [show s-1+3 = s+2 by omega]
    rw [show s+3 = s+2+1 by omega, tri_succ_large (s+2)] at cheap
    omega
  refine ⟨j,m+1,c-m,s-1,by omega,by omega,hcap,by omega,by omega,.inr (.inl hrest),?_⟩
  rw [tri_succ_large m]
  omega

end Shade
