module

public import Shadow

@[expose] public section

/-!
# Direct checks for the manuscript
Place this file next to Shadow.lean in the extracted archive. After
building Shadow, run lake env lean Coverage.lean in that directory.
Several private proof steps are repeated to give separate statements
with the exact quantifiers used in the text.
-/
namespace Shade
open Finset

private theorem rigid_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [tri_step]; exact Nat.le_add_right_of_le ih

private theorem rigid_end {k v : ℕ} {R : Family} (hr : Uniform k R) (hv : MaxBlock k R v)
    (hd : tri R.card ≤ deficit k R) : R.card ≤ v := by
  by_contra! h
  by_cases h1 : R.card ≤ 1
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨y, hy⟩ := x.exists_notMem
    have hp : 0 < (part R (insert y x)).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, subset_insert _ _⟩⟩
    have := hv.2 (insert y x) (by rw [card_insert_of_notMem hy, hr x hx])
    omega
  have hstep : tri R.card = tri (R.card - 1) + (R.card - 1) := by
    have := tri_step (R.card - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ R.card)] at this
  by_cases h2 : R.card = 2
  · have := max_one hr hv (by omega)
    omega
  have hc := support_bound (a := R.card - 1) hr hv (by omega) (by omega) (by omega)
  rw [H, show R.card - (R.card - 1) + 1 = 2 by omega, show tri 2 = 1 by rfl] at hc
  omega

-- A triangular remainder above the threshold pins down the second block.
private theorem rigid_size {k v j c s q : ℕ} {R : Family} (hr : Uniform k R)
    (hv : MaxBlock k R v) (hb : j+s = R.card) (hlo : tri v ≤ q)
    (hhi : q ≤ deficit k R + R.card) (hc : c < j) (hq : q = tri j+c)
    (hcut : tri (s+3) ≤ c) : v = j := by
  have ht : tri (s+3) = tri (s+2) + (s+2) := tri_step (s+2)
  apply le_antisymm
  · by_contra! h
    have he := rigid_mono (show j+1 ≤ v by omega)
    rw [tri_step] at he
    omega
  · by_contra! h
    have hc' := support_bound (a := j - 1) hr hv (by omega) (by omega) (by omega)
    rw [H, show R.card - (j - 1) + 1 = s+2 by omega] at hc'
    have hs := tri_step (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hs
    omega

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

theorem next_bound {t a j : ℕ} (ht : 128 ≤ t) (ha : t ≤ 2*a)
    (hd : 200*(tri a + tri j) ≤ 41*t^2) :
    12*j < 5*t := by
  by_contra! h
  have h₁ : t^2 ≤ 8*tri a + 2*t := by
    nlinarith only [twice a, ha, ht]
  have h₂ : 25*t^2 ≤ 288*tri j + 60*t := by
    nlinarith only [twice j, h, ht]
  nlinarith only [h₁, h₂, hd, ht]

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

theorem greedy {k t d : ℕ} (ht : 7 ≤ t) (hhi : t ≤ 2*k)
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

theorem earlier_range {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hu : t ≤ k+1) :
    Realized k t d ↔ ∃ a j c : ℕ, j ≤ a ∧ c ≤ j ∧ 1 ≤ a+j ∧ a+j ≤ t ∧
      d = tri a + tri j + c := by
  rw [full_test hk ht (by omega)]
  constructor
  · rintro (⟨_,rfl⟩ | ⟨a,j,c,s,h1,h2,_,hs,h3,_,rfl⟩)
    · exact ⟨t,0,0,by omega,by omega,by omega,by omega,rfl⟩
    · exact ⟨a,j,c,h2,h3,by omega,by omega,rfl⟩
  · rintro ⟨a,j,c,h1,h2,h3,h4,rfl⟩
    by_cases hj : j = 0
    · subst j
      obtain rfl : c = 0 := by omega
      by_cases ha : a = t
      · exact .inl ⟨hu, by rw [ha]; rfl⟩
      exact .inr ⟨a,1,0,t-a-1,le_rfl,by omega,by omega,by omega,by omega,
        .inr (.inl (lt_of_lt_of_le (show 0 < tri 3 by decide) (tri_inc (by omega)))),rfl⟩
    right
    have h5 := tri_inc (show 3 ≤ t-a-j+3 by omega)
    change 3 ≤ tri (t-a-j+3) at h5
    exact ⟨a,j,c,t-a-j,by omega,h1,by omega,by omega,h2,by omega,rfl⟩

theorem H_equal (t : ℕ) : H t ((t+1)/2) = t^2/4 := by
  let a := (t+1)/2
  let b := t-a+1
  have ht : a+b=t+1 := by unfold b a; omega
  have ha : a=b ∨ a+1=b := by unfold b a; omega
  change tri a + tri b = t^2/4
  have h : 4*(tri a+tri b) ≤ t^2 ∧ t^2 ≤ 4*(tri a+tri b)+1 := by
    rcases ha with h|h <;> constructor <;>
      nlinarith [ht,twice a,twice b,congrArg (fun z : ℕ => z^2) ht,h]
  omega

theorem H_difference {t u : ℕ} (h : u < t) :
    H t (u+1) + t = H t u + 2*u := by
  unfold H
  rw [tri_step u,tri_step (t-u),show t-(u+1)+1=t-u by omega]
  omega

/-- Lemma 5 with the actual maximum occupancy of the remainder. -/
theorem lemma_five {k m v j c s : ℕ} {F : Family} {U : Finset ℕ}
    (hk : 2 ≤ k) (hf : Uniform k F) (hm : MaxBlock k F m)
    (hu : U.card = k+1) (ha : (part F U).card = m)
    (hv : MaxBlock k (F \ part F U) v) (hb : j+s = F.card-m)
    (hc : c < j) (hq : deficit k F - tri m = tri j+c) (hcut : tri (s+3) ≤ c) :
    v=j ∧ m+j ≤ k+c := by
  obtain ⟨hr,hrc,hd,hcr⟩ := split_part hf hu ha
  obtain ⟨V,hV,hv'⟩ := hv.1
  have h := (split_part hr hV hv').2.2.1
  exact ⟨rigid_size hr hv (hb.trans hrc.symm) (by omega) (by omega) hc hq hcut,
    ((rigid hk hf hm hu ha).2 j c s hb hc hq hcut).2⟩

theorem full_remainder {k m v : ℕ} {F : Family} {U : Finset ℕ}
    (hf : Uniform k F) (hu : U.card = k+1) (ha : (part F U).card = m)
    (hv : MaxBlock k (F \ part F U) v)
    (h : deficit k F - tri m = tri (F.card-m+1)) :
    v = F.card-m ∧ deficit k (F \ part F U) = tri (F.card-m) := by
  obtain ⟨hr,hrc,hd,hcr⟩ := split_part hf hu ha
  have h1 := deficit_le_tri hr
  obtain ⟨V,_,hV⟩ := hv.1
  have h2 : v ≤ (F \ part F U).card := by rw [← hV]; exact card_filter_le _ _
  rw [tri_step, ← hrc] at h
  have := rigid_end hr hv (by omega)
  rw [← hrc]
  omega

theorem lemma_six {k m : ℕ} {F : Family}
    (hk : 2 ≤ k) (hf : Uniform k F) (hm : MaxBlock k F m)
    (hl : 2 ≤ m) (hu : 3*m < F.card) :
    let t := F.card
    let d := deficit k F
    2*d^2 + (L m+1-m)*t*d ≤ t*L m*tri t ∧
    d ≤ tri m + (t-m) + (t-m)^2/4 := by
  obtain ⟨N,hn,hs,hsum⟩ := stars hk hf
  refine ⟨walk hl hn (code_bound hk hf hm hl hn hs) hsum, ?_⟩
  obtain ⟨U,hU,hA⟩ := hm.1
  obtain ⟨hb,hsize,hd,hcross⟩ := split_part hf hU hA
  obtain ⟨v,hv⟩ := max_exists k (F \ part F U)
  obtain ⟨V,hV,hc⟩ := hv.1
  have hvm : v ≤ m := by
    rw [← hc]
    exact (card_le_card (filter_subset_filter _ (show F \ part F U ⊆ F from sdiff_subset))).trans
      (hm.2 V hV)
  have he := support_bound (a := (F.card-m+1)/2) hb hv (by omega) (by omega) (by omega)
  rw [hsize,H_equal] at he
  omega

theorem equation_nine {k m : ℕ} {F : Family}
    (hk : 2 ≤ k) (hf : Uniform k F) (hm : MaxBlock k F m)
    (hl : 2 ≤ m) (hu : 3*m < F.card) (ht : 128 ≤ F.card) :
    200 * deficit k F ≤ 41 * F.card^2 := by
  obtain ⟨h1,h2⟩ := lemma_six hk hf hm hl hu
  rcases le_total (6*m) F.card with h|h
  · exact walk_limit ht h h1
  · exact block_limit ht hu h h2

theorem arithmetic_count :
    ((List.range 121).map fun i => (i+7-1)/3 - 1).sum = 2501 := by
  decide +kernel

theorem displayed_gaps : ¬ShadowSize 15 19 171 ∧ ¬ShadowSize 15 19 181 := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := to_shadow.mp h
    exact example_fifteen.1.2 ((show d=114 by omega) ▸ hd)
  · intro h
    obtain ⟨d,hd,he⟩ := to_shadow.mp h
    exact example_fifteen.2.2 ((show d=104 by omega) ▸ hd)

theorem ground_example {n : ℕ} :
    (∀ s, OnLabels 10 14 s n ↔ 79 ≤ s ∧ s ≤ 140 ∧ s ≠ 86) ↔ 13 ≤ n := by
  simp only [← example_row]
  exact least_labels (by decide) (by decide) (by decide)

theorem exceptional_shadows :
    (OnLabels 4 7 28 7 ∧ ¬OnLabels 4 7 27 7) ∧
    (OnLabels 6 12 72 9 ∧ ¬OnLabels 6 12 71 9) := by
  rw [labels_deficit (show 28+0=7*4 by decide), labels_deficit (show 27+1=7*4 by decide),
      labels_deficit (show 72+0=12*6 by decide), labels_deficit (show 71+1=12*6 by decide)]
  exact exceptional_pairs

theorem large_rank_ground {k t n : ℕ} (hk : 8 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k) :
    (∀ s, OnLabels k t s n ↔ ShadowSize k t s) ↔
      (if 2*t ≤ k+2 then k+2 else k+3) ≤ n := by
  rw [least_labels (by omega) (by omega) hh]
  unfold minimum cap3
  split_ifs <;> omega

/-- Enumerate the numerical test independently of the witness file. -/
def demanded (k t : ℕ) : List ℕ :=
  let p := if k=8 then 12 else if k=9 then 13 else 17
  let a0 := if t ≤ k+1 then [tri t] else []
  let others := (List.range (k+2)).flatMap fun a =>
    (List.range (a+1)).flatMap fun j =>
      if 1 ≤ j ∧ a+j ≤ t then
        ((List.range (j+1)).filter fun c =>
          decide (c=j ∨ c < tri (t-a-j+3) ∨ a+j ≤ k+c)).map fun c => tri a+tri j+c
      else []
  if k+2 < 2*t then ((a0 ++ others).filter fun d =>
    decide (k ≤ 7 ∨ (p<t ∧ d ≤ (t-p-1)^2))).eraseDups
  else []

def rankCount (k : ℕ) : ℕ :=
  ((List.range (2*k+1)).map fun t => (demanded k t).length).sum

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem witness_counts :
    let totals := ((List.range 8).map fun i => rankCount (i+3))
    totals = [28,58,110,180,283,18,35,8] ∧ totals.sum = 720 := by
  decide +kernel

theorem demanded_spec {k t d : ℕ} :
    d ∈ demanded k t ↔
      k+2 < 2*t ∧ Test k t d ∧
        (k ≤ 7 ∨ (let p := if k=8 then 12 else if k=9 then 13 else 17
                  p<t ∧ d ≤ (t-p-1)^2)) := by
  by_cases hn : k+2 < 2*t
  · simp only [demanded, hn, ite_true, List.mem_eraseDups, List.mem_filter,
      List.mem_append, List.mem_flatMap, List.mem_range, decide_eq_true_eq, true_and]
    apply and_congr_left
    intro _
    unfold Test
    apply or_congr
    · split <;> simp_all
    constructor
    · rintro ⟨a,ha,j,hj,h⟩
      split at h
      · rename_i hjt
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
        simp only [List.mem_filter,List.mem_range,decide_eq_true_eq] at hc
        exact ⟨a,j,c,t-a-j,by omega,by omega,by omega,by omega,by omega,hc.2,rfl⟩
      · simp at h
    · rintro ⟨a,j,c,s,hj,hja,ha,hs,hc,h,rfl⟩
      refine ⟨a,by omega,j,by omega,?_⟩
      rw [ite_eq_left (show 1 ≤ j ∧ a+j ≤ t by omega)]
      refine List.mem_map.mpr ⟨c,?_,rfl⟩
      simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,show t-a-j=s by omega]
      exact ⟨by omega,h⟩
  · simp [demanded, hn]

theorem demanded_realized {k t d : ℕ} (hk : 3 ≤ k) (hu : k ≤ 10) (ht : 1 ≤ t)
    (hh : t ≤ 2*k) (hd : d ∈ demanded k t) : Bounded k t d (minimum k t) := by
  obtain ⟨hl,h,hsmall⟩ := demanded_spec.mp hd
  exact ground_table hk hu ht hh hl h hsmall

end Shade
