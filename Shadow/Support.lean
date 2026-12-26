module

public import Shadow.Blocks

@[expose] public section

/-! # Maximum supports
We give a uniform version of the estimate in Claim 1 of Lemma 2.3
of Griggs, Kalinowski, Leck, Roberts and Schmitz, arXiv:2106.02226v3.
There is no restriction on the family size. -/

namespace Shade
open Finset

theorem max_exists (k : ℕ) (F : Family) : ∃ m, MaxBlock k F m := by
  classical
  let P := fun m => ∃ U : Finset ℕ, U.card = k+1 ∧ (part F U).card = m
  have hbound (U : Finset ℕ) : (part F U).card ≤ F.card := card_filter_le _ _
  exact ⟨Nat.findGreatest P F.card,
    Nat.findGreatest_spec (P := P) (hbound (range (k+1))) ⟨_, card_range _, rfl⟩,
    fun U hu => Nat.le_findGreatest (P := P) (hbound U) ⟨U, hu, rfl⟩⟩

private theorem deficit_insert_eq {k : ℕ} {F : Family} {x : Finset ℕ}
    (hf : Uniform k (insert x F)) (hx : x ∉ F) :
    deficit k (insert x F) = deficit k F + (shadow {x} ∩ shadow F).card := by
  have hxc := hf x (mem_insert_self _ _)
  have hux : Uniform k {x} := by simpa [Uniform] using hxc
  have hu : Uniform k F := fun y hy => hf y (mem_insert_of_mem hy)
  have hzero : deficit k {x} = 0 := by
    rw [deficit, shadow_single_card, hxc, card_singleton, one_mul, Nat.sub_self]
  rw [insert_eq, deficit_union hux hu (disjoint_singleton_left.mpr hx), hzero, zero_add]

theorem deficit_le_tri {k : ℕ} {F : Family} (hf : Uniform k F) :
    deficit k F ≤ tri F.card := by
  induction F using Finset.induction_on with
  | empty => simp [deficit]
  | @insert x F hx ih =>
    have hu : Uniform k F := fun y hy => hf y (mem_insert_of_mem hy)
    have hsep (y) (hy : y ∈ F) (hsub : y ⊆ x) : False := by
      have he := eq_of_subset_of_card_le hsub (by rw [hf x (mem_insert_self _ _), hu y hy])
      exact hx (he ▸ hy)
    rw [deficit_insert_eq hf hx, card_insert_of_notMem hx, tri_step]
    exact Nat.add_le_add (ih hu) (cross_le (by simp) hu hsep)

theorem max_one {k m : ℕ} {F : Family} (hf : Uniform k F) (hm : MaxBlock k F m)
    (h : m ≤ 1) : deficit k F = 0 := by
  have hb (U : Finset ℕ) (hu : U.card = k+1) : (part F U).card ≤ 1 :=
    (hm.2 U hu).trans h
  clear hm h
  induction F using Finset.induction_on with
  | empty => simp [deficit]
  | @insert x F hx ih =>
    have hu : Uniform k F := fun y hy => hf y (mem_insert_of_mem hy)
    have hzero := ih hu fun U hU =>
      (card_le_card (filter_subset_filter _ (subset_insert x F))).trans (hb U hU)
    have hdis : Disjoint (shadow {x}) (shadow F) := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨x', hx', u, hu', he⟩ := mem_shadow_iff.mp hz
      obtain rfl := mem_singleton.mp hx'
      obtain ⟨y, hy, v, hv, he'⟩ := mem_shadow_iff.mp hz'
      have hxy : x' ≠ y := fun e => hx (e ▸ hy)
      have hsub : y ⊆ insert v x' := by
        conv_lhs => rw [← insert_erase hv, he', ← he]
        exact insert_subset_insert v (erase_subset _ _)
      have hn : v ∉ x' := by
        intro hv'
        rw [insert_eq_of_mem hv'] at hsub
        exact hxy (eq_of_subset_of_card_le hsub (by rw [hf x' (mem_insert_self _ _), hu y hy])).symm
      have hp : ({x', y} : Family) ⊆ part (insert x' F) (insert v x') :=
        insert_subset_iff.mpr
          ⟨mem_filter.mpr ⟨mem_insert_self _ _, subset_insert _ _⟩,
           singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_insert_of_mem hy, hsub⟩)⟩
      have htwo := (card_le_card hp).trans
        (hb _ (by rw [card_insert_of_notMem hn, hf x' (mem_insert_self _ _)]))
      rw [card_pair hxy] at htwo
      omega
    rw [deficit_insert_eq hf hx, hzero, disjoint_iff_inter_eq_empty.mp hdis, card_empty]

private theorem tri_twice_plus (n : ℕ) : 2 * tri n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri_step]; nlinarith

private theorem H_increasing {t m a : ℕ} (h : t ≤ 2*m) (hm : m ≤ a) (ha : a ≤ t) :
    H t m ≤ H t a := by
  induction a, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ a hma ih =>
    have := ih (by omega)
    have hq := tri_step (t-(a+1)+1)
    rw [show t-(a+1)+1 = t-a by omega] at hq
    unfold H at *
    rw [tri_step a, show t-(a+1)+1 = t-a by omega]
    omega

private theorem H_lower {t a : ℕ} (ha : a ≤ t) : t*t ≤ 4 * H t a + 1 := by
  let c := t-a+1
  have hc : c+a=t+1 := by unfold c; omega
  change t*t ≤ 4 * (tri a + tri c) + 1
  have h2 : 2*a*c ≤ a*a+c*c := by
    rcases le_total a c with h|h
    · have he : c-a+a=c := by omega
      nlinarith [congrArg (fun n : ℕ => n*n) he]
    · have he : a-c+c=a := by omega
      nlinarith [congrArg (fun n : ℕ => n*n) he]
  nlinarith [tri_twice_plus a, tri_twice_plus c, congrArg (fun n : ℕ => n*n) hc]

theorem H_middle (b : ℕ) : 4 * H b ((b+1)/2) ≤ b*b := by
  let j := (b+1)/2
  let r := b-j+1
  change 4 * (tri j + tri r) ≤ b*b
  have he : j+r = b+1 := by unfold r j; omega
  have h : j=r ∨ j+1=r := by unfold r j; omega
  rcases h with h|h <;>
    nlinarith [tri_twice_plus j, tri_twice_plus r, congrArg (fun n : ℕ => n*n) he]

/-- For a small largest block of size m, use the induction bound at a
parameter at least m in the remaining family of size b. -/
private theorem second_bound {m b : ℕ} (hm : 2 ≤ m) (hb : m < b) :
    ∃ i, m ≤ i ∧ i ≤ b ∧ b ≤ 2*i ∧ 4 * (tri m + H b i + b) ≤ (m+b)*(m+b) := by
  by_cases hs : b ≤ 2*m
  · refine ⟨m, le_of_eq rfl, by omega, hs, ?_⟩
    let r := b-m
    have hr : r+m=b := by unfold r; omega
    have h1 : r+6 ≤ 4*m := by unfold r; omega
    have h2 := Nat.mul_le_mul_left r h1
    change 4 * (tri m + (tri m + tri (r+1)) + b) ≤ (m+b)*(m+b)
    nlinarith [tri_twice_plus m, tri_twice_plus (r+1), congrArg (fun n : ℕ => n*n) hr]
  · refine ⟨(b+1)/2, by omega, by omega, by omega, ?_⟩
    have he : m-2+2=m := by omega
    have hm2 := Nat.mul_le_mul_left (m-2) (show m ≤ 2*b by omega)
    nlinarith [tri_twice_plus m, H_middle b]

/-- The deficit is bounded by H at any parameter simultaneously at least
the maximum occupancy of a support and half the family size. -/
theorem support_bound {k m a : ℕ} {F : Family} (hf : Uniform k F) (hm : MaxBlock k F m)
    (hma : m ≤ a) (ha : a ≤ F.card) (hhalf : F.card ≤ 2*a) : deficit k F ≤ H F.card a := by
  induction F using Finset.strongInductionOn generalizing m a with
  | _ F ih =>
    by_cases hs : m ≤ 1
    · rw [max_one hf hm hs]
      exact Nat.zero_le _
    obtain ⟨⟨U, hU, hc⟩, hm'⟩ := hm
    let A := part F U
    let B := F \ A
    have hA : A ⊆ F := filter_subset _ _
    have hB : B ⊆ F := sdiff_subset
    have huA : Uniform k A := fun x hx => hf x (hA hx)
    have huB : Uniform k B := fun x hx => hf x (hB hx)
    have hdA : deficit k A = tri m := by
      obtain ⟨C, hC, he⟩ := part_block hf hU
      obtain ⟨_, hc', hd'⟩ := block_spec hU hC
      change deficit k (part F U) = tri m
      rw [he, hd', ← hc', ← he, hc]
    have hcross : (shadow A ∩ shadow B).card ≤ B.card := by
      refine cross_le (U := U) (fun x hx => (mem_filter.mp hx).2) huB ?_
      exact fun x hx hx' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hB hx, hx'⟩)
    have hsum : deficit k F ≤ tri m + deficit k B + B.card := by
      have he := deficit_union huA huB disjoint_sdiff
      rw [show A ∪ B = F from union_sdiff_of_subset hA, hdA] at he
      exact he.le.trans (Nat.add_le_add_left hcross _)
    have ht : m+B.card=F.card := by
      have hb := card_sdiff_of_subset hA
      have hh := card_le_card hA
      change A.card=m at hc
      unfold B
      omega
    by_cases hlarge : F.card ≤ 2*m
    · apply le_trans hsum
      apply le_trans _ (H_increasing hlarge hma ha)
      rw [H, show F.card-m = B.card by omega, tri_step B.card]
      have := deficit_le_tri huB
      omega
    obtain ⟨i, hi, hi', hi'', hineq⟩ := second_bound (m := m) (b := B.card) (by omega) (by omega)
    obtain ⟨v, hv⟩ := max_exists k B
    have hvle : v ≤ m := by
      obtain ⟨V, hV, hcount⟩ := hv.1
      rw [← hcount]
      exact (card_le_card (filter_subset_filter _ hB)).trans (hm' V hV)
    have hss : B ⊂ F := sdiff_ssubset hA (card_pos.mp (hc.symm ▸ (by omega : 0 < m)))
    have hind := ih B hss huB hv (hvle.trans hi) hi' hi''
    rw [ht] at hineq
    have hlow := H_lower ha
    omega

end Shade
