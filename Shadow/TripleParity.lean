module

public import Shadow.Support
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Shade
open Finset

private theorem union_deficits {k : ℕ} {F A B : Family} (hf : Uniform k F)
    (ha : A ⊆ F) (hb : B ⊆ F) :
    deficit k A + deficit k B ≤ deficit k F + deficit k (A ∩ B) := by
  have ua : Uniform k A := fun x hx => hf x (ha hx)
  have ub : Uniform k B := fun x hx => hf x (hb hx)
  have uc : Uniform k (A ∪ B) := fun x hx => hf x (union_subset ha hb hx)
  have ue : Uniform k (F \ (A ∪ B)) := fun x hx => hf x (mem_sdiff.mp hx).1
  have hu := deficit_union uc ue disjoint_sdiff
  rw [union_sdiff_of_subset (union_subset ha hb)] at hu
  have hab := congrArg (· * k) (card_union_add_card_inter A B)
  simp only [add_mul] at hab
  have hs := card_union_add_card_inter (shadow A) (shadow B)
  rw [← shadow_union] at hs
  have hl : shadow (A ∩ B) ⊆ shadow A ∩ shadow B :=
    subset_inter (shadow_mono inter_subset_left) (shadow_mono inter_subset_right)
  have h := card_le_card hl
  have a := shadow_le ua
  have b := shadow_le ub
  unfold deficit at *
  omega

private theorem single_double {k : ℕ} {F : Family} (hf : Uniform k F)
    (hd : deficit k F = 1) :
    ∃ V : Finset ℕ, V.card = k+1 ∧ (part F V).card = 2 ∧
      ∀ W : Finset ℕ, W.card = k+1 → W ≠ V → (part F W).card ≤ 1 := by
  have blk (U : Finset ℕ) (hu : U.card = k+1) :
      deficit k (part F U) = tri (part F U).card := by
    obtain ⟨C,hc,he⟩ := part_block hf hu
    rw [he,(block_spec hu hc).2.2,(block_spec hu hc).2.1]
  have mono : Monotone tri := monotone_nat_of_le_succ fun n => by rw [tri_step]; omega
  obtain ⟨m,hm⟩ := max_exists k F
  have hn : 1 < m := by
    by_contra! h
    exact Nat.zero_ne_one ((max_one hf hm h).symm.trans hd)
  obtain ⟨V,hv,he⟩ := hm.1
  have hmax : (part F V).card ≤ 2 := by
    have H := union_deficits hf (show part F V ⊆ F from filter_subset _ _)
      (empty_subset F)
    rw [blk _ hv, inter_empty, hd] at H
    by_contra! h
    have hh := mono (show 3 ≤ (part F V).card by omega)
    have : tri 3 = 3 := by decide
    omega
  have hc : (part F V).card = 2 := by omega
  refine ⟨V,hv,hc,?_⟩
  intro W hw ne
  have one : (part F V ∩ part F W).card ≤ 1 := by
    have hwv : (V ∩ W).card ≤ k := by
      by_contra! h
      have e := eq_of_subset_of_card_le inter_subset_left (show V.card ≤ (V ∩ W).card by omega)
      have f := eq_of_subset_of_card_le inter_subset_right (show W.card ≤ (V ∩ W).card by omega)
      exact ne (f.symm.trans e)
    have small (x) (hx : x ∈ part F V ∩ part F W) : x = V ∩ W := by
      obtain ⟨a,b⟩ := mem_inter.mp hx
      exact eq_of_subset_of_card_le (subset_inter (mem_filter.mp a).2 (mem_filter.mp b).2)
        (hwv.trans (hf x (mem_filter.mp a).1).symm.le)
    exact card_le_one.mpr fun x hx y hy => (small x hx).trans (small y hy).symm
  have H := union_deficits hf (show part F V ⊆ F from filter_subset _ _)
      (show part F W ⊆ F from filter_subset _ _)
  have hi : Uniform k (part F V ∩ part F W) :=
    fun x hx => hf x (mem_filter.mp (mem_inter.mp hx).1).1
  have hi' := (deficit_le_tri hi).trans (mono one)
  rw [blk _ hv, blk _ hw, hc, hd] at H
  by_contra! h
  have hh := mono (show 2 ≤ (part F W).card by omega)
  have : tri 2 = 1 := by decide
  have : tri 1 = 0 := by decide
  omega

private def occ (F : Family) (U : Finset ℕ) (i j : ℕ) :=
  (part F ((U.erase i).erase j)).card

private theorem occ_sum {k : ℕ} {F : Family} {U : Finset ℕ} (hu : U.card = k+3)
    (hf : Uniform k F) (hb : ∀ x ∈ F, x ⊆ U) (i : ℕ) (hi : i ∈ U) :
    ∑ j ∈ U.erase i, occ F U i j = 2 * (F.filter fun x => i ∉ x).card := by
  let L := F.filter fun x => i ∉ x
  have hsub (x : Finset ℕ) (hx : x ∈ L) : x ⊆ U.erase i := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => (mem_filter.mp hx).2 (e ▸ hy), hb x (mem_filter.mp hx).1 hy⟩
  have heq (j : ℕ) : part F ((U.erase i).erase j) = L.filter fun x => j ∉ x := by
    ext x
    simp only [part,mem_filter]
    constructor
    · rintro ⟨hx,hs⟩
      exact ⟨mem_filter.mpr ⟨hx,fun h => (notMem_erase i U) (mem_of_mem_erase (hs h))⟩,
        fun h => (notMem_erase j _) (hs h)⟩
    · rintro ⟨hx,h⟩
      exact ⟨(mem_filter.mp hx).1,fun _ hy => mem_erase.mpr ⟨fun e => h (e ▸ hy), hsub x hx hy⟩⟩
  change _ = 2 * L.card
  unfold occ
  simp_rw [heq,card_filter (fun x : Finset ℕ => _ ∉ x) L]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ L, 2 := by
      refine sum_congr rfl ?_
      intro x hx
      rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset (hsub x hx),
        card_erase_of_mem hi, hu, hf x (mem_filter.mp hx).1]
      omega
    _ = _ := by simp [Nat.mul_comm]

/-- Full pair capacity is incompatible with a single unit of shadow deficit.
All rows of the complementary pair multiplicity matrix have even sum. -/
theorem triple_not_one {k : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range (k+3)) (hfull : 6*F.card = (k+3)*(k+2))
    (heven : k%2=0) : deficit k F ≠ 1 := by
  intro hd
  let U := range (k+3)
  have hu : U.card = k+3 := card_range _
  obtain ⟨V,hv,hc,hsmall⟩ := single_double hf hd
  have hvu : V ⊆ U := by
    by_contra h
    have hs : (V ∩ U).card ≤ k := by
      by_contra! h'
      have e := eq_of_subset_of_card_le inter_subset_left (show V.card ≤ (V ∩ U).card by omega)
      exact h (e ▸ (inter_subset_right (s₁ := V) (s₂ := U)))
    have small (x) (hx : x ∈ part F V) : x = V ∩ U := by
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact eq_of_subset_of_card_le (subset_inter b (hb x a)) (hs.trans (hf x a).symm.le)
    have : (part F V).card ≤ 1 :=
      card_le_one.mpr fun x hx y hy => (small x hx).trans (small y hy).symm
    omega
  have hpair : ∀ i ∈ U, ∀ j ∈ U.erase i, (U.erase i).erase j ≠ V → occ F U i j ≤ 1 := by
    intro i hi j hj ne
    exact hsmall _ (by rw [card_erase_of_mem hj, card_erase_of_mem hi, hu]; omega) ne
  let row (i : ℕ) := ∑ j ∈ U.erase i, occ F U i j
  have hr (i : ℕ) (hi : i ∈ U) : row i ≤ k+2 := by
    have huv : (U.erase i).card = k+2 := by rw [card_erase_of_mem hi, hu]; omega
    by_cases he : ∃ j ∈ U.erase i, (U.erase i).erase j = V
    · obtain ⟨j,hj,he⟩ := he
      have hsum : ∑ l ∈ (U.erase i).erase j, occ F U i l ≤
          ∑ _ ∈ (U.erase i).erase j, 1 := by
        refine sum_le_sum ?_
        intro l hl
        obtain ⟨hne,hl'⟩ := mem_erase.mp hl
        exact hpair i hi l hl' (fun he' => hne ((erase_inj _ hl').mp (he'.trans he.symm)))
      have ho : occ F U i j = 2 := by rw [occ, he, hc]
      have hr' := sum_erase_add (U.erase i) (occ F U i) hj
      rw [sum_const, Nat.nsmul_eq_mul, mul_one,card_erase_of_mem hj,huv] at hsum
      have heven' := occ_sum hu hf hb i hi
      unfold row
      omega
    · have hsum := sum_le_sum (s := U.erase i) (g := fun _ => 1)
        fun j hj => hpair i hi j hj (fun e => he ⟨j,hj,e⟩)
      simpa [huv, row] using hsum
  have hall : ∀ i ∈ U, row i = k+2 := by
    apply (sum_eq_sum_iff_of_le (g := fun _ => k+2) hr).mp
    have hsum : ∑ i ∈ U, (F.filter fun x => i ∉ x).card = 3 * F.card := by
      simp_rw [card_filter]
      rw [sum_comm]
      calc
        _ = ∑ _x ∈ F, 3 := by
          refine sum_congr rfl ?_
          intro x hx
          rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset (hb x hx),
            card_range, hf x hx]
          omega
        _ = _ := by simp [Nat.mul_comm]
    rw [sum_congr (s₂ := U) rfl (occ_sum hu hf hb), ← mul_sum, hsum,
      sum_const, Nat.nsmul_eq_mul, hu, ← hfull]
    omega
  have hs (i : ℕ) (hi : i ∈ V) : ∀ j ∈ U.erase i, occ F U i j = 1 := by
    have le (j : ℕ) (hj : j ∈ U.erase i) : occ F U i j ≤ 1 := by
      apply hpair i (hvu hi) j hj
      intro e
      exact notMem_erase i U (mem_of_mem_erase (e.symm ▸ hi))
    apply (sum_eq_sum_iff_of_le (g := fun _ => 1) le).mp
    rw [sum_const, Nat.nsmul_eq_mul, mul_one,card_erase_of_mem (hvu hi), hu]
    exact hall i (hvu hi)
  have htwo : (U \ V).card = 2 := by rw [card_sdiff_of_subset hvu,hu,hv];omega
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (show 1 < (U \ V).card by omega)
  obtain ⟨hpu,hpv⟩ := mem_sdiff.mp hp
  obtain ⟨hqu,hqv⟩ := mem_sdiff.mp hq
  have hqp := mem_erase.mpr ⟨hne.symm,hqu⟩
  have he : (U.erase p).erase q = V := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      exact mem_erase.mpr ⟨fun e => hqv (e ▸ hx),mem_erase.mpr ⟨fun e => hpv (e ▸ hx),hvu hx⟩⟩
    · rw [card_erase_of_mem hqp,card_erase_of_mem hpu,hu,hv];omega
  have hsum : row p = (k+1)+2 := by
    unfold row
    rw [← sum_erase_add _ _ hqp, he]
    have hrow : ∑ i ∈ V, occ F U p i = ∑ _ ∈ V, 1 := by
      refine sum_congr rfl ?_
      intro i hi
      have hpi := mem_erase.mpr ⟨show p ≠ i from fun e => hpv (e ▸ hi), hpu⟩
      have heq : (U.erase p).erase i = (U.erase i).erase p := by
        ext y
        simp only [mem_erase, and_left_comm]
      rw [occ, heq]
      exact hs i hi p hpi
    rw [hrow,sum_const,Nat.nsmul_eq_mul,mul_one,hv,occ,he,hc]
  have := hr p hpu
  omega

end Shade
