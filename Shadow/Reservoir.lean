module

public import Shadow.Blocks

@[expose] public section

namespace Shade
open Finset

private theorem cancel_color {n a b u : ℕ} (ha : a < n) (hb : b < n)
    (he : (u + a) % n = (u + b) % n) : a = b := by
  obtain ⟨i, j, h⟩ := Nat.mod_eq_mod_iff.mp he
  rw [Nat.add_assoc, Nat.add_assoc] at h
  have h' := Nat.mod_eq_mod_iff.mpr (show ∃ i j, a + i * n = b + j * n from
    ⟨i, j, Nat.add_left_cancel h⟩)
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-- Coordinates outside the residue range are allowed when they belong to every member. -/
private theorem color_free {n k : ℕ} {P : Family} (hu : Uniform k P)
    (hb : ∀ x ∈ P, ∀ i ∈ x, n ≤ i → ∀ y ∈ P, i ∈ y)
    (he : ∀ x ∈ P, ∀ y ∈ P, (∑ i ∈ x, i) % n = (∑ i ∈ y, i) % n) :
    deficit k P = 0 := by
  induction P using Finset.induction_on with
  | empty => simp [deficit]
  | @insert x P hx ih =>
    have hxm := mem_insert_self x P
    have ux : Uniform k {x} := by
      intro a ha
      rw [mem_singleton.mp ha]
      exact hu x hxm
    have up : Uniform k P := fun _ ha => hu _ (mem_insert_of_mem ha)
    have hp := ih up
      (fun _ ha _ hi hn _ hb' => hb _ (mem_insert_of_mem ha) _ hi hn _ (mem_insert_of_mem hb'))
      (fun _ ha _ hb' => he _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb'))
    have dis : Disjoint (shadow {x}) (shadow P) := by
      apply disjoint_left.mpr
      intro z hxz hpz
      obtain ⟨w, hw, a, ha, hwa⟩ := mem_shadow_iff.mp hxz
      obtain rfl := mem_singleton.mp hw
      obtain ⟨y, hy, b, hb', hyb⟩ := mem_shadow_iff.mp hpz
      have hym : y ∈ insert w P := mem_insert_of_mem hy
      have ne : a ≠ b := by
        intro h
        have eq : w = y := by
          calc
            w = insert a z := by rw [← hwa, insert_erase ha]
            _ = y := by rw [h, ← hyb, insert_erase hb']
        exact hx (eq ▸ hy)
      have han : a < n := by
        by_contra! h
        have ha' := hb _ hxm _ ha h y hym
        have hmem : a ∈ y.erase b := mem_erase.mpr ⟨ne, ha'⟩
        rw [hyb, ← hwa] at hmem
        exact notMem_erase _ _ hmem
      have hbn : b < n := by
        by_contra! h
        have hb'' := hb _ hym _ hb' h w hxm
        have hmem : b ∈ w.erase a := mem_erase.mpr ⟨ne.symm, hb''⟩
        rw [hwa, ← hyb] at hmem
        exact notMem_erase _ _ hmem
      have hs := he _ hxm _ hym
      rw [← sum_erase_add w (fun i => i) ha, ← sum_erase_add y (fun i => i) hb', hwa, hyb] at hs
      exact ne (cancel_color han hbn hs)
    have hd : deficit k {x} = 0 := by simp [deficit, shadow_single_card, hu x hxm]
    rw [← singleton_union, deficit_union ux up (disjoint_singleton_left.mpr hx),
      disjoint_iff_inter_eq_empty.mp dis, hd, hp, card_empty]

theorem equal_color_free {n k : ℕ} {P : Family} (hu : Uniform k P)
    (hb : ∀ x ∈ P, x ⊆ range n)
    (he : ∀ x ∈ P, ∀ y ∈ P, (∑ i ∈ x, i) % n = (∑ i ∈ y, i) % n) :
    deficit k P = 0 :=
  color_free hu (fun x hx _ hi hn => False.elim ((mem_range.mp (hb x hx hi)).not_ge hn)) he

private theorem sum_bound {R : Finset ℕ} {f : ℕ → ℕ} {c : ℕ}
    (h : ∀ i ∈ R, f i ≤ c) : (∑ i ∈ R, f i) ≤ R.card*c := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i R hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ hx => h _ (mem_insert_of_mem hx))) (h _ (mem_insert_self _ _))

private theorem large_fiber {n t : ℕ} (hn : 0 < n) (P : Family) (f : Finset ℕ → ℕ)
    (hf : ∀ x ∈ P, f x < n) (h : n*t ≤ P.card) :
    ∃ j, t ≤ (P.filter (fun x => f x = j)).card := by
  let g := fun j => (P.filter (fun x => f x = j)).card
  obtain ⟨j, _, hj⟩ := exists_max_image (range n) g (nonempty_range_iff.mpr hn.ne')
  have hsum := sum_bound hj
  have heq : P.card = ∑ i ∈ range n, g i :=
    card_eq_sum_card_fiberwise (f := f) (fun x hx => mem_range.mpr (hf x hx))
  rw [card_range, ← heq] at hsum
  exact ⟨j, Nat.le_of_mul_le_mul_left (h.trans hsum) hn⟩

private theorem choose_bound {k t : ℕ} (hk : 2 ≤ k) (ht : 6*t ≤ k*(k+1)) :
    (k+2)*t ≤ (k+2).choose (k-1) := by
  rw [Nat.choose_symm_of_eq_add (show k+2 = k-1 + 3 by omega)]
  apply Nat.le_of_mul_le_mul_left (c := 6) _ (by decide)
  rw [show 6 = Nat.factorial 3 by decide, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero, show k+2-2=k by omega, show k+2-1=k+1 by omega,
      Nat.sub_zero, Nat.mul_one]
  change 6*((k+2)*t) ≤ k*((k+1)*(k+2))
  nlinarith [Nat.mul_le_mul_left (k+2) ht]

/-- A large family of private-face sets, all using the new point. -/
theorem reservoir {k t : ℕ} (hk : 2 ≤ k) (ht : 6*t ≤ k*(k+1)) :
    ∃ P : Family, Uniform k P ∧ (∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x) ∧
      t ≤ P.card ∧ deficit k P = 0 := by
  let U := powersetCard (k-1) (range (k+2))
  let f := fun x : Finset ℕ => (∑ i ∈ x, i) % (k+2)
  have ht' : (k+2)*t ≤ U.card := by
    rw [show U = powersetCard (k-1) (range (k+2)) from rfl, card_powersetCard, card_range]
    exact choose_bound hk ht
  obtain ⟨j, hj⟩ := large_fiber (by omega) U f
    (fun _ _ => Nat.mod_lt _ (by omega)) ht'
  let S := U.filter (fun x => f x = j)
  let P := S.image (insert (k+2))
  have info {x : Finset ℕ} (hx : x ∈ S) :
      x ⊆ range (k+2) ∧ x.card = k-1 ∧ k+2 ∉ x ∧ f x = j := by
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hx'
    exact ⟨hs, hc, fun h => (Nat.lt_irrefl _ (mem_range.mp (hs h))), he⟩
  have hu : Uniform k P := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [card_insert_of_notMem (info hx).2.2.1, (info hx).2.1]
    omega
  have hb : ∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact ⟨insert_subset (mem_range.mpr (by omega))
      ((info hx).1.trans (range_mono (by omega))), mem_insert_self _ _⟩
  refine ⟨P, hu, hb, ?_, ?_⟩
  · have hcard : P.card = S.card := by
      apply card_image_of_injOn
      intro a ha b hb' eq
      have h := congrArg (fun x : Finset ℕ => x.erase (k+2)) eq
      simpa only [erase_insert (info ha).2.2.1, erase_insert (info hb').2.2.1] using h
    rwa [hcard]
  · apply color_free (n := k+2) hu
    · intro x hx i hi hn y hy
      have hi' := mem_range.mp ((hb x hx).1 hi)
      rw [show i = k+2 by omega]
      exact (hb y hy).2
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
      rw [sum_insert (info ha).2.2.1, sum_insert (info hb').2.2.1]
      exact Nat.add_mod_eq_add_mod_left (k+2) ((info ha).2.2.2.trans (info hb').2.2.2.symm)

end Shade
