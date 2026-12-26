module

public import Shadow.Graph
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Shade
open Finset

/-- Count length-two walks starting at a fixed member by their middle vertex. -/
private theorem walks_from {F : Family} {N : Finset ℕ → Family}
    (hn : AdjacentIn N F) {x : Finset ℕ} (hx : x ∈ F) :
    ∑ y ∈ F, (N x ∩ N y).card = ∑ z ∈ N x, (N z).card := by
  have h : ∀ y z, y ∈ F ∧ z ∈ N x ∩ N y ↔ y ∈ N z ∧ z ∈ N x := by
    intro y z
    constructor
    · intro ⟨hy, hz⟩
      obtain ⟨hxz, hyz⟩ := mem_inter.mp hz
      exact ⟨(hn.2.2 y hy z (hn.1 x hx hxz)).mpr hyz, hxz⟩
    · intro ⟨hyz, hxz⟩
      have hz := hn.1 x hx hxz
      have hy := hn.1 z hz hyz
      exact ⟨hy, mem_inter.mpr ⟨hxz, (hn.2.2 y hy z hz).mp hyz⟩⟩
  simpa using (sum_comm' (f := fun _ _ => (1 : ℕ)) h)

private theorem walks_total {F : Family} {N : Finset ℕ → Family}
    (hn : AdjacentIn N F) :
    ∑ x ∈ F, ∑ y ∈ F, (N x ∩ N y).card = ∑ z ∈ F, (N z).card ^ 2 := by
  have h : ∀ x z, x ∈ F ∧ z ∈ N x ↔ x ∈ N z ∧ z ∈ F := by
    intro x z
    constructor
    · intro ⟨hx, hxz⟩
      have hz := hn.1 x hx hxz
      exact ⟨(hn.2.2 x hx z hz).mpr hxz, hz⟩
    · intro ⟨hzx, hz⟩
      have hx := hn.1 z hz hzx
      exact ⟨hx, (hn.2.2 x hx z hz).mp hzx⟩
  calc
    _ = ∑ x ∈ F, ∑ z ∈ N x, (N z).card := sum_congr rfl fun _ hx => walks_from hn hx
    _ = ∑ z ∈ F, ∑ _ ∈ N z, (N z).card := sum_comm' h
    _ = _ := by simp [sq]

/-- The diagonal contributes the degree. Each neighbor saves one more than
the coefficient of the degree in this bound. -/
private theorem walk_row {m : ℕ} {F : Family} {N : Finset ℕ → Family}
    (hm2 : 2 ≤ m) (hn : AdjacentIn N F) (hc : Codes N F m)
    {x : Finset ℕ} (hx : x ∈ F) :
    (∑ y ∈ F, (N x ∩ N y).card) + (L m + 1 - m) * (N x).card ≤
      (F.card - 1) * L m := by
  let p := L m + 1 - m
  have sub : N x ⊆ F.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨by rintro rfl; exact hn.2.1 y hx hy, hn.1 x hx hy⟩
  have h : ∀ y ∈ F.erase x, (N x ∩ N y).card + (if y ∈ N x then p+1 else 0) ≤ L m := by
    intro y hy
    obtain ⟨hne, hfy⟩ := mem_erase.mp hy
    have hc' := hc x hx y hfy hne.symm
    by_cases hxy : y ∈ N x
    · rw [ite_eq_left hxy] at hc' ⊢
      unfold p L
      omega
    · simpa [hxy] using hc'
  have hu := sum_le_sum h
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub,
    sum_const_nat (f := fun _ => p+1) (m := p+1) (by intros; rfl),
    sum_const_nat (f := fun _ => L m) (m := L m) (by intros; rfl), card_erase_of_mem hx] at hu
  rw [← sum_erase_add F _ hx, inter_self]
  convert hu using 1
  unfold p
  ring

/-- Combine the common-neighbor bounds and Cauchy–Schwarz without taking square roots. -/
theorem walk {m d : ℕ} {F : Family} {N : Finset ℕ → Family}
    (hm2 : 2 ≤ m) (hn : AdjacentIn N F) (hc : Codes N F m)
    (hd : ∑ x ∈ F, (N x).card = 2 * d) :
    2*d^2 + (L m + 1 - m)*F.card*d ≤ F.card * L m * tri F.card := by
  have hu := sum_le_sum (s := F) fun _ hx => walk_row hm2 hn hc hx
  rw [sum_add_distrib, walks_total hn, ← mul_sum, hd,
    sum_const_nat (f := fun _ => (F.card-1)*L m) (m := (F.card-1)*L m) (by intros; rfl)] at hu
  have hl := sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℕ)) (fun x => (N x).card)
  simp [hd] at hl
  have ht : 2 * tri F.card = F.card * (F.card-1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self F.card)
  linarith only [hl, Nat.mul_le_mul_left F.card hu,
    congrArg (fun n => F.card * L m * n) ht]

end Shade
