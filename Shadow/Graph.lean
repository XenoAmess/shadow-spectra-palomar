module

public import Shadow.Basic

@[expose] public section

namespace Shade
open Finset

def AdjacentIn (N : Finset ℕ → Family) (F : Family) : Prop :=
  (∀ x ∈ F, N x ⊆ F) ∧
  (∀ x ∈ F, x ∉ N x) ∧
  (∀ x ∈ F, ∀ y ∈ F, x ∈ N y ↔ y ∈ N x)
def FaceStar (N : Finset ℕ → Family) (F : Family) : Prop :=
  (∀ x ∈ F, ∀ y ∈ N x, Close x y) ∧
  ∀ S ∈ shadow F, ∃ x ∈ F, S ⊆ x ∧
    ∀ y ∈ F, S ⊆ y → ∀ z ∈ F, S ⊆ z → z ∈ N y → y = x ∨ z = x
def Codes (N : Finset ℕ → Family) (F : Family) (m : ℕ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
    (N x ∩ N y).card ≤ (if y ∈ N x then m-2 else L m)
end Shade
