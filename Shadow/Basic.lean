module

public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Shade
open Finset
abbrev Family := Finset (Finset ℕ)
def Uniform (k : ℕ) (F : Family) : Prop := ∀ x ∈ F, x.card = k
def deficit (k : ℕ) (F : Family) : ℕ := F.card * k - (shadow F).card
def Realized (k t d : ℕ) : Prop := ∃ F : Family, Uniform k F ∧ F.card = t ∧ deficit k F = d
def tri (n : ℕ) := n * (n - 1) / 2
def Good (k t d : ℕ) : Prop :=
  ∃ a j c s : ℕ, 1 ≤ j ∧ j ≤ a ∧ a ≤ k+1 ∧ a+j+s = t ∧ c ≤ j ∧
    (c = j ∨ c < tri (s+3) ∨ a+j ≤ k+c) ∧ d = tri a + tri j + c
end Shade

namespace Shade
open Finset
def block (U A : Finset ℕ) : Family := A.image U.erase
def part (F : Family) (U : Finset ℕ) : Family := F.filter (· ⊆ U)
def MaxBlock (k : ℕ) (F : Family) (m : ℕ) : Prop :=
  (∃ U : Finset ℕ, U.card = k+1 ∧ (part F U).card = m) ∧
  ∀ U : Finset ℕ, U.card = k+1 → (part F U).card ≤ m
def H (t m : ℕ) := tri m + tri (t-m+1)
def L (m : ℕ) := max 4 (m-1)
def Close (x y : Finset ℕ) : Prop := x ≠ y ∧ (x \ y).card = 1 ∧ (y \ x).card = 1
end Shade
