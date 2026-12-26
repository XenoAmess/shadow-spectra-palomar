module

public import Shadow.Basic

@[expose] public section
namespace Shade
open Finset

/-- Start with one member, then add one new member along a shared face. -/
inductive Grow : Family → Prop where
  | start (x : Finset ℕ) : Grow {x}
  | step {A : Family} {x : Finset ℕ} (g : Grow A) (fresh : x ∉ A)
      (touch : (shadow A ∩ shadow {x}).Nonempty) : Grow (insert x A)

/-- A finite enumeration at each size, with addition of independent deficits. -/
inductive Spectrum (k : ℕ) : ℕ → ℕ → Prop where
  | piece {A : Family} (g : Grow A) (u : Uniform k A)
      (h : ∀ x ∈ A, x ⊆ range (k + A.card - 1)) : Spectrum k A.card (deficit k A)
  | join {r s d e : ℕ} (left : Spectrum k r d) (right : Spectrum k s e) :
      Spectrum k (r+s) (d+e)

end Shade
