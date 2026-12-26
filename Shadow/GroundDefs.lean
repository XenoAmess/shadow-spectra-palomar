module

public import Shadow.Blocks

@[expose] public section

namespace Shade
open Finset

def Bounded (k t d n : ℕ) : Prop :=
  ∃ F : Family, Uniform k F ∧ (∀ x ∈ F, x ⊆ range n) ∧ F.card = t ∧ deficit k F = d

def CompleteOn (k t n : ℕ) : Prop := ∀ d, Realized k t d → Bounded k t d n

/-- Last complete row on k+3 points within the range through 2k, for k ≥ 3. -/
def cap3 (k : ℕ) : ℕ :=
  if k=3 then 4 else if k=4 then 6 else if k=5 then 8 else if k=6 then 11
  else if k=7 then 13 else 2*k

def minimum (k t : ℕ) : ℕ :=
  if t=1 then k else if k=2 then 2*t else if 2*t ≤ k+2 then k+2
  else if t ≤ cap3 k then k+3 else k+4

end Shade
