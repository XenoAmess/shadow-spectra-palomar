module

public import Shadow.Support
public import Shadow.Forced

@[expose] public section

/-! # Rigidity of the second support
If a remainder is above the three-block threshold then the second largest
support is forced, as is the minimum overlap of the two deletion sets. -/

namespace Shade
open Finset

private theorem rigid_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [tri_step]; exact Nat.le_add_right_of_le ih

theorem split_part {k m : ℕ} {F : Family} {U : Finset ℕ}
    (hf : Uniform k F) (hu : U.card = k+1) (ha : (part F U).card = m) :
    let A := part F U
    let R := F \ A
    Uniform k R ∧ R.card = F.card-m ∧
    deficit k F = tri m + deficit k R + (shadow A ∩ shadow R).card ∧
    (shadow A ∩ shadow R).card ≤ R.card := by
  intro A R
  have has : A ⊆ F := filter_subset _ _
  have har : Uniform k A := fun x hx => hf x (has hx)
  have hrr : Uniform k R := fun x hx => hf x (mem_sdiff.mp hx).1
  refine ⟨hrr, (card_sdiff_of_subset has).trans (by rw [show A.card = m from ha]), ?_, ?_⟩
  · have had : deficit k A = tri m := by
      obtain ⟨D, hD, hAD⟩ := part_block hf hu
      obtain ⟨_, hDC, hDD⟩ := block_spec hu hD
      rw [hAD, hDC] at ha
      exact (congrArg (deficit k) hAD).trans (hDD.trans (congrArg tri ha))
    have hsplit := deficit_union har hrr disjoint_sdiff
    rw [show A ∪ R = F from union_sdiff_of_subset has, had] at hsplit
    exact hsplit
  · refine cross_le (U := U) (fun _ hx => (mem_filter.mp hx).2) hrr ?_
    intro x hx hs
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hs⟩)

-- The endpoint of the trivial bound forces all members onto a single support.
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

-- Replacing the whole remainder by its second block costs at most
-- one common face per remaining set.
private theorem rigid_cross {k : ℕ} {F : Family} {U V : Finset ℕ}
    (hf : Uniform k F) :
    let A := part F U
    let R := F \ A
    let C := part R V
    (shadow A ∩ shadow C).card ≤ (shadow A ∩ shadow R).card ∧
    (shadow A ∩ shadow R).card ≤ (shadow A ∩ shadow C).card + (R \ C).card := by
  intro A R C
  have hcr : C ⊆ R := filter_subset _ _
  refine ⟨card_le_card (inter_subset_inter (Subset.refl _) (shadow_mono hcr)), ?_⟩
  have hur : Uniform k (R \ C) := fun x hx => hf x (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have hcross : (shadow A ∩ shadow (R \ C)).card ≤ (R \ C).card := by
    refine cross_le (U := U) (fun _ hx => (mem_filter.mp hx).2) hur ?_
    intro x hx hs
    obtain ⟨h, hn⟩ := mem_sdiff.mp (mem_sdiff.mp hx).1
    exact hn (mem_filter.mpr ⟨h, hs⟩)
  have hu : shadow R = shadow C ∪ shadow (R \ C) := by
    rw [← shadow_union, union_sdiff_of_subset hcr]
  rw [hu, inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add_left hcross _)

/-- The upper endpoint and the intermediate forbidden range depend only
on the first two supports. No restriction on the family size is needed. -/
theorem rigid {k m : ℕ} {F : Family} {U : Finset ℕ} (hk : 2 ≤ k) (hf : Uniform k F)
    (hm : MaxBlock k F m) (hu : U.card = k+1) (ha : (part F U).card = m) :
    let b := F.card-m
    let q := deficit k F - tri m
    (q = tri (b+1) → b ≤ m) ∧
    (∀ j c s : ℕ, j+s = b → c < j → q = tri j+c → tri (s+3) ≤ c → j ≤ m ∧ m+j ≤ k+c) := by
  intro b q
  let A := part F U
  let R := F \ A
  obtain ⟨hr, hrc, hd, hcr⟩ := split_part hf hu ha
  change Uniform k R at hr
  change R.card = b at hrc
  change deficit k F = tri m + deficit k R + (shadow A ∩ shadow R).card at hd
  change (shadow A ∩ shadow R).card ≤ R.card at hcr
  have hq : q = deficit k R + (shadow A ∩ shadow R).card := by unfold q; omega
  obtain ⟨v, hv⟩ := max_exists k R
  obtain ⟨V, hv', hvc⟩ := hv.1
  have hvm : v ≤ m := by
    rw [← hvc]
    exact (card_le_card (filter_subset_filter _ (show R ⊆ F from sdiff_subset))).trans (hm.2 V hv')
  constructor
  · intro he
    rw [tri_step, ← hrc] at he
    rw [← hrc]
    exact (rigid_end hr hv (by omega)).trans hvm
  intro j c s hb hc hq' hcut
  obtain ⟨hd', hdc, hds, hcd⟩ := split_part hr hv' hvc
  have hvj := rigid_size hr hv (hb.trans hrc.symm) (by omega : tri v ≤ q)
    (by omega) hc hq' hcut
  rw [hvj] at hvm hvc hdc hds
  refine ⟨hvm, ?_⟩
  have hne : U ≠ V := by
    intro he
    subst V
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (part R U).card by omega)
    obtain ⟨hrx, hs⟩ := mem_filter.mp hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hrx
    exact hn (mem_filter.mpr ⟨h, hs⟩)
  let C := part R V
  let D := R \ C
  change Uniform k D at hd'
  change D.card = R.card-j at hdc
  change deficit k R = tri j + deficit k D + (shadow C ∩ shadow D).card at hds
  change (shadow C ∩ shadow D).card ≤ D.card at hcd
  have hdd := deficit_le_tri hd'
  rw [show D.card = s by omega] at hdd
  obtain ⟨h1,h2⟩ := rigid_cross (U := U) (V := V) hf
  change (shadow A ∩ shadow C).card ≤ (shadow A ∩ shadow R).card at h1
  change (shadow A ∩ shadow R).card ≤ (shadow A ∩ shadow C).card + D.card at h2
  have htr : tri (s+3) = tri s + s + (s+1) + (s+2) := by
    rw [tri_step (s+2), tri_step (s+1), tri_step s]
  have hforce := forced hk hf hu hv' hne
  change (shadow A ∩ shadow C).card ≤ 1 ∨ C.card ≤ (shadow A ∩ shadow C).card ∨
    A.card + C.card ≤ k+(shadow A ∩ shadow C).card at hforce
  change A.card = m at ha
  change C.card = j at hvc
  omega

end Shade
