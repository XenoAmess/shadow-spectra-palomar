module

public import Shadow.Blocks

@[expose] public section

namespace Shade
open Finset

private theorem singleton_union_bound {F : Family} {f : Finset ℕ → Family}
    (h : ∀ x ∈ F, (f x).card ≤ 1) : (F.biUnion f).card ≤ F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    rw [biUnion_insert, card_insert_of_notMem hx]
    have hl := ih (fun y hy => h y (mem_insert_of_mem hy))
    have hu := card_union_le (f x) (F.biUnion f)
    have hx' := h x (mem_insert_self _ _)
    omega

private theorem reserve_sub {k : ℕ} {P Q : Family} (hp : Uniform k P)
    (hd : deficit k P = 0) (h : Q ⊆ P) : deficit k Q = 0 := by
  have hq : Uniform k Q := fun x hx => hp x (h hx)
  have hr : Uniform k (P \ Q) := fun x hx => hp x (mem_sdiff.mp hx).1
  have ha := deficit_union hq hr disjoint_sdiff
  rw [union_sdiff_of_subset h, hd] at ha
  omega

/-- No support of size k+1 contains two members of a family with zero deficit. -/
private theorem reserve_part {k : ℕ} {P : Family} {U : Finset ℕ} (hp : Uniform k P)
    (hd : deficit k P = 0) (hu : U.card = k+1) : (part P U).card ≤ 1 := by
  have hz := reserve_sub hp hd (show part P U ⊆ P from filter_subset _ _)
  obtain ⟨A,ha,he⟩ := part_block hp hu
  obtain ⟨_,hc,hd'⟩ := block_spec hu ha
  rw [he,hd'] at hz
  rw [he,hc]
  cases e : A.card with
  | zero => omega
  | succ n =>
    rw [e,tri_step] at hz
    omega

/-- A reservoir through one new point can pad any family on the old
ground set. Each old member rules out at most one reservoir member. -/
private theorem reserve_pad_protected {k t : ℕ} {F P A : Family} (hk : 2 ≤ k)
    (hf : Uniform k F) (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hs : F.card ≤ t)
    (hp : Uniform k P) (hb' : ∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x)
    (ht : t ≤ P.card + A.card) (hd : deficit k P = 0) (ha : A ⊆ F)
    (hsafe : ∀ x ∈ A, ∀ y ∈ P, ¬ y ⊆ insert (k+2) x) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ range (k+3)) ∧
      G.card = t ∧ deficit k G = deficit k F := by
  have hm {x} (hx : x ∈ F) : k+2 ∉ x := fun he => notMem_range_self (hb x hx he)
  let bad := (F \ A).biUnion (fun x => part P (insert (k+2) x))
  have hbad : bad.card ≤ (F \ A).card := by
    refine singleton_union_bound (F := F \ A) (f := fun x => part P (insert (k+2) x)) ?_
    intro x hx'
    have hx := (mem_sdiff.mp hx').1
    exact reserve_part hp hd (by rw [card_insert_of_notMem (hm hx), hf x hx])
  have hmore : t - F.card ≤ (P \ bad).card := by
    rw [card_sdiff_of_subset ha] at hbad
    have hsa := card_le_card ha
    have := card_le_card_sdiff_add_card (s := P) (t := bad)
    omega
  obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq hmore
  have hqp : Q ⊆ P := hq.trans sdiff_subset
  have hu : Uniform k Q := fun x hx => hp x (hqp hx)
  have hfaces : Disjoint (shadow F) (shadow Q) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,hsx⟩ := exists_subset_of_mem_shadow hz
    obtain ⟨y,hy,a,ha,rfl⟩ := mem_shadow_iff.mp hz'
    have he : k+2 = a := by
      by_contra hne
      exact hm hx (hsx (mem_erase.mpr ⟨hne,(hb' y (hqp hy)).2⟩))
    have hyx : y ⊆ insert (k+2) x := by
      rw [he]
      exact (insert_erase ha) ▸ insert_subset_insert a hsx
    have hn : x ∉ A := fun h => hsafe x h y (hqp hy) hyx
    exact (mem_sdiff.mp (hq hy)).2 (mem_biUnion.mpr
      ⟨x,mem_sdiff.mpr ⟨hx,hn⟩,mem_filter.mpr ⟨hqp hy,hyx⟩⟩)
  have sep : Disjoint F Q := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < x.card by rw [hf x hx]; omega)
    exact disjoint_left.mp hfaces (erase_mem_shadow hx ha) (erase_mem_shadow hx' ha)
  refine ⟨F ∪ Q,?_,?_,?_,?_⟩
  · intro x hx
    exact (mem_union.mp hx).elim (hf x) (hu x)
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact (hb x h).trans (range_mono (by omega))
    · exact (hb' x (hqp h)).1
  · rw [card_union_of_disjoint sep, hc]
    omega
  · rw [deficit_union hf hu sep, reserve_sub hp hd hqp, disjoint_iff_inter_eq_empty.mp hfaces,
      card_empty, add_zero, add_zero]

/-- A reservoir through one new point can pad any family on the old
ground set. Each old member rules out at most one reservoir member. -/
theorem reserve_pad {k t : ℕ} {F P : Family} (hk : 2 ≤ k)
    (hf : Uniform k F) (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hs : F.card ≤ t)
    (hp : Uniform k P) (hb' : ∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x)
    (ht : t ≤ P.card) (hd : deficit k P = 0) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ range (k+3)) ∧
      G.card = t ∧ deficit k G = deficit k F := by
  refine reserve_pad_protected (A := ∅) hk hf hb hs hp hb' (by simpa using ht)
    hd (empty_subset _) ?_
  simp

/-- A subfamily missing a second point present in every reservoir member
can be omitted when counting conflicts. -/
theorem reserve_pad_core {k t : ℕ} {F P A : Family} (hk : 2 ≤ k)
    (hf : Uniform k F) (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hs : F.card ≤ t)
    (hp : Uniform k P) (hb' : ∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x)
    (ht : t ≤ P.card + A.card) (hd : deficit k P = 0) (ha : A ⊆ F)
    (hsafe : ∀ x ∈ A, k+1 ∉ x) (hsafe' : ∀ y ∈ P, k+1 ∈ y) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ range (k+3)) ∧
      G.card = t ∧ deficit k G = deficit k F := by
  refine reserve_pad_protected hk hf hb hs hp hb' ht hd ha ?_
  intro x hx y hy hyx
  exact hsafe x hx ((mem_insert.mp (hyx (hsafe' y hy))).resolve_left (by omega))

end Shade
