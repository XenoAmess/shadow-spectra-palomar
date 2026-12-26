module

public import Shadow.Basic

@[expose] public section

namespace Shade
open Finset

theorem tri_step (n : ℕ) : tri (n+1) = tri n + n := by
  unfold tri
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [show (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) by ring]
    omega

theorem shadow_union (F G : Family) : shadow (F ∪ G) = shadow F ∪ shadow G :=
  sup_union

theorem shadow_single_card (x : Finset ℕ) : (shadow {x}).card = x.card := by
  have he : shadow {x} = x.image x.erase := by
    ext s
    simp [mem_shadow_iff]
  rw [he, card_image_of_injOn (erase_injOn x)]

theorem shadow_le {k : ℕ} {F : Family} (h : Uniform k F) :
    (shadow F).card ≤ F.card*k := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    have hk := h x (mem_insert_self _ _)
    have hF := ih fun y hy => h y (mem_insert_of_mem hy)
    rw [card_insert_of_notMem hx, ← singleton_union, shadow_union, add_mul]
    have hl := card_union_le (shadow {x}) (shadow F)
    rw [shadow_single_card, hk] at hl
    omega

theorem deficit_union {k : ℕ} {F G : Family} (hf : Uniform k F) (hg : Uniform k G)
    (hd : Disjoint F G) :
    deficit k (F ∪ G) = deficit k F + deficit k G + (shadow F ∩ shadow G).card := by
  unfold deficit
  rw [card_union_of_disjoint hd, add_mul, shadow_union]
  have := card_union_add_card_inter (shadow F) (shadow G)
  have h1 := shadow_le hf
  have h2 := shadow_le hg
  omega

private theorem block_inter {U A : Finset ℕ} {a : ℕ} (ha : a ∈ U)
    (hs : A ⊆ U) (hn : a ∉ A) :
    (shadow {U.erase a} ∩ shadow (block U A)).card = A.card := by
  have sub : A ⊆ U.erase a := by
    intro b hb
    exact mem_erase.mpr ⟨fun e => hn (e ▸ hb), hs hb⟩
  have he : shadow {U.erase a} ∩ shadow (block U A) = A.image (U.erase a).erase := by
    ext s
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := mem_inter.mp h
      obtain ⟨x, hx, c, hc, rfl⟩ := mem_shadow_iff.mp h1
      obtain rfl := mem_singleton.mp hx
      obtain ⟨y, hy, hsub⟩ := exists_subset_of_mem_shadow h2
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      have hbc : b = c := by
        by_contra hne
        exact notMem_erase _ _ (hsub (mem_erase.mpr ⟨hne, sub hb⟩))
      exact mem_image.mpr ⟨b, hb, by rw [hbc]⟩
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      refine mem_inter.mpr ⟨erase_mem_shadow (mem_singleton_self _) (sub hb), ?_⟩
      exact mem_shadow_iff.mpr ⟨U.erase b, mem_image_of_mem U.erase hb, a,
        mem_erase.mpr ⟨(mem_erase.mp (sub hb)).1.symm, ha⟩, by ext; simp [and_left_comm]⟩
  rw [he, card_image_of_injOn ((erase_injOn _).mono sub)]

theorem block_spec {k : ℕ} {U A : Finset ℕ} (hu : U.card = k+1) (ha : A ⊆ U) :
    Uniform k (block U A) ∧ (block U A).card = A.card ∧ deficit k (block U A) = tri A.card := by
  refine ⟨?_, card_image_of_injOn ((erase_injOn _).mono ha), ?_⟩
  · intro x hx
    obtain ⟨a, h, rfl⟩ := mem_image.mp hx
    rw [card_erase_of_mem (ha h), hu, Nat.add_sub_cancel]
  · induction A using Finset.induction_on with
    | empty => simp [block, deficit, tri]
    | @insert a A hn ih =>
      have h := ha (mem_insert_self _ _)
      have hs : A ⊆ U := fun _ hb => ha (mem_insert_of_mem hb)
      have hk : (U.erase a).card = k := by rw [card_erase_of_mem h, hu, Nat.add_sub_cancel]
      have h1 : Uniform k {U.erase a} := by simpa [Uniform] using hk
      have h2 : Uniform k (block U A) := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
        rw [card_erase_of_mem (hs hb), hu, Nat.add_sub_cancel]
      have hd : Disjoint {U.erase a} (block U A) := by
        apply disjoint_singleton_left.mpr
        intro hx
        obtain ⟨b, hb, he⟩ := mem_image.mp hx
        exact hn ((erase_inj U (hs hb)).mp he ▸ hb)
      have dz : deficit k {U.erase a} = 0 := by simp [deficit, shadow_single_card, hk]
      rw [show block U (insert a A) = {U.erase a} ∪ block U A by simp [block],
        deficit_union h1 h2 hd, dz, zero_add, ih hs, block_inter h hs hn,
        card_insert_of_notMem hn, tri_step]

theorem part_block {k : ℕ} {F : Family} {U : Finset ℕ} (hf : Uniform k F) (hu : U.card = k+1) :
    ∃ A ⊆ U, part F U = block U A := by
  refine ⟨U.filter (fun a => U.erase a ∈ F), filter_subset _ _, ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨hx, hs⟩ := mem_filter.mp h
    have hm : x ∈ shadow {U} := mem_shadow_iff_exists_mem_card_add_one.mpr
      ⟨U, mem_singleton_self _, hs, by rw [hf x hx, hu]⟩
    obtain ⟨y, hy, a, ha, rfl⟩ := mem_shadow_iff.mp hm
    obtain rfl := mem_singleton.mp hy
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hx⟩, rfl⟩
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, erase_subset _ _⟩

theorem cross_le {k : ℕ} {U : Finset ℕ} {F G : Family} (hf : ∀ x ∈ F, x ⊆ U)
    (_hg : Uniform k G) (hout : ∀ x ∈ G, ¬x ⊆ U) : (shadow F ∩ shadow G).card ≤ G.card := by
  refine le_trans (card_le_card (t := G.image (· ∩ U)) ?_) card_image_le
  intro s hs
  obtain ⟨h1, h2⟩ := mem_inter.mp hs
  obtain ⟨x,hx,hsub⟩ := exists_subset_of_mem_shadow h1
  obtain ⟨y,hy,a,ha,rfl⟩ := mem_shadow_iff.mp h2
  have ht := Subset.trans hsub (hf x hx)
  have hn : a ∉ U := by
    intro h
    apply hout y hy
    rw [← insert_erase ha]
    exact insert_subset h ht
  refine mem_image.mpr ⟨y,hy, ?_⟩
  ext b
  rw [mem_inter, mem_erase]
  exact ⟨fun ⟨hb,hu⟩ => ⟨fun e => hn (e ▸ hu), hb⟩, fun h => ⟨h.2, ht (mem_erase.mpr h)⟩⟩

end Shade
