module

public import Shadow.Ground
public import Shadow.General
public import Shadow.Classification

@[expose] public section

namespace Shade
open Finset

/-- The full classification in terms of the original shadow cardinality. -/
theorem shadow_formula {k t s : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hhi : t ≤ 2*k) :
    ShadowSize k t s ↔ ∃ d, Test k t d ∧ s + d = t*k := by
  simp only [to_shadow,full_test hk ht hhi]

/-- Finite generation for unrestricted family size. -/
theorem shadow_recurrence {k t s : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    ShadowSize k t s ↔ ∃ d, Spectrum k t d ∧ s + d = t*k := by
  simp only [to_shadow,recurrence hk ht]

theorem rank_one {t s : ℕ} (ht : 1 ≤ t) : ShadowSize 1 t s ↔ s = 1 := by
  have one (F : Family) (hu : Uniform 1 F) (hc : F.card = t) : shadow F = {∅} := by
    ext X
    constructor
    · intro h
      obtain ⟨x,hx,p,hp,rfl⟩ := mem_shadow_iff.mp h
      rw [mem_singleton,← card_eq_zero,card_erase_of_mem hp,hu x hx]
    · intro h
      obtain rfl := mem_singleton.mp h
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < x.card by rw [hu x hx]; decide)
      exact mem_shadow_iff.mpr ⟨x,hx,p,hp,card_eq_zero.mp (by rw [card_erase_of_mem hp,hu x hx])⟩
  constructor
  · rintro ⟨F,hu,hc,rfl⟩
    rw [one F hu hc,card_singleton]
  · rintro rfl
    let A : Family := (range t).image (fun x => {x})
    have hu : Uniform 1 A := by simp [Uniform,A]
    have hc : A.card = t := by
      unfold A
      rw [card_image_of_injective _ (by intro x y h; simpa using h),card_range]
    exact ⟨A,hu,hc, by rw [one A hu hc,card_singleton]⟩

theorem initial_columns {k t d : ℕ} (hk : 2 ≤ k) (hlo : k+2 ≤ t) (hhi : t ≤ 2*k)
    (ht : t ≤ k+3) : Realized k t d ↔ Raw k t d := by
  rw [classification hk hlo hhi]
  constructor
  · rintro ⟨a,j,c,r,h₁,h₂,h₃,h₄,h₅,_,hd⟩
    exact ⟨a,j,c,r,h₁,h₂,h₃,h₄,h₅,hd⟩
  · rintro ⟨a,j,c,r,h₁,h₂,h₃,h₄,h₅,hd⟩
    have h : 3 ≤ tri (r+3) := by
      change 3*2/2 ≤ (r+3)*(r+3-1)/2
      exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    exact ⟨a,j,c,r,h₁,h₂,h₃,h₄,h₅,by omega,hd⟩

theorem gap_example : ¬ShadowSize 10 14 86 := by
  rintro h
  obtain ⟨d,hd,he⟩ := to_shadow.mp h
  have hx : d = 54 := by omega
  have hbad := (gaps (k := 10) (d := 54) (by decide)).mpr ⟨4,by decide,by decide,rfl⟩
  exact hbad.2 (hx ▸ hd)

end Shade

namespace Shade
open Finset

theorem upper_deficit {k t : ℕ} (hk : 2 ≤ k) (hl : k+2 ≤ t) (hh : t ≤ 2*k) :
    Realized k t (H t (k+1)) ∧ ∀ d, Realized k t d → d ≤ H t (k+1) := by
  constructor
  · apply (classification hk hl hh).mpr
    unfold H
    refine ⟨k+1,t-(k+1),t-(k+1),0,by omega,by omega,le_rfl,by omega,le_rfl,Or.inl rfl,?_⟩
    rw [tri_step (t-(k+1))]
    omega
  · rintro _ ⟨F,hf,rfl,rfl⟩
    obtain ⟨m,hm⟩ := max_exists k F
    obtain ⟨U,hu,h⟩ := hm.1
    obtain ⟨C,hC,he⟩ := part_block hf hu
    rw [he,(block_spec hu hC).2.1] at h
    have := card_le_card hC
    exact support_bound hf hm (by omega) (by omega) (by omega)

/-- Bound on the number of parameter pairs to test. -/
theorem pair_bound (k t : ℕ) :
    ((range (k+2) ×ˢ range (k+2)).filter fun p =>
        1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1+p.2 ≤ t).card ≤ (k+2)^2 := by
  apply le_trans (card_filter_le _ _)
  rw [card_product, card_range, pow_two]

private def checkAt (d : ℕ) :=
  (List.range 12).any fun a => (List.range (a+1)).any fun j =>
    let c := d-(tri a + tri j)
    decide (1 ≤ j ∧ a+j ≤ 14 ∧ c ≤ j ∧ d = tri a+tri j+c ∧
      (c=j ∨ c < tri (14-(a+j)+3) ∨ a+j ≤ 10+c))

set_option maxHeartbeats 3000000 in
private theorem row10 : (List.range 62).all (fun d => decide (d = 54) || checkAt d) = true := by
  decide +kernel

theorem example_row {s : ℕ} : ShadowSize 10 14 s ↔ 79 ≤ s ∧ s ≤ 140 ∧ s ≠ 86 := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := to_shadow.mp h
    have hle := (upper_deficit (k:=10) (t:=14) (by decide) (by decide) (by decide)).2 d hd
    change d ≤ 61 at hle
    exact ⟨by omega,by omega,fun eq => gap_example (eq ▸ h)⟩
  · rintro ⟨h1,h2,h3⟩
    let d := 140-s
    have hx : checkAt d = true := by
      have h := List.all_eq_true.mp row10 d (List.mem_range.mpr (by dsimp [d]; omega))
      simpa [show d ≠ 54 by dsimp [d]; omega] using h
    obtain ⟨a,ha,h⟩ := List.any_eq_true.mp hx
    obtain ⟨j,hj,h⟩ := List.any_eq_true.mp h
    have := List.mem_range.mp ha
    have := List.mem_range.mp hj
    obtain ⟨j1,aj,cj,eq,ok⟩ := of_decide_eq_true h
    rw [to_shadow]
    refine ⟨d,(classification (by decide) (by decide) (by decide)).mpr ?_,by dsimp [d]; omega⟩
    exact ⟨a,j,d-(tri a+tri j),14-(a+j),j1,by omega,by omega,by omega,cj,ok,eq⟩
end Shade

namespace Shade
open Finset

theorem Spectrum.positive {k t d : ℕ} (h : Spectrum k t d) : 1 ≤ t := by
  induction h with
  | piece g hu _ => exact card_pos.mpr (g.union_bound hu).1
  | join _ _ ih _ => omega

/-- The right-hand side of the finite recurrence in Theorem 7. -/
theorem recurrence_step {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    Realized k t d ↔
    (∃ A : Family, Grow A ∧ Uniform k A ∧ (∀ x ∈ A, x ⊆ range (k+t-1)) ∧
      A.card = t ∧ deficit k A = d) ∨
    (∃ r e f : ℕ, 1 ≤ r ∧ r ≤ t/2 ∧ Realized k r e ∧ Realized k (t-r) f ∧ e+f = d) := by
  constructor
  · intro h
    cases (recurrence hk ht).mp h with
    | @piece A g u bd => exact Or.inl ⟨A,g,u,bd,rfl,rfl⟩
    | @join r s x y hl hr =>
      have hp := hl.positive
      have hq := hr.positive
      have left := (recurrence hk hp).mpr hl
      have right := (recurrence hk hq).mpr hr
      by_cases hle : r ≤ s
      · exact Or.inr ⟨r,x,y,hp,by omega,left,by simpa using right,rfl⟩
      · exact Or.inr ⟨s,y,x,hq,by omega,right,by simpa using left,Nat.add_comm _ _⟩
  · rintro (⟨A,_,hu,_,hA,hd⟩|⟨r,e,f,_,hr,l,h,rfl⟩)
    · exact ⟨A,hu,hA,hd⟩
    · have := add_realized hk l h
      rwa [Nat.add_sub_of_le (show r ≤ t by omega)] at this

theorem example_fifteen :
    (Raw 15 19 114 ∧ ¬Realized 15 19 114) ∧
    (Raw 15 19 104 ∧ ¬Realized 15 19 104) := by
  exact ⟨(gaps (k:=15) (by decide)).mpr ⟨4,by decide,by decide,rfl⟩,
    (gaps (k:=15) (by decide)).mpr ⟨5,by decide,by decide,rfl⟩⟩

end Shade

namespace Shade

def Bands (k t d : ℕ) : Prop :=
  ∃ a j c : ℕ, 1 ≤ j ∧ j ≤ a ∧ a ≤ k+1 ∧ a+j ≤ t ∧
    (c ≤ min j (tri (t-a-j+3)-1) ∨
      (min j (a+j-k) ≤ c ∧ c ≤ j)) ∧ d = tri a + tri j + c

theorem correction_intervals {k t d : ℕ} : Good k t d ↔ Bands k t d := by
  have pos (n : ℕ) : 3 ≤ tri (n+3) := by
    change 3*2/2 ≤ (n+3)*(n+3-1)/2
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  constructor
  · rintro ⟨a,j,c,s,hj,hja,ha,ht,hc,alt,eq⟩
    refine ⟨a,j,c,hj,hja,ha,by omega,?_,eq⟩
    rw [show t-a-j = s by omega]
    omega
  · rintro ⟨a,j,c,hj,hja,ha,ht,alt,eq⟩
    have := pos (t-a-j)
    exact ⟨a,j,c,t-a-j,hj,hja,ha,by omega,by omega,by omega,eq⟩

theorem interval_spectrum {k t s : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hhi : t ≤ 2*k) :
    ShadowSize k t s ↔
      ∃ d, ((t ≤ k+1 ∧ d = tri t) ∨ Bands k t d) ∧ s+d = t*k := by
  simp only [shadow_formula hk ht hhi, Test, correction_intervals]

end Shade

namespace Shade
open Finset

/-- Enumerating new labels in order of first occurrence suffices for every
connected contribution. -/
theorem canonical_deficit {k t d : ℕ} :
    (∃ A : Family, Grow A ∧ Uniform k A ∧ (∀ x ∈ A, x ⊆ range (k+t-1)) ∧
       A.card = t ∧ deficit k A = d) ↔
    (∃ A : Family, Canonical k A ∧ A.card = t ∧ deficit k A = d) := by
  constructor
  · rintro ⟨A,g,u,_,rfl,rfl⟩
    exact canonical_relabel u g
  · rintro ⟨A,h,rfl,rfl⟩
    have hu := h.uniform
    have hg := h.grow
    have hb := (hg.union_bound hu).2
    refine ⟨A,hg,hu,?_,rfl,rfl⟩
    intro x hx
    have hs : x ⊆ A.biUnion id := subset_biUnion_of_mem id hx
    rw [h.support] at hs
    exact hs.trans (range_mono (by omega))

theorem canonical_step {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    Realized k t d ↔
    (∃ A : Family, Canonical k A ∧ A.card = t ∧ deficit k A = d) ∨
    (∃ r e f : ℕ, 1 ≤ r ∧ r ≤ t/2 ∧ Realized k r e ∧ Realized k (t-r) f ∧ e+f = d) := by
  rw [recurrence_step hk ht, canonical_deficit]

end Shade

namespace Shade
open Finset

/-- Any finite alphabet may be injected into the natural numbers. -/
theorem from_finite {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) {k : ℕ} (h : ∀ x ∈ F, x.card = k) :
    ShadowSize k F.card (shadow F).card := by
  let f : α ↪ ℕ := (Fintype.equivFin α).toEmbedding.trans
    ⟨Fin.val,fun _ _ h' => Fin.ext h'⟩
  let g : Finset α ↪ Finset ℕ := ⟨map f, map_injective f⟩
  have eq : shadow (F.map g) = (shadow F).map g := by
    ext z
    constructor
    · intro hz
      obtain ⟨Y,hy,y,hy',rfl⟩ := mem_shadow_iff.mp hz
      obtain ⟨X,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hy'
      exact mem_map.mpr ⟨_,erase_mem_shadow hx ha,map_erase f X a⟩
    · intro hz
      obtain ⟨Y,hy,rfl⟩ := mem_map.mp hz
      obtain ⟨X,hx,a,ha,rfl⟩ := mem_shadow_iff.mp hy
      exact mem_shadow_iff.mpr ⟨_,mem_map_of_mem g hx, f a,mem_map_of_mem f ha,(map_erase f X a).symm⟩
  refine ⟨F.map g,?_,card_map _,by rw [eq,card_map]⟩
  intro Y hy
  obtain ⟨X,hx,rfl⟩ := mem_map.mp hy
  exact (card_map f).trans (h X hx)

theorem finite_support {k t s : ℕ} (h : ShadowSize k t s) :
    ∃ (U : Finset ℕ) (F : Family), (∀ x ∈ F, x ⊆ U) ∧ Uniform k F ∧
      F.card = t ∧ (shadow F).card = s := by
  obtain ⟨F,hu,ht,hs⟩ := h
  exact ⟨F.biUnion id,F,fun _ hx => subset_biUnion_of_mem id hx,hu,ht,hs⟩

end Shade

namespace Shade
open Finset

/-- Feasible shadow sizes on an n-point ground set. -/
def OnLabels (k t s n : ℕ) : Prop :=
  ∃ F : Family, Uniform k F ∧ (∀ x ∈ F, x ⊆ range n) ∧ F.card = t ∧ (shadow F).card = s

theorem labels_deficit {k t s d n : ℕ} (h : s+d = t*k) :
    OnLabels k t s n ↔ Bounded k t d n := by
  constructor
  · rintro ⟨F,hf,hb,rfl,rfl⟩
    exact ⟨F,hf,hb,rfl,by unfold deficit; omega⟩
  · rintro ⟨F,hf,hb,rfl,rfl⟩
    have := shadow_le hf
    unfold deficit at h
    exact ⟨F,hf,hb,rfl,by omega⟩

theorem complete_iff_labels {k t n : ℕ} :
    CompleteOn k t n ↔ ∀ s, OnLabels k t s n ↔ ShadowSize k t s := by
  constructor
  · intro h s
    constructor
    · rintro ⟨F,hf,_,hc,hs⟩
      exact ⟨F,hf,hc,hs⟩
    · intro hs
      obtain ⟨d,hd,he⟩ := to_shadow.mp hs
      exact (labels_deficit he).mpr (h d hd)
  · rintro h d ⟨F,hf,rfl,rfl⟩
    have he : (shadow F).card + deficit k F = F.card * k := by
      have := shadow_le hf
      unfold deficit
      omega
    exact (labels_deficit he).mp ((h _).mpr ⟨F,hf,rfl,rfl⟩)

theorem least_labels {k t n : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hh : t ≤ 2*k) :
    (∀ s, OnLabels k t s n ↔ ShadowSize k t s) ↔ minimum k t ≤ n :=
  complete_iff_labels.symm.trans (minimum_ground hk ht hh)

theorem two_largest {k t n : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k) :
    (∀ s, OnLabels k t s n ↔ ShadowSize k t s) ↔
    OnLabels k t (t*k) n ∧ OnLabels k t (t*k-1) n := by
  have hp := Nat.mul_le_mul ht hk
  rw [← complete_iff_labels, top_two hk ht hh, labels_deficit (Nat.add_zero _),
    labels_deficit (show t*k-1+1=t*k by omega)]

/-- A single prescribed shadow size detects the whole spectrum. -/
theorem one_size {k t n : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k) :
    (∀ s, OnLabels k t s n ↔ ShadowSize k t s) ↔
    OnLabels k t (if exceptional k t then t*k-1 else t*k) n := by
  constructor
  · intro hall
    obtain ⟨h0,h1⟩ := (two_largest hk ht hh).mp hall
    split <;> assumption
  · intro h
    apply (least_labels hk (by omega) hh).mpr
    split at h
    · rename_i hex
      have hp := Nat.mul_le_mul ht hk
      obtain ⟨F,hf,hb,hs,hd⟩ := (labels_deficit (show t*k-1+1=t*k by omega)).mp h
      by_contra! hn
      rcases hex with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · norm_num [minimum,cap3] at hn
        exact exceptional_pairs.1.2 ⟨F,hf,fun x hx =>
          (hb x hx).trans (range_mono (by omega)),hs,hd⟩
      · norm_num [minimum,cap3] at hn
        exact exceptional_pairs.2.2 ⟨F,hf,fun x hx =>
          (hb x hx).trans (range_mono (by omega)),hs,hd⟩
    · rename_i hne
      exact top_lower hk (by omega) hh ((labels_deficit (Nat.add_zero _)).mp h)
        (fun hex => (hne hex).elim)

end Shade
