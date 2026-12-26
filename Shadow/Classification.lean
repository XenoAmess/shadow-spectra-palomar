module

public import Shadow.Rigid
public import Shadow.Codes
public import Shadow.Stars
public import Shadow.Walk
public import Shadow.Choice
public import Shadow.Small
public import Shadow.Table
public import Shadow.Large
public import Shadow.Four

@[expose] public section

namespace Shade
open Finset

def Test (k t d : ℕ) : Prop := (t ≤ k+1 ∧ d = tri t) ∨ Good k t d

theorem necessary {k : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hlo : 1 ≤ F.card) (hhi : F.card ≤ 2*k) : Test k F.card (deficit k F) := by
  obtain ⟨m,hm⟩ := max_exists k F
  by_cases he : m = F.card
  · obtain ⟨U,hu,h⟩ := hm.1
    have hpart := eq_of_subset_of_card_le (filter_subset (fun x => x ⊆ U) F)
      (show F.card ≤ (part F U).card by omega)
    obtain ⟨C,hC,hc⟩ := part_block hf hu
    have hh : F = block U C := hpart.symm.trans hc
    have := card_le_card hC
    rw [hh,(block_spec hu hC).2.1,(block_spec hu hC).2.2]
    exact Or.inl ⟨by omega, rfl⟩
  have hlt : m < F.card := by
    obtain ⟨U,_,h⟩ := hm.1
    have : (part F U).card ≤ F.card := card_filter_le _ _
    omega
  right
  by_cases h1 : m ≤ 1
  · rw [max_one hf hm h1]
    have ht : 2 ≤ F.card := by
      by_contra! hc
      obtain ⟨x,hx⟩ := card_pos.mp hlo
      obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset x
      have hu : (insert p x).card = k+1 := by rw [card_insert_of_notMem hp,hf x hx]
      have := hm.2 _ hu
      have hx' : (part F (insert p x)).Nonempty :=
        ⟨x,mem_filter.mpr ⟨hx, subset_insert _ _⟩⟩
      have := card_pos.mpr hx'
      omega
    exact ⟨1,1,0,F.card-2,le_rfl,le_rfl,by omega,by omega,by decide,Or.inr (Or.inr (by omega)),rfl⟩
  obtain ⟨U,hu,ha⟩ := hm.1
  have hmk : m ≤ k+1 := by
    obtain ⟨C,hC,he⟩ := part_block hf hu
    rw [he,(block_spec hu hC).2.1] at ha
    have := card_le_card hC
    omega
  let B := F \ part F U
  obtain ⟨hb,hsize,hd,hcross⟩ := split_part hf hu ha
  obtain ⟨v,hv⟩ := max_exists k B
  have hvm : v ≤ m := by
    obtain ⟨V,hV,hv'⟩ := hv.1
    rw [← hv']
    exact (card_le_card (filter_subset_filter _ (show B ⊆ F from sdiff_subset))).trans (hm.2 V hV)
  by_cases hbig : F.card ≤ 3*m
  · let q := deficit k F - tri m
    have hq : q ≤ tri (F.card-m+1) := by
      have := deficit_le_tri hb
      rw [hsize] at this
      rw [tri_step]
      unfold q
      omega
    have hqb : F.card-m > k → q ≤ H (F.card-m) m + (F.card-m) := by
      intro hbk
      have hh := support_bound hb hv hvm (by omega) (by omega)
      rw [hsize] at hh
      unfold q
      omega
    obtain ⟨heq,hforce⟩ := rigid hk hf hm hu ha
    have hh := large_good hlt hhi (by omega) hbig hmk hq hqb heq hforce
    rw [show tri m+q = deficit k F by unfold q; omega] at hh
    exact hh
  · obtain ⟨N,hn,hs,hsum⟩ := stars hk hf
    have hwalk := walk (by omega) hn (code_bound hk hf hm (by omega) hn hs) hsum
    have hmid := H_middle B.card
    dsimp only [B] at hmid hv
    have hh := support_bound (a := ((F \ part F U).card+1)/2) hb hv (by omega) (by omega) (by omega)
    have hbound : deficit k F ≤ tri m + (F.card-m) + (F.card-m)^2 / 4 := by
      rw [← hsize, pow_two]
      omega
    rcases lt_or_ge F.card 128 with h|h
    · exact small_table hhi (by omega) (by omega) hwalk hbound h
    · exact small_good hhi (by omega) (by omega) hwalk hbound h

theorem full_test {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hhi : t ≤ 2*k) :
    Realized k t d ↔ Test k t d := by
  constructor
  · rintro ⟨F,hf,rfl,rfl⟩
    exact necessary hk hf ht hhi
  · rintro (⟨hs,rfl⟩ | hg)
    · have hsub : range t ⊆ range (k+1) := range_mono hs
      obtain ⟨hu,hc,hd⟩ := block_spec (card_range (k+1)) hsub
      exact ⟨_,hu,hc.trans (card_range t),by rw [hd,card_range]⟩
    · exact sufficient hk hhi hg

theorem classification {k t d : ℕ} (hk : 2 ≤ k) (hlo : k+2 ≤ t) (hhi : t ≤ 2*k) :
    Realized k t d ↔ Good k t d := by
  rw [full_test hk (by omega) hhi, Test, or_iff_right (by omega)]

theorem gaps {k d : ℕ} (hk : 4 ≤ k) :
    (Raw k (k+4) d ∧ ¬Realized k (k+4) d) ↔
    ∃ b : ℕ, 4 ≤ b ∧ tri (b+1) ≤ k ∧ d = tri (k+4-b) + tri b + 3 := by
  rw [classification (by omega) (by omega) (by omega)]
  exact four hk
end Shade
