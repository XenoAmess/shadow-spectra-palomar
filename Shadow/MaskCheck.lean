module

public import Shadow.Blocks

@[expose] public section

namespace Shade
open Finset

/-- Scan the masks once, recording encountered indices and their number. -/
def seenMasks : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | x :: xs =>
    let r := seenMasks xs
    (r.1 ||| (1 <<< x), if r.1.testBit x then r.2 else r.2 + 1)

private theorem seen_spec (ms : List ℕ) :
    (∀ i, (seenMasks ms).1.testBit i = true ↔ i ∈ ms) ∧
    (seenMasks ms).2 = ms.toFinset.card := by
  induction ms with
  | nil => simp [seenMasks]
  | cons m ms ih =>
    constructor
    · intro i
      simp [seenMasks, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow, ih.1,
        eq_comm (a := m) (b := i), or_comm]
    · by_cases h : m ∈ ms
      · simp [seenMasks, (ih.1 m).mpr h, ih.2, insert_eq_of_mem (List.mem_toFinset.mpr h)]
      · have h' : (seenMasks ms).1.testBit m = false := by simp [← Bool.not_eq_true, ih.1,h]
        simp [seenMasks,h',ih.2,card_insert_of_notMem (show m ∉ ms.toFinset by simpa)]

def labels (n m : ℕ) : List ℕ := (List.range n).filter m.testBit
def readMask (n m : ℕ) : Finset ℕ := (labels n m).toFinset
def deletionMasks (n m : ℕ) : List ℕ :=
  (labels n m).map (fun i => m ^^^ (1 <<< i))

private theorem mem_readMask {n m i : ℕ} :
    i ∈ readMask n m ↔ i < n ∧ m.testBit i = true := by
  simp [readMask, labels]

private theorem readMask_inj {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n)
    (he : readMask n x = readMask n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have eq : i ∈ readMask n x ↔ i ∈ readMask n y := by rw [he]
    simpa [mem_readMask,hi] using eq
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hb), Nat.testBit_lt_two_pow (hy.trans_le hb)]

private theorem deletion_eq {n m i : ℕ} (hi : i ∈ labels n m) :
    readMask n (m ^^^ (1 <<< i)) = (readMask n m).erase i := by
  ext j
  have h := (List.mem_filter.mp hi).2
  by_cases hj : j = i
  · subst j
    simp [mem_readMask,Nat.testBit_xor,Nat.shiftLeft_eq,h]
  · simp [mem_readMask,Nat.testBit_xor,Nat.shiftLeft_eq,hj,Ne.symm hj]

private theorem bounded_image {n : ℕ} {ms : List ℕ} (hb : ∀ x ∈ ms, x < 2^n) :
    (ms.toFinset.image (readMask n)).card = (seenMasks ms).2 := by
  rw [(seen_spec ms).2]
  exact card_image_of_injOn (fun x hx y hy => readMask_inj
    (hb x (List.mem_toFinset.mp hx)) (hb y (List.mem_toFinset.mp hy)))

private theorem shadow_masks (n : ℕ) (ms : List ℕ) :
    shadow (ms.toFinset.image (readMask n)) =
      (ms.flatMap (deletionMasks n)).toFinset.image (readMask n) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,i,hi,rfl⟩ := mem_shadow_iff.mp hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    have h := List.mem_toFinset.mp hi
    refine mem_image.mpr ⟨_, List.mem_toFinset.mpr ?_, deletion_eq h⟩
    exact List.mem_flatMap.mpr ⟨m,List.mem_toFinset.mp hm,List.mem_map.mpr ⟨i,h,rfl⟩⟩
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨m,hm,hdel⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hdel
    rw [deletion_eq hi]
    exact erase_mem_shadow (mem_image_of_mem _ (List.mem_toFinset.mpr hm))
      (List.mem_toFinset.mpr hi)

/-- Check a family supplied as a list of binary masks on the first n points.
The final test counts distinct deletion masks by their indices in a bitset. -/
def familyCheck (k t d n : ℕ) (ms : List ℕ) : Bool :=
  ms.all (fun m => m < 2^n && (labels n m).length == k) &&
  (seenMasks ms).2 == t &&
  t*k - (seenMasks (ms.flatMap (deletionMasks n))).2 == d

theorem familyCheck_sound {k t d n : ℕ} {ms : List ℕ} (h : familyCheck k t d n ms = true) :
    ∃ F : Family, Uniform k F ∧ (∀ x ∈ F, x ⊆ range n) ∧ F.card = t ∧ deficit k F = d := by
  simp only [familyCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hm,ht⟩,hd⟩ := h
  have hb : ∀ m ∈ ms, m < 2^n := fun m h => (hm m h).1
  have hdel : ∀ w ∈ ms.flatMap (deletionMasks n), w < 2^n := by
    intro w hw
    obtain ⟨m,hmem,hdel⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hdel
    have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
    exact Nat.xor_lt_two_pow (hb m hmem) (by
      rw [Nat.shiftLeft_eq,one_mul]; exact Nat.pow_lt_pow_right (by decide) hi')
  have hc := (bounded_image hb).trans ht
  refine ⟨ms.toFinset.image (readMask n),?_,?_,hc,?_⟩
  · intro x hx
    obtain ⟨m,hmem,rfl⟩ := mem_image.mp hx
    exact (List.toFinset_card_of_nodup (List.nodup_range.filter _)).trans
      (hm m (List.mem_toFinset.mp hmem)).2
  · intro x hx i hi
    obtain ⟨m,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (mem_readMask.mp hi).1
  · unfold deficit
    rw [hc,shadow_masks,bounded_image hdel,hd]

end Shade
