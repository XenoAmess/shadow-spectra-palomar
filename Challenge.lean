module

public import Mathlib.Combinatorics.SetFamily.Shadow

@[expose] public section
namespace Shade
open Finset

-- Shadow.Basic
abbrev Family := Finset (Finset ℕ)
def Uniform (k : ℕ) (F : Family) : Prop := ∀ x ∈ F, x.card = k
def deficit (k : ℕ) (F : Family) : ℕ := F.card * k - (shadow F).card
def Realized (k t d : ℕ) : Prop := ∃ F : Family, Uniform k F ∧ F.card = t ∧ deficit k F = d
def tri (n : ℕ) := n * (n - 1) / 2
def Good (k t d : ℕ) : Prop :=
  ∃ a j c s : ℕ, 1 ≤ j ∧ j ≤ a ∧ a ≤ k+1 ∧ a+j+s = t ∧ c ≤ j ∧
    (c = j ∨ c < tri (s+3) ∨ a+j ≤ k+c) ∧ d = tri a + tri j + c
def block (U A : Finset ℕ) : Family := A.image U.erase
def part (F : Family) (U : Finset ℕ) : Family := F.filter (· ⊆ U)
def MaxBlock (k : ℕ) (F : Family) (m : ℕ) : Prop :=
  (∃ U : Finset ℕ, U.card = k+1 ∧ (part F U).card = m) ∧
  ∀ U : Finset ℕ, U.card = k+1 → (part F U).card ≤ m
def H (t m : ℕ) := tri m + tri (t-m+1)
def L (m : ℕ) := max 4 (m-1)
def Close (x y : Finset ℕ) : Prop := x ≠ y ∧ (x \ y).card = 1 ∧ (y \ x).card = 1

-- Shadow.Blocks
theorem tri_step (n : ℕ) : tri (n+1) = tri n + n := by sorry
theorem shadow_union (F G : Family) : shadow (F ∪ G) = shadow F ∪ shadow G := by sorry
theorem shadow_single_card (x : Finset ℕ) : (shadow {x}).card = x.card := by sorry
theorem shadow_le {k : ℕ} {F : Family} (h : Uniform k F) :
    (shadow F).card ≤ F.card*k := by sorry
theorem deficit_union {k : ℕ} {F G : Family} (hf : Uniform k F) (hg : Uniform k G)
    (hd : Disjoint F G) :
    deficit k (F ∪ G) = deficit k F + deficit k G + (shadow F ∩ shadow G).card := by sorry
theorem block_spec {k : ℕ} {U A : Finset ℕ} (hu : U.card = k+1) (ha : A ⊆ U) :
    Uniform k (block U A) ∧ (block U A).card = A.card ∧ deficit k (block U A) = tri A.card := by sorry
theorem part_block {k : ℕ} {F : Family} {U : Finset ℕ} (hf : Uniform k F) (hu : U.card = k+1) :
    ∃ A ⊆ U, part F U = block U A := by sorry
theorem cross_le {k : ℕ} {U : Finset ℕ} {F G : Family} (hf : ∀ x ∈ F, x ⊆ U)
    (_hg : Uniform k G) (hout : ∀ x ∈ G, ¬x ⊆ U) : (shadow F ∩ shadow G).card ≤ G.card := by sorry

-- Shadow.GroundDefs
def Bounded (k t d n : ℕ) : Prop :=
  ∃ F : Family, Uniform k F ∧ (∀ x ∈ F, x ⊆ range n) ∧ F.card = t ∧ deficit k F = d
def CompleteOn (k t n : ℕ) : Prop := ∀ d, Realized k t d → Bounded k t d n
def cap3 (k : ℕ) : ℕ :=
  if k=3 then 4 else if k=4 then 6 else if k=5 then 8 else if k=6 then 11
  else if k=7 then 13 else 2*k
def minimum (k t : ℕ) : ℕ :=
  if t=1 then k else if k=2 then 2*t else if 2*t ≤ k+2 then k+2
  else if t ≤ cap3 k then k+3 else k+4

-- Shadow.PairPad
theorem pair_bound_zero {k : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hd : deficit k F = 0) : 2 * F.card ≤ k+2 := by sorry
theorem pair_pad {k t : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hs : F.card ≤ t) (ht : 2*t ≤ k+2) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ range (k+2)) ∧
      G.card = t ∧ deficit k G = deficit k F := by sorry

-- Shadow.Growth
inductive Grow : Family → Prop where
  | start (x : Finset ℕ) : Grow {x}
  | step {A : Family} {x : Finset ℕ} (g : Grow A) (fresh : x ∉ A)
      (touch : (shadow A ∩ shadow {x}).Nonempty) : Grow (insert x A)
inductive Spectrum (k : ℕ) : ℕ → ℕ → Prop where
  | piece {A : Family} (g : Grow A) (u : Uniform k A)
      (h : ∀ x ∈ A, x ⊆ range (k + A.card - 1)) : Spectrum k A.card (deficit k A)
  | join {r s d e : ℕ} (left : Spectrum k r d) (right : Spectrum k s e) :
      Spectrum k (r+s) (d+e)

-- Shadow.Relabel
theorem relabel {k : ℕ} {F : Family} {T : Finset ℕ} (hf : Uniform k F)
    (h : (F.biUnion id).card ≤ T.card) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ T) ∧ G.card = F.card ∧
       deficit k G = deficit k F ∧ (Grow F → Grow G) := by sorry
inductive Canonical (k : ℕ) : Family → Prop where
  | start : Canonical k {range k}
  | step {A : Family} {x : Finset ℕ} (c : Canonical k A) (fresh : x ∉ A)
      (touch : (shadow A ∩ shadow {x}).Nonempty) (hx : x.card = k)
      (bound : x ⊆ range ((A.biUnion id).card + 1)) : Canonical k (insert x A)
theorem Canonical.grow {k : ℕ} {A : Family} (c : Canonical k A) : Grow A := by sorry
theorem Canonical.uniform {k : ℕ} {A : Family} (c : Canonical k A) : Uniform k A := by sorry
theorem Canonical.support {k : ℕ} {A : Family} (c : Canonical k A) :
    A.biUnion id = range (A.biUnion id).card := by sorry
theorem canonical_relabel_map {k : ℕ} {F : Family} (hf : Uniform k F) (g : Grow F) :
    ∃ f : ℕ ↪ ℕ, Canonical k (F.image (map f)) ∧ (F.image (map f)).card = F.card ∧
      deficit k (F.image (map f)) = deficit k F := by sorry
theorem canonical_relabel {k : ℕ} {F : Family} (hf : Uniform k F) (g : Grow F) :
    ∃ G : Family, Canonical k G ∧ G.card = F.card ∧ deficit k G = deficit k F := by sorry

-- Shadow.TripleBound
theorem triple_bound_zero {k : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range (k+3)) (hd : deficit k F = 0) :
    3 * F.card ≤ (k+3) * ((k+2)/2) := by sorry

-- Shadow.Support
theorem max_exists (k : ℕ) (F : Family) : ∃ m, MaxBlock k F m := by sorry
theorem deficit_le_tri {k : ℕ} {F : Family} (hf : Uniform k F) :
    deficit k F ≤ tri F.card := by sorry
theorem max_one {k m : ℕ} {F : Family} (hf : Uniform k F) (hm : MaxBlock k F m)
    (h : m ≤ 1) : deficit k F = 0 := by sorry
theorem H_middle (b : ℕ) : 4 * H b ((b+1)/2) ≤ b*b := by sorry
theorem support_bound {k m a : ℕ} {F : Family} (hf : Uniform k F) (hm : MaxBlock k F m)
    (hma : m ≤ a) (ha : a ≤ F.card) (hhalf : F.card ≤ 2*a) : deficit k F ≤ H F.card a := by sorry

-- Shadow.TripleParity
theorem triple_not_one {k : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hb : ∀ x ∈ F, x ⊆ range (k+3)) (hfull : 6*F.card = (k+3)*(k+2))
    (heven : k%2=0) : deficit k F ≠ 1 := by sorry

-- Shadow.Cross
theorem cross_eq {X A B : Finset ℕ} {p q : ℕ} (hp : p ∉ X) (hq : q ∉ X)
    (hne : p ≠ q) (ha : A ⊆ insert p X) (hb : B ⊆ X) :
    Disjoint (block (insert p X) A) (block (insert q X) B) ∧
    shadow (block (insert p X) A) ∩ shadow (block (insert q X) B) =
      block X (if p ∈ A then B else A ∩ B) := by sorry

-- Shadow.Forced
theorem forced {k : ℕ} {F : Family} {U V : Finset ℕ} (_hk : 2 ≤ k) (hf : Uniform k F)
    (hu : U.card = k+1) (hv : V.card = k+1) (hne : U ≠ V) :
    let A := part F U
    let B := part (F \ A) V
    let c := (shadow A ∩ shadow B).card
    c ≤ 1 ∨ B.card ≤ c ∨ A.card + B.card ≤ k+c := by sorry

-- Shadow.Rigid
theorem split_part {k m : ℕ} {F : Family} {U : Finset ℕ}
    (hf : Uniform k F) (hu : U.card = k+1) (ha : (part F U).card = m) :
    let A := part F U
    let R := F \ A
    Uniform k R ∧ R.card = F.card-m ∧
    deficit k F = tri m + deficit k R + (shadow A ∩ shadow R).card ∧
    (shadow A ∩ shadow R).card ≤ R.card := by sorry
theorem rigid {k m : ℕ} {F : Family} {U : Finset ℕ} (hk : 2 ≤ k) (hf : Uniform k F)
    (hm : MaxBlock k F m) (hu : U.card = k+1) (ha : (part F U).card = m) :
    let b := F.card-m
    let q := deficit k F - tri m
    (q = tri (b+1) → b ≤ m) ∧
    (∀ j c s : ℕ, j+s = b → c < j → q = tri j+c → tri (s+3) ≤ c → j ≤ m ∧ m+j ≤ k+c) := by sorry

-- Shadow.Graph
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

-- Shadow.Codes
theorem code_bound {k m : ℕ} {F : Family} {N : Finset ℕ → Family} (hk : 2 ≤ k)
    (hf : Uniform k F) (hm : MaxBlock k F m) (hm2 : 2 ≤ m)
    (hn : AdjacentIn N F) (hs : FaceStar N F) : Codes N F m := by sorry

-- Shadow.Stars
theorem stars {k : ℕ} {F : Family} (_hk : 2 ≤ k) (hf : Uniform k F) :
    ∃ N, AdjacentIn N F ∧ FaceStar N F ∧ ∑ x ∈ F, (N x).card = 2 * deficit k F := by sorry

-- Shadow.Walk
theorem walk {m d : ℕ} {F : Family} {N : Finset ℕ → Family}
    (hm2 : 2 ≤ m) (hn : AdjacentIn N F) (hc : Codes N F m)
    (hd : ∑ x ∈ F, (N x).card = 2 * d) :
    2*d^2 + (L m + 1 - m)*F.card*d ≤ F.card * L m * tri F.card := by sorry

-- Shadow.Construct
theorem three_blocks_spec {k : ℕ} {X A B C : Finset ℕ} {p q w : ℕ}
    (hx : X.card = k) (hp : p ∉ X) (hq : q ∉ X) (hne : p ≠ q)
    (hw : w ∈ X) (ha : A ⊆ insert p X) (hpa : p ∈ A)
    (hb : B ⊆ X.erase w) (hc : C ⊆ X.erase w) :
    let F := block (insert p X) A ∪ block (insert q X) B ∪
      block (insert q (insert p (X.erase w))) C
    Uniform k F ∧ F.card = A.card + B.card + C.card ∧ deficit k F =
      (tri A.card + tri (B.card + 1) + tri C.card +
        (if w ∈ A then C.card else (A ∩ C).card) + (B ∩ C).card) := by sorry
theorem three_blocks {k : ℕ} {X A B C : Finset ℕ} {p q w : ℕ}
    (hx : X.card = k) (hp : p ∉ X) (hq : q ∉ X) (hne : p ≠ q)
    (hw : w ∈ X) (ha : A ⊆ insert p X) (hpa : p ∈ A)
    (hb : B ⊆ X.erase w) (hc : C ⊆ X.erase w) :
    Realized k (A.card + B.card + C.card)
      (tri A.card + tri (B.card + 1) + tri C.card +
        (if w ∈ A then C.card else (A ∩ C).card) + (B ∩ C).card) := by sorry

-- Shadow.Padding
theorem pick_inter {P C : Finset ℕ} {a y : ℕ} (hc : C ⊆ P) (hy : y ≤ C.card)
    (hya : y ≤ a) (hylo : a + C.card ≤ P.card + y) :
    ∃ A ⊆ P, A.card = a ∧ (A ∩ C).card = y := by sorry
theorem padding {k n t d : ℕ} (hk : 2 ≤ k) (h : Realized k n d) (hnt : n ≤ t) :
    Realized k t d := by sorry
def Seed (k t d : ℕ) : Prop :=
  ∃ F A : Family, Uniform k F ∧ (∀ x ∈ F, x ⊆ range (k+2)) ∧ F.card ≤ t ∧
    deficit k F = d ∧ A ⊆ F ∧ (∀ x ∈ A, k+1 ∉ x) ∧ d ≤ A.card^2
theorem Seed.realized {k t d : ℕ} (h : Seed k t d) (hk : 2 ≤ k) : Realized k t d := by sorry
theorem seed_square {j a c : ℕ} (hj : j ≤ a) (hc : c ≤ j) :
    tri a + tri j + c ≤ a^2 := by sorry
theorem in_block {x U A : Finset ℕ} (hx : x ∈ block U A) : x ⊆ U := by sorry
theorem two_seed {k t a j c : ℕ} (_hk : 2 ≤ k) (hhi : t ≤ 2*k) (hj : 1 ≤ j)
    (hja : j ≤ a) (ha : a ≤ k+1) (ht : a+j ≤ t) (hc : c ≤ j)
    (h : c = j ∨ a+j ≤ k+c) : Seed k t (tri a + tri j + c) := by sorry
theorem two_blocks {k t a j c : ℕ} (hk : 2 ≤ k) (hhi : t ≤ 2*k) (hj : 1 ≤ j)
    (hja : j ≤ a) (ha : a ≤ k+1) (ht : a+j ≤ t) (hc : c ≤ j)
    (h : c = j ∨ a+j ≤ k+c) : Realized k t (tri a + tri j + c) := by sorry

-- Shadow.Choice
theorem seed_good {k t d : ℕ} (hk : 2 ≤ k) (hhi : t ≤ 2*k)
    (h : Good k t d) : Seed k t d := by sorry
theorem sufficient {k t d : ℕ} (hk : 2 ≤ k) (hhi : t ≤ 2*k)
    (h : Good k t d) : Realized k t d := by sorry

-- Shadow.Small
theorem low_good {k t d : ℕ} (hhi : t ≤ 2*k) (hd : d < tri ((t+1)/2)) :
    Good k t d := by sorry
theorem small_good {k t m d : ℕ} (hhi : t ≤ 2*k) (_hm2 : 2 ≤ m)
    (hm : 3*m < t) (hw : 2*d^2 + (L m + 1 - m)*t*d ≤ t * L m * tri t)
    (hb : d ≤ tri m + (t-m) + (t-m)^2 / 4) (ht : 128 ≤ t) :
    Good k t d := by sorry

-- Shadow.Table
theorem small_table {k t m d : ℕ} (hhi : t ≤ 2*k) (hm2 : 2 ≤ m) (hm : 3*m < t)
    (hw : 2*d^2 + (L m + 1 - m)*t*d ≤ t * L m * tri t)
    (hb : d ≤ tri m + (t-m) + (t-m)^2 / 4) (ht : t < 128) : Good k t d := by sorry

-- Shadow.Large
theorem large_good {k t m q : ℕ} (hlo : m < t) (hhi : t ≤ 2*k)
    (hm2 : 2 ≤ m) (hm : t ≤ 3*m) (hmk : m ≤ k+1)
    (hq : q ≤ tri (t-m+1))
    (hqb : t-m > k → q ≤ H (t-m) m + (t-m))
    (heq : q = tri (t-m+1) → t-m ≤ m)
    (hforce : ∀ j c s : ℕ, j+s = t-m → c < j → q = tri j+c → tri (s+3) ≤ c →
      j ≤ m ∧ m+j ≤ k+c) : Good k t (tri m + q) := by sorry

-- Shadow.Four
def Raw (k t d : ℕ) : Prop :=
  ∃ a j c s : ℕ, 1 ≤ j ∧ j ≤ a ∧ a ≤ k+1 ∧ a+j+s = t ∧ c ≤ j ∧
    d = tri a + tri j + c
theorem four_all {k d : ℕ} :
    (Raw k (k+4) d ∧ ¬Good k (k+4) d) ↔
    ∃ b : ℕ, 4 ≤ b ∧ tri (b+1) ≤ k ∧ d = tri (k+4-b) + tri b + 3 := by sorry
theorem four {k d : ℕ} (_hk : 4 ≤ k) :
    (Raw k (k+4) d ∧ ¬Good k (k+4) d) ↔
    ∃ b : ℕ, 4 ≤ b ∧ tri (b+1) ≤ k ∧ d = tri (k+4-b) + tri b + 3 := by sorry
theorem four_strict {k b y : ℕ} (hb : 4 ≤ b) (hby : b < y)
    (hy : tri (y+1) ≤ k) :
    tri (k+4-y) + tri y + 3 < tri (k+4-b) + tri b + 3 := by sorry

-- Shadow.Classification
def Test (k t d : ℕ) : Prop := (t ≤ k+1 ∧ d = tri t) ∨ Good k t d
theorem necessary {k : ℕ} {F : Family} (hk : 2 ≤ k) (hf : Uniform k F)
    (hlo : 1 ≤ F.card) (hhi : F.card ≤ 2*k) : Test k F.card (deficit k F) := by sorry
theorem full_test {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hhi : t ≤ 2*k) :
    Realized k t d ↔ Test k t d := by sorry
theorem classification {k t d : ℕ} (hk : 2 ≤ k) (hlo : k+2 ≤ t) (hhi : t ≤ 2*k) :
    Realized k t d ↔ Good k t d := by sorry
theorem gaps {k d : ℕ} (hk : 4 ≤ k) :
    (Raw k (k+4) d ∧ ¬Realized k (k+4) d) ↔
    ∃ b : ℕ, 4 ≤ b ∧ tri (b+1) ≤ k ∧ d = tri (k+4-b) + tri b + 3 := by sorry

-- Shadow.GroundLower
def exceptional (k t : ℕ) : Prop := (k=4 ∧ t=7) ∨ (k=6 ∧ t=12)
instance (k t : ℕ) : Decidable (exceptional k t) := by
  unfold exceptional
  infer_instance
theorem top_lower {k t n : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hh : t ≤ 2*k)
    (hzero : Bounded k t 0 n) (hc : exceptional k t → Bounded k t 1 n) :
    minimum k t ≤ n := by sorry

-- Shadow.MaskCheck
def seenMasks : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | x :: xs =>
    let r := seenMasks xs
    (r.1 ||| (1 <<< x), if r.1.testBit x then r.2 else r.2 + 1)
def labels (n m : ℕ) : List ℕ := (List.range n).filter m.testBit
def readMask (n m : ℕ) : Finset ℕ := (labels n m).toFinset
def deletionMasks (n m : ℕ) : List ℕ :=
  (labels n m).map (fun i => m ^^^ (1 <<< i))
def familyCheck (k t d n : ℕ) (ms : List ℕ) : Bool :=
  ms.all (fun m => m < 2^n && (labels n m).length == k) &&
  (seenMasks ms).2 == t &&
  t*k - (seenMasks (ms.flatMap (deletionMasks n))).2 == d
theorem familyCheck_sound {k t d n : ℕ} {ms : List ℕ} (h : familyCheck k t d n ms = true) :
    ∃ F : Family, Uniform k F ∧ (∀ x ∈ F, x ⊆ range n) ∧ F.card = t ∧ deficit k F = d := by sorry

-- Shadow.GroundTable
theorem ground_table {k t d : ℕ} (hk : 3 ≤ k) (hu : k ≤ 10) (ht : 1 ≤ t)
    (hh : t ≤ 2*k) (hl : k+2 < 2*t) (htest : Test k t d)
    (hsmall : k ≤ 7 ∨ (let r := if k=8 then 12 else if k=9 then 13 else 17;
                        r<t ∧ d ≤ (t-r-1)^2)) : Bounded k t d (minimum k t) := by sorry

-- Shadow.ReservePad
theorem reserve_pad {k t : ℕ} {F P : Family} (hk : 2 ≤ k)
    (hf : Uniform k F) (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hs : F.card ≤ t)
    (hp : Uniform k P) (hb' : ∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x)
    (ht : t ≤ P.card) (hd : deficit k P = 0) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ range (k+3)) ∧
      G.card = t ∧ deficit k G = deficit k F := by sorry
theorem reserve_pad_core {k t : ℕ} {F P A : Family} (hk : 2 ≤ k)
    (hf : Uniform k F) (hb : ∀ x ∈ F, x ⊆ range (k+2)) (hs : F.card ≤ t)
    (hp : Uniform k P) (hb' : ∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x)
    (ht : t ≤ P.card + A.card) (hd : deficit k P = 0) (ha : A ⊆ F)
    (hsafe : ∀ x ∈ A, k+1 ∉ x) (hsafe' : ∀ y ∈ P, k+1 ∈ y) :
    ∃ G : Family, Uniform k G ∧ (∀ x ∈ G, x ⊆ range (k+3)) ∧
      G.card = t ∧ deficit k G = deficit k F := by sorry

-- Shadow.Reservoir
theorem equal_color_free {n k : ℕ} {P : Family} (hu : Uniform k P)
    (hb : ∀ x ∈ P, x ⊆ range n)
    (he : ∀ x ∈ P, ∀ y ∈ P, (∑ i ∈ x, i) % n = (∑ i ∈ y, i) % n) :
    deficit k P = 0 := by sorry
theorem reservoir {k t : ℕ} (hk : 2 ≤ k) (ht : 6*t ≤ k*(k+1)) :
    ∃ P : Family, Uniform k P ∧ (∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x) ∧
      t ≤ P.card ∧ deficit k P = 0 := by sorry

-- Shadow.SmallReserve
theorem short_reservoir {k : ℕ} (hk : 8 ≤ k) (hk' : k ≤ 10) :
    ∃ P : Family, Uniform k P ∧ (∀ x ∈ P, x ⊆ range (k+3) ∧ k+2 ∈ x) ∧
      (∀ x ∈ P, k+1 ∈ x) ∧ (if k=8 then 12 else if k=9 then 13 else 17) ≤ P.card ∧
      deficit k P = 0 := by sorry

-- Shadow.Ground
theorem test_seed {k t d : ℕ} (hk : 2 ≤ k) (hh : t ≤ 2*k)
    (h : Test k t d) : Seed k t d := by sorry
theorem ground_upper {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hh : t ≤ 2*k) :
    CompleteOn k t (minimum k t) := by sorry
theorem minimum_ground {k t n : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hh : t ≤ 2*k) :
    CompleteOn k t n ↔ minimum k t ≤ n := by sorry
theorem top_two {k t n : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k) :
    CompleteOn k t n ↔ Bounded k t 0 n ∧ Bounded k t 1 n := by sorry
theorem exceptional_pairs :
    (Bounded 4 7 0 7 ∧ ¬Bounded 4 7 1 7) ∧
    (Bounded 6 12 0 9 ∧ ¬Bounded 6 12 1 9) := by sorry

-- Shadow.Pieces
theorem Grow.union_bound {k : ℕ} {A : Family} (g : Grow A) (hu : Uniform k A) :
    A.Nonempty ∧ (A.biUnion id).card + 1 ≤ k + A.card := by sorry
theorem extract_piece {k : ℕ} {F : Family} (hf : Uniform k F) (hne : F.Nonempty) :
    ∃ A ⊆ F, Grow A ∧ A.Nonempty ∧ (A.biUnion id).card ≤ k+A.card-1 ∧
      Disjoint (shadow A) (shadow (F \ A)) := by sorry

-- Shadow.Join
theorem add_realized {k r s d e : ℕ} (hk : 2 ≤ k) (hd : Realized k r d) (he : Realized k s e) :
    Realized k (r+s) (d+e) := by sorry

-- Shadow.General
theorem decompose {k : ℕ} {F : Family} (hf : Uniform k F) (hne : F.Nonempty) :
    Spectrum k F.card (deficit k F) := by sorry
theorem recurrence {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    Realized k t d ↔ Spectrum k t d := by sorry
def ShadowSize (k t s : ℕ) := ∃ F : Family, Uniform k F ∧ F.card = t ∧ (shadow F).card = s
theorem to_shadow {k t s : ℕ} :
    ShadowSize k t s ↔ ∃ d, Realized k t d ∧ s + d = t*k := by sorry

-- Shadow
theorem shadow_formula {k t s : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hhi : t ≤ 2*k) :
    ShadowSize k t s ↔ ∃ d, Test k t d ∧ s + d = t*k := by sorry
theorem shadow_recurrence {k t s : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    ShadowSize k t s ↔ ∃ d, Spectrum k t d ∧ s + d = t*k := by sorry
theorem rank_one {t s : ℕ} (ht : 1 ≤ t) : ShadowSize 1 t s ↔ s = 1 := by sorry
theorem initial_columns {k t d : ℕ} (hk : 2 ≤ k) (hlo : k+2 ≤ t) (hhi : t ≤ 2*k)
    (ht : t ≤ k+3) : Realized k t d ↔ Raw k t d := by sorry
theorem gap_example : ¬ShadowSize 10 14 86 := by sorry
theorem upper_deficit {k t : ℕ} (hk : 2 ≤ k) (hl : k+2 ≤ t) (hh : t ≤ 2*k) :
    Realized k t (H t (k+1)) ∧ ∀ d, Realized k t d → d ≤ H t (k+1) := by sorry
theorem pair_bound (k t : ℕ) :
    ((range (k+2) ×ˢ range (k+2)).filter fun p =>
        1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1+p.2 ≤ t).card ≤ (k+2)^2 := by sorry
theorem example_row {s : ℕ} : ShadowSize 10 14 s ↔ 79 ≤ s ∧ s ≤ 140 ∧ s ≠ 86 := by sorry
theorem Spectrum.positive {k t d : ℕ} (h : Spectrum k t d) : 1 ≤ t := by sorry
theorem recurrence_step {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    Realized k t d ↔
    (∃ A : Family, Grow A ∧ Uniform k A ∧ (∀ x ∈ A, x ⊆ range (k+t-1)) ∧
      A.card = t ∧ deficit k A = d) ∨
    (∃ r e f : ℕ, 1 ≤ r ∧ r ≤ t/2 ∧ Realized k r e ∧ Realized k (t-r) f ∧ e+f = d) := by sorry
theorem example_fifteen :
    (Raw 15 19 114 ∧ ¬Realized 15 19 114) ∧
    (Raw 15 19 104 ∧ ¬Realized 15 19 104) := by sorry
def Bands (k t d : ℕ) : Prop :=
  ∃ a j c : ℕ, 1 ≤ j ∧ j ≤ a ∧ a ≤ k+1 ∧ a+j ≤ t ∧
    (c ≤ min j (tri (t-a-j+3)-1) ∨
      (min j (a+j-k) ≤ c ∧ c ≤ j)) ∧ d = tri a + tri j + c
theorem correction_intervals {k t d : ℕ} : Good k t d ↔ Bands k t d := by sorry
theorem interval_spectrum {k t s : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hhi : t ≤ 2*k) :
    ShadowSize k t s ↔
      ∃ d, ((t ≤ k+1 ∧ d = tri t) ∨ Bands k t d) ∧ s+d = t*k := by sorry
theorem canonical_deficit {k t d : ℕ} :
    (∃ A : Family, Grow A ∧ Uniform k A ∧ (∀ x ∈ A, x ⊆ range (k+t-1)) ∧
       A.card = t ∧ deficit k A = d) ↔
    (∃ A : Family, Canonical k A ∧ A.card = t ∧ deficit k A = d) := by sorry
theorem canonical_step {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    Realized k t d ↔
    (∃ A : Family, Canonical k A ∧ A.card = t ∧ deficit k A = d) ∨
    (∃ r e f : ℕ, 1 ≤ r ∧ r ≤ t/2 ∧ Realized k r e ∧ Realized k (t-r) f ∧ e+f = d) := by sorry
theorem from_finite {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) {k : ℕ} (h : ∀ x ∈ F, x.card = k) :
    ShadowSize k F.card (shadow F).card := by sorry
theorem finite_support {k t s : ℕ} (h : ShadowSize k t s) :
    ∃ (U : Finset ℕ) (F : Family), (∀ x ∈ F, x ⊆ U) ∧ Uniform k F ∧
      F.card = t ∧ (shadow F).card = s := by sorry
def OnLabels (k t s n : ℕ) : Prop :=
  ∃ F : Family, Uniform k F ∧ (∀ x ∈ F, x ⊆ range n) ∧ F.card = t ∧ (shadow F).card = s
theorem labels_deficit {k t s d n : ℕ} (h : s+d = t*k) :
    OnLabels k t s n ↔ Bounded k t d n := by sorry
theorem complete_iff_labels {k t n : ℕ} :
    CompleteOn k t n ↔ ∀ s, OnLabels k t s n ↔ ShadowSize k t s := by sorry
theorem least_labels {k t n : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hh : t ≤ 2*k) :
    (∀ s, OnLabels k t s n ↔ ShadowSize k t s) ↔ minimum k t ≤ n := by sorry
theorem two_largest {k t n : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k) :
    (∀ s, OnLabels k t s n ↔ ShadowSize k t s) ↔
    OnLabels k t (t*k) n ∧ OnLabels k t (t*k-1) n := by sorry
theorem one_size {k t n : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k) :
    (∀ s, OnLabels k t s n ↔ ShadowSize k t s) ↔
    OnLabels k t (if exceptional k t then t*k-1 else t*k) n := by sorry

-- Coverage
theorem next_bound {t a j : ℕ} (ht : 128 ≤ t) (ha : t ≤ 2*a)
    (hd : 200*(tri a + tri j) ≤ 41*t^2) :
    12*j < 5*t := by sorry
theorem greedy {k t d : ℕ} (ht : 7 ≤ t) (hhi : t ≤ 2*k)
    (hd : d < tri ((t+1)/2+1)) : Good k t d := by sorry
theorem earlier_range {k t d : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hu : t ≤ k+1) :
    Realized k t d ↔ ∃ a j c : ℕ, j ≤ a ∧ c ≤ j ∧ 1 ≤ a+j ∧ a+j ≤ t ∧
      d = tri a + tri j + c := by sorry
theorem H_equal (t : ℕ) : H t ((t+1)/2) = t^2/4 := by sorry
theorem H_difference {t u : ℕ} (h : u < t) :
    H t (u+1) + t = H t u + 2*u := by sorry
theorem lemma_five {k m v j c s : ℕ} {F : Family} {U : Finset ℕ}
    (hk : 2 ≤ k) (hf : Uniform k F) (hm : MaxBlock k F m)
    (hu : U.card = k+1) (ha : (part F U).card = m)
    (hv : MaxBlock k (F \ part F U) v) (hb : j+s = F.card-m)
    (hc : c < j) (hq : deficit k F - tri m = tri j+c) (hcut : tri (s+3) ≤ c) :
    v=j ∧ m+j ≤ k+c := by sorry
theorem full_remainder {k m v : ℕ} {F : Family} {U : Finset ℕ}
    (hf : Uniform k F) (hu : U.card = k+1) (ha : (part F U).card = m)
    (hv : MaxBlock k (F \ part F U) v)
    (h : deficit k F - tri m = tri (F.card-m+1)) :
    v = F.card-m ∧ deficit k (F \ part F U) = tri (F.card-m) := by sorry
theorem lemma_six {k m : ℕ} {F : Family}
    (hk : 2 ≤ k) (hf : Uniform k F) (hm : MaxBlock k F m)
    (hl : 2 ≤ m) (hu : 3*m < F.card) :
    let t := F.card
    let d := deficit k F
    2*d^2 + (L m+1-m)*t*d ≤ t*L m*tri t ∧
    d ≤ tri m + (t-m) + (t-m)^2/4 := by sorry
theorem equation_nine {k m : ℕ} {F : Family}
    (hk : 2 ≤ k) (hf : Uniform k F) (hm : MaxBlock k F m)
    (hl : 2 ≤ m) (hu : 3*m < F.card) (ht : 128 ≤ F.card) :
    200 * deficit k F ≤ 41 * F.card^2 := by sorry
theorem arithmetic_count :
    ((List.range 121).map fun i => (i+7-1)/3 - 1).sum = 2501 := by sorry
theorem displayed_gaps : ¬ShadowSize 15 19 171 ∧ ¬ShadowSize 15 19 181 := by sorry
theorem ground_example {n : ℕ} :
    (∀ s, OnLabels 10 14 s n ↔ 79 ≤ s ∧ s ≤ 140 ∧ s ≠ 86) ↔ 13 ≤ n := by sorry
theorem exceptional_shadows :
    (OnLabels 4 7 28 7 ∧ ¬OnLabels 4 7 27 7) ∧
    (OnLabels 6 12 72 9 ∧ ¬OnLabels 6 12 71 9) := by sorry
theorem large_rank_ground {k t n : ℕ} (hk : 8 ≤ k) (ht : 2 ≤ t) (hh : t ≤ 2*k) :
    (∀ s, OnLabels k t s n ↔ ShadowSize k t s) ↔
      (if 2*t ≤ k+2 then k+2 else k+3) ≤ n := by sorry
def demanded (k t : ℕ) : List ℕ :=
  let p := if k=8 then 12 else if k=9 then 13 else 17
  let a0 := if t ≤ k+1 then [tri t] else []
  let others := (List.range (k+2)).flatMap fun a =>
    (List.range (a+1)).flatMap fun j =>
      if 1 ≤ j ∧ a+j ≤ t then
        ((List.range (j+1)).filter fun c =>
          decide (c=j ∨ c < tri (t-a-j+3) ∨ a+j ≤ k+c)).map fun c => tri a+tri j+c
      else []
  if k+2 < 2*t then ((a0 ++ others).filter fun d =>
    decide (k ≤ 7 ∨ (p<t ∧ d ≤ (t-p-1)^2))).eraseDups
  else []
def rankCount (k : ℕ) : ℕ :=
  ((List.range (2*k+1)).map fun t => (demanded k t).length).sum
theorem witness_counts :
    let totals := ((List.range 8).map fun i => rankCount (i+3))
    totals = [28,58,110,180,283,18,35,8] ∧ totals.sum = 720 := by sorry
theorem demanded_spec {k t d : ℕ} :
    d ∈ demanded k t ↔
      k+2 < 2*t ∧ Test k t d ∧
        (k ≤ 7 ∨ (let p := if k=8 then 12 else if k=9 then 13 else 17
                  p<t ∧ d ≤ (t-p-1)^2)) := by sorry
theorem demanded_realized {k t d : ℕ} (hk : 3 ≤ k) (hu : k ≤ 10) (ht : 1 ≤ t)
    (hh : t ≤ 2*k) (hd : d ∈ demanded k t) : Bounded k t d (minimum k t) := by sorry

end Shade
