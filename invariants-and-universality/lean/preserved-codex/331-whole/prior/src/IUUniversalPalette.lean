module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Logic.Equiv.Set
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.Bitwise

/-!
# Universal colors, §3.3.1, ce:thm:palette

Realization on the source X and exact finite counts. No host or copy hypothesis.
Positions 1 through n in the text correspond to values 0 through n−1 in Fin n.
-/

@[expose] public section

namespace InvariantsUniversality.Palette
open Set

/-- The underlying type of the public JPCube.Cantor abbreviation. -/
abbrev C := ℕ → Bool
abbrev X := {S : Set C // S.Countable ∧ S.Infinite}
abbrev Tuple (n : ℕ) := Fin n ↪ X
abbrev Family (n : ℕ) := Set (Set (Fin n))

variable {n : ℕ}

/-- Separation says that equal membership profiles force equal positions. -/
def Good (A : Family n) : Prop :=
  ∅ ∈ A ∧ univ ∈ A ∧ (∀ s ∈ A, ∀ t ∈ A, s ∩ t ∈ A) ∧
    ∀ i j : Fin n, (∀ s ∈ A, i ∈ s ↔ j ∈ s) → i = j

abbrev Color (n : ℕ) := {A : Family n // Good A}

def col (x : Fin n → X) (r : C) : Set (Fin n) := {i | r ∈ (x i).val}

/-- All intersections, with the empty column adjoined. The empty intersection gives univ. -/
def shape (x : Fin n → X) : Family n :=
  {s | s = ∅ ∨ ∃ D : Set C, s = {i | ∀ r ∈ D, i ∈ col x r}}

theorem col_mem_shape (x : Fin n → X) (r : C) : col x r ∈ shape x :=
  Or.inr ⟨{r}, by simp⟩

theorem shape_good (x : Tuple n) : Good (shape x) := by
  refine ⟨Or.inl rfl, Or.inr ⟨∅, by simp⟩, ?_, ?_⟩
  · rintro s (rfl | ⟨D, rfl⟩) t ht
    · exact Or.inl (empty_inter _)
    rcases ht with rfl | ⟨E, rfl⟩
    · exact Or.inl (inter_empty _)
    exact Or.inr ⟨D ∪ E, by ext; simp only [mem_inter_iff, mem_ofPred_eq, forall_mem_union]⟩
  · intro i j h
    exact x.injective (Subtype.ext (Set.ext fun r => h _ (col_mem_shape x r)))

def color (x : Tuple n) : Color n := ⟨shape x, shape_good x⟩

/-- Binary closure suffices even when the intersection is indexed by infinitely many reals. -/
theorem Good.contains_shape {A : Family n} (h : Good A) (x : Fin n → X)
    (hx : ∀ r, col x r ∈ A) : shape x ⊆ A := by
  have closed (S : Family n) (hs : S ⊆ A) : {i | ∀ s ∈ S, i ∈ s} ∈ A := by
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty => simpa using h.2.1
    | @insert s S _ _ ih =>
      simpa [forall_mem_insert, inter_def] using
        h.2.2.1 s (hs (mem_insert _ _)) _ (ih (Subset.trans (subset_insert _ _) hs))
  rintro s (rfl | ⟨D, rfl⟩)
  · exact h.1
  simpa [forall_mem_image] using closed (col x '' D) (image_subset_iff.mpr fun r _ => hx r)

/-- One distinct real for each pair of a column and a natural number. -/
noncomputable def tag (n : ℕ) : (Set (Fin n) × ℕ) ↪ C := by
  let f := (Countable.exists_injective_nat (Set (Fin n) × ℕ)).choose
  have hf : Function.Injective f := (Countable.exists_injective_nat _).choose_spec
  refine ⟨fun p k => decide (f p = k), fun p q h => hf ?_⟩
  simpa using congrFun h (f q)

def block (s : Set (Fin n)) : Set C := range fun k : ℕ => tag n (s, k)

theorem block_infinite (s : Set (Fin n)) : (block s).Infinite :=
  infinite_range_of_injective fun _ _ h => congrArg Prod.snd ((tag n).injective h)

theorem block_disjoint {s t : Set (Fin n)} (h : s ≠ t) : Disjoint (block s) (block t) := by
  rw [disjoint_left]
  rintro _ ⟨k, rfl⟩ ⟨l, he⟩
  exact h (congrArg Prod.fst ((tag n).injective he.symm))

/-- A block contributes to exactly the positions of its column. Empty contributes nowhere. -/
def rows (A : Color n) (i : Fin n) : X := by
  refine ⟨{r | ∃ s ∈ A.val, i ∈ s ∧ r ∈ block s}, ?_, ?_⟩
  · apply (countable_range (tag n)).mono
    rintro _ ⟨s, _, _, k, rfl⟩
    exact ⟨(s, k), rfl⟩
  · exact (block_infinite univ).mono fun _ hr => ⟨univ, A.property.2.1, mem_univ i, hr⟩

theorem col_block (A : Color n) {s : Set (Fin n)} (hs : s ∈ A.val) {r : C}
    (hr : r ∈ block s) : col (rows A) r = s := by
  ext i
  constructor
  · rintro ⟨t, _, hi, ht⟩
    have e : t = s := by
      by_contra h
      exact disjoint_left.mp (block_disjoint h) ht hr
    exact e ▸ hi
  · exact fun hi => ⟨s, hs, hi, hr⟩

def realize (A : Color n) : Tuple n := by
  refine ⟨rows A, fun i j h => A.property.2.2.2 i j ?_⟩
  intro s hs
  rw [← col_block A hs (r := tag n (s, 0)) ⟨0, rfl⟩]
  change _ ∈ (rows A i).val ↔ _ ∈ (rows A j).val
  rw [h]

/-- Every allowed column actually occurs, including zero, and there are no others. -/
theorem occurrences (A : Color n) : range (col (realize A)) = A.val := by
  apply Subset.antisymm
  · rintro _ ⟨r, rfl⟩
    change col (rows A) r ∈ A.val
    by_cases h : (col (rows A) r).Nonempty
    · obtain ⟨_, s, hs, _, hr⟩ := h
      exact (col_block A hs hr).symm ▸ hs
    · exact (not_nonempty_iff_eq_empty.mp h).symm ▸ A.property.1
  · exact fun s hs => ⟨tag n (s, 0), col_block A hs ⟨0, rfl⟩⟩

theorem fiber_eq_block (A : Color n) {s : Set (Fin n)} (hs : s ∈ A.val) (hne : s ≠ ∅) :
    {r | col (realize A) r = s} = block s := by
  ext r
  refine ⟨fun he => ?_, col_block A hs⟩
  change col (rows A) r = s at he
  obtain ⟨_, t, ht, _, hr⟩ := nonempty_iff_ne_empty.mpr (he ▸ hne : col (rows A) r ≠ ∅)
  exact ((col_block A ht hr).symm.trans he) ▸ hr

theorem shape_realize (A : Color n) : shape (realize A) = A.val := by
  apply Subset.antisymm (A.property.contains_shape _ fun r => occurrences A ▸ mem_range_self r)
  rw [← occurrences A]
  exact range_subset_iff.mpr (col_mem_shape _)

theorem color_surjective (n : ℕ) : Function.Surjective (color (n := n)) :=
  fun A => ⟨realize A, Subtype.ext (shape_realize A)⟩

/-- The two endpoints coincide at zero. At one they exhaust the power set. -/
theorem shape_small (x : Tuple n) (hn : n ≤ 1) : shape x = univ := by
  apply Set.eq_univ_of_forall
  intro s
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · exact Or.inl h
  have h : s = univ := eq_univ_of_forall fun j => (show i = j by omega) ▸ hi
  exact h.symm ▸ (shape_good x).2.1

theorem realizable_iff (A : Family n) :
    Good A ↔ ∃ x : Tuple n, shape x = A ∧ range (col x) = A ∧
      ∀ s ∈ A, s ≠ ∅ → {r | col x r = s}.Countable ∧ {r | col x r = s}.Infinite := by
  constructor
  · intro h
    let a : Color n := ⟨A, h⟩
    refine ⟨realize a, shape_realize a, occurrences a, fun s hs hne => ?_⟩
    rw [fiber_eq_block a hs hne]
    exact ⟨countable_range _, block_infinite _⟩
  · rintro ⟨x, rfl, _⟩
    exact shape_good x

/-! ## Position permutations and unordered inputs -/

scoped instance tupleAction : MulAction (Equiv.Perm (Fin n)) (Tuple n) where
  smul σ x := σ.symm.toEmbedding.trans x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem col_smul (σ : Equiv.Perm (Fin n)) (x : Tuple n) (r : C) :
    col (σ • x) r = σ '' col x r := by
  change σ.symm ⁻¹' col x r = _
  exact (σ.image_eq_preimage_symm _).symm

scoped instance colorAction : MulAction (Equiv.Perm (Fin n)) (Color n) where
  smul σ A := ⟨{s | σ ⁻¹' s ∈ A.val}, by
    refine ⟨A.property.1, A.property.2.1, fun _ hs _ ht =>
      A.property.2.2.1 _ hs _ ht, ?_⟩
    intro i j h
    apply σ.symm.injective
    refine A.property.2.2.2 _ _ fun s hs => h (σ.symm ⁻¹' s) ?_
    change σ ⁻¹' (σ.symm ⁻¹' s) ∈ A.val
    simpa [Set.preimage_preimage] using hs⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem shape_smul (σ : Equiv.Perm (Fin n)) (x : Tuple n) (s : Set (Fin n)) :
    s ∈ shape (σ • x) ↔ σ ⁻¹' s ∈ shape x := by
  simp only [shape, Set.mem_ofPred_eq]
  refine or_congr (σ.surjective.preimage_injective.eq_iff (b := ∅)).symm ?_
  refine exists_congr fun D => ?_
  have h : σ ⁻¹' {i | ∀ r ∈ D, i ∈ col (σ • x) r} = {i | ∀ r ∈ D, i ∈ col x r} := by
    ext i
    simp [col_smul]
  rw [← h, σ.surjective.preimage_injective.eq_iff]

theorem color_smul (σ : Equiv.Perm (Fin n)) (x : Tuple n) :
    color (σ • x) = σ • color x :=
  Subtype.ext (Set.ext (shape_smul σ x))

abbrev Orbit (n : ℕ) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Color n)

def orbit (A : Color n) : Orbit n := Quotient.mk _ A

theorem orbit_eq_iff (A B : Color n) :
    orbit A = orbit B ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ s : Set (Fin n), s ∈ A.val ↔ σ ⁻¹' s ∈ B.val := by
  rw [orbit, orbit, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine exists_congr fun σ => ?_
  rw [eq_comm, Subtype.ext_iff, Set.ext_iff]
  rfl

theorem orbit_surjective (n : ℕ) : Function.Surjective (orbit (n := n)) :=
  Quotient.mk_surjective

theorem range_eq_iff (x y : Tuple n) :
    Set.range x = Set.range y ↔ ∃ σ : Equiv.Perm (Fin n), σ • y = x := by
  constructor
  · intro h
    let e := ((Equiv.ofInjective x x.injective).trans (Set.equivOfEq h)).trans
      (Equiv.ofInjective y y.injective).symm
    exact ⟨e.symm, Function.Embedding.ext fun _ => Equiv.apply_ofInjective_symm y.injective _⟩
  · rintro ⟨σ, rfl⟩
    exact σ.symm.surjective.range_comp y

noncomputable def unordered (S : Set.powersetCard X n) : Orbit n :=
  orbit (color (Function.surjInv (Set.powersetCard.ofFinEmb_surjective n X) S))

theorem unordered_ofFinEmb (x : Tuple n) :
    unordered (Set.powersetCard.ofFinEmb n X x) = orbit (color x) := by
  let y := Function.surjInv (Set.powersetCard.ofFinEmb_surjective n X)
    (Set.powersetCard.ofFinEmb n X x)
  have h : Set.powersetCard.ofFinEmb n X y = Set.powersetCard.ofFinEmb n X x :=
    Function.surjInv_eq _ _
  have he : Set.range y = Set.range x := by
    rw [← Set.powersetCard.coe_ofFinEmb, h, Set.powersetCard.coe_ofFinEmb]
  obtain ⟨σ, hσ⟩ := (range_eq_iff y x).mp he
  change orbit (color y) = _
  rw [← hσ, color_smul]
  exact Quotient.sound ⟨σ, rfl⟩

theorem unordered_eq_iff (x y : Tuple n) :
    unordered (Set.powersetCard.ofFinEmb n X x) = unordered (Set.powersetCard.ofFinEmb n X y) ↔
      ∃ σ : Equiv.Perm (Fin n), shape x = shape (σ • y) := by
  rw [unordered_ofFinEmb, unordered_ofFinEmb, orbit, orbit, Quotient.eq,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine exists_congr fun σ => ?_
  rw [← color_smul, eq_comm, Subtype.ext_iff]
  rfl

theorem unordered_surjective (n : ℕ) : Function.Surjective (unordered (n := n)) := by
  intro u
  obtain ⟨x, rfl⟩ := ((orbit_surjective n).comp (color_surjective n)) u
  exact ⟨_, unordered_ofFinEmb x⟩

/- Lines 437–438, restricted to the two source sets. -/

theorem pair_mem (x : Tuple 2) (s : Set (Fin 2)) :
    s ∈ shape x ↔ ((x 0).val ⊆ (x 1).val → 0 ∈ s → 1 ∈ s) ∧
      ((x 1).val ⊆ (x 0).val → 1 ∈ s → 0 ∈ s) := by
  constructor
  · rintro (rfl | ⟨D, rfl⟩)
    · simp
    exact ⟨fun h a r hr => h (a r hr), fun h a r hr => h (a r hr)⟩
  · rintro ⟨a, b⟩
    by_cases h : 0 ∈ s <;> by_cases k : 1 ∈ s
    · exact Or.inr ⟨∅, Set.ext (Fin.forall_fin_two.mpr (by simp [h, k]))⟩
    · obtain ⟨r, hr, hr'⟩ := Set.not_subset.mp fun p => k (a p h)
      exact Or.inr ⟨{r}, Set.ext (Fin.forall_fin_two.mpr (by simp [h, k, col, hr, hr']))⟩
    · obtain ⟨r, hr, hr'⟩ := Set.not_subset.mp fun p => h (b p k)
      exact Or.inr ⟨{r}, Set.ext (Fin.forall_fin_two.mpr (by simp [h, k, col, hr, hr']))⟩
    · exact Or.inl (Set.ext (Fin.forall_fin_two.mpr (by simp [h, k])))

theorem pair_shape_eq (x y : Tuple 2) :
    shape x = shape y ↔
      ((x 0).val ⊆ (x 1).val ↔ (y 0).val ⊆ (y 1).val) ∧
      ((x 1).val ⊆ (x 0).val ↔ (y 1).val ⊆ (y 0).val) := by
  constructor
  · intro h
    exact ⟨not_iff_not.mp (by simpa [pair_mem] using Set.ext_iff.mp h {0}),
      not_iff_not.mp (by simpa [pair_mem] using Set.ext_iff.mp h {1})⟩
  · rintro ⟨h, k⟩
    exact Set.ext fun s => by rw [pair_mem, pair_mem, h, k]

theorem pair_unordered_eq (x y : Tuple 2) :
    unordered (Set.powersetCard.ofFinEmb 2 X x) = unordered (Set.powersetCard.ofFinEmb 2 X y) ↔
      ((x 0).val ⊆ (x 1).val ∨ (x 1).val ⊆ (x 0).val ↔
        (y 0).val ⊆ (y 1).val ∨ (y 1).val ⊆ (y 0).val) := by
  rw [unordered_eq_iff]
  have ha (z : Tuple 2) : ¬ ((z 0).val ⊆ (z 1).val ∧ (z 1).val ⊆ (z 0).val) :=
    fun h => zero_ne_one (z.injective (Subtype.ext (Set.Subset.antisymm h.1 h.2)))
  have hσ : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  have h : (∃ σ : Equiv.Perm (Fin 2), shape x = shape (σ • y)) ↔
      shape x = shape y ∨ shape x = shape (Equiv.swap (0 : Fin 2) 1 • y) := by
    constructor
    · rintro ⟨σ, eq⟩
      rcases hσ σ with rfl | rfl
      · exact Or.inl (by simpa using eq)
      · exact Or.inr eq
    · rintro (eq | eq)
      · exact ⟨1, by simpa using eq⟩
      · exact ⟨_, eq⟩
  have hs (i : Fin 2) : (Equiv.swap (0 : Fin 2) 1 • y) i = y (Equiv.swap 0 1 i) := rfl
  rw [h, pair_shape_eq, pair_shape_eq, hs, hs, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hx := ha x
  have hy := ha y
  grind only

/-! ## Finite counts

The bit at index x of a truth table tests the family coded by x. These tables use
ordinary natural numbers. The final evaluations reduce in the kernel.
-/

/-- Size of the search space in line 435, before closure and separation. -/
theorem candidate_card (hn : 0 < n) :
    Nat.card {A : Family n // ∅ ∈ A ∧ univ ∈ A} = 2^(2^n - 2) := by
  classical
  let E : Family n := {∅, univ}
  have hE : E.ncard = 2 := ncard_pair (fun h => notMem_empty (⟨0, hn⟩ : Fin n)
    (h.symm ▸ mem_univ _))
  have e : {A : Family n // ∅ ∈ A ∧ univ ∈ A} ≃ ↥(𝒫 (Eᶜ)) :=
    Equiv.subtypeEquiv (⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩ : Family n ≃ Family n) fun A => by
      change _ ↔ Aᶜ ⊆ Eᶜ
      rw [compl_subset_compl]
      simp [E, Set.insert_subset_iff]
  rw [Nat.card_congr e, Nat.card_coe_set_eq, ncard_powerset, ncard_compl, hE]
  simp [Nat.card_eq_fintype_card]

namespace Count

/-- Count the ones in the low `2^k` bits. Split into equal halves and skip zero blocks. -/
def weight : ℕ → ℕ → ℕ
  | 0, v => v % 2
  | k + 1, v =>
    if v = 0 then 0 else
      let d := 2 ^ (2 ^ k)
      weight k (v % d) + weight k (v / d)

theorem weight_eq_card (k v : ℕ) :
    weight k v = Nat.card {x : Fin (2 ^ k) // v.testBit x.val = true} := by
  induction k generalizing v with
  | zero =>
    rw [weight, pow_zero]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;>
      simp [Fin.val_eq_zero, Nat.testBit_zero, h]
  | succ k ih =>
    rw [weight]
    split
    · subst v
      simp
    dsimp only
    rw [ih, ih, ← Nat.card_sum, pow_succ, mul_two]
    refine Nat.card_congr ((Equiv.sumCongr ?_ ?_).trans
      (Equiv.subtypeSum.symm.trans (Equiv.subtypeEquivOfSubtype finSumFinEquiv)))
    · exact Equiv.subtypeEquivRight fun x => by simp
    · exact Equiv.subtypeEquivRight fun x => by simp [Nat.testBit_div_two_pow]

/-- Truth table of the i-th input bit on k-bit words, packed into a natural. -/
def stripe : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i =>
    if i = k then (2^(2^k) - 1) <<< (2^k)
    else let v := stripe k i
         v ||| (v <<< (2^k))

theorem stripe_spec {k i : ℕ} (hi : i < k) (x : ℕ) :
    (stripe k i).testBit x = (decide (x < 2^k) && x.testBit i) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    have d : 2^(k+1) = 2^k + 2^k := by rw [pow_succ, mul_two]
    rw [stripe]
    split
    · subst i
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h : x < 2^k
      · simp [Nat.testBit_lt_two_pow h, Nat.not_le_of_lt h]
      · by_cases hx : x < 2^(k+1)
        · simp [show x ≥ 2^k by omega, show x - 2^k < 2^k by omega, hx,
            Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hx]
        · simp [hx, show ¬ x - 2^k < 2^k by omega]
    · have hik : i < k := by omega
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih hik, ih hik]
      by_cases h : x < 2^k
      · simp [h, show x < 2^(k+1) by omega, Nat.not_le_of_lt h]
      · have e : (x - 2^k).testBit i = x.testBit i := by
          simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using
            (Nat.testBit_two_pow_add_gt hik (x - 2^k)).symm
        simp [h, show x ≥ 2^k by omega, show x - 2^k < 2^k ↔ x < 2^(k+1) by omega, e]

theorem testBit_stripe {k i x : ℕ} (hi : i < k) (hx : x < 2^k) :
    (stripe k i).testBit x = x.testBit i := by
  simp [stripe_spec hi, hx]

/-- Compare the lowest `j` bits for all inputs at once, overriding the running
result exactly when the new most significant bits disagree. -/
def cmp (k : ℕ) (p : Fin k → Fin k) : ℕ → ℕ
  | 0 => 2^(2^k) - 1
  | j + 1 =>
    let u := 2^(2^k) - 1
    let a := stripe k j
    let b := if hj : j < k then stripe k (p ⟨j, hj⟩).val else 0
    ((u ^^^ a) &&& b) ||| ((u ^^^ (a ^^^ b)) &&& cmp k p j)

def leMask (k : ℕ) (p : Fin k → Fin k) : ℕ := cmp k p k

theorem testBit_leMask {k : ℕ} (p : Fin k → Fin k) (x y : Fin (2^k))
    (hy : ∀ i : Fin k, y.val.testBit i.val = x.val.testBit (p i).val) :
    (leMask k p).testBit x.val = true ↔ x ≤ y := by
  suffices h : ∀ j ≤ k, (cmp k p j).testBit x.val = true ↔ x.val % 2^j ≤ y.val % 2^j by
    simpa only [leMask, Fin.le_def, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using h k le_rfl
  intro j hj
  induction j with
  | zero => simp [cmp, x.isLt, Nat.mod_one]
  | succ j ih =>
    have hj' : j < k := hj
    have hx := Nat.mod_lt x.val (Nat.two_pow_pos j)
    have hy' := Nat.mod_lt y.val (Nat.two_pow_pos j)
    have e : x.val.testBit (p ⟨j, hj'⟩).val = y.val.testBit j := (hy ⟨j, hj'⟩).symm
    simp only [cmp, dite_eq_left hj', Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, decide_eq_true x.isLt, testBit_stripe hj' x.isLt,
      testBit_stripe (p ⟨j, hj'⟩).isLt x.isLt, e]
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := y.val), ← Nat.toNat_testBit, ← Nat.toNat_testBit]
    cases x.val.testBit j <;> cases y.val.testBit j <;> simp [ih (by omega)] <;> omega

/-- Enumerate the coordinate action by successive transpositions. -/
def perms (n : ℕ) : List (Equiv.Perm (Fin n)) := permsOfList (List.finRange n)

theorem mem_perms {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ ∈ perms n :=
  mem_permsOfList_of_mem fun i _ => List.mem_finRange i

/-- Choosing the least code in each fiber counts the quotient exactly once. -/
theorem card_min {α β : Type} {k : ℕ} (q : α → β) (hq : Function.Surjective q)
    (f : α → Fin k) (hf : Function.Injective f) :
    Nat.card {a : α // ∀ b : α, q a = q b → f a ≤ f b} = Nat.card β := by
  classical
  refine Nat.card_congr (Equiv.ofBijective (fun a => q a.val) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (hf (le_antisymm (a.property _ h) (b.property _ h.symm)))
  · intro y
    have H : ∃ n : ℕ, ∃ a, q a = y ∧ (f a).val = n := by
      obtain ⟨a, ha⟩ := hq y
      exact ⟨_, a, ha, rfl⟩
    obtain ⟨a, ha, hn⟩ := Nat.find_spec H
    refine ⟨⟨a, fun b h => ?_⟩, ha⟩
    rw [Fin.le_def, hn]
    exact Nat.find_min' H ⟨b, h.symm.trans ha, rfl⟩

abbrev Word (n : ℕ) := Fin (2^n)
variable {k : ℕ}

/-- Bit i records membership of position i. -/
noncomputable def bits (n : ℕ) : Word n ≃ Set (Fin n) := by
  classical
  refine Equiv.ofBijective (fun s => {i | s.val.testBit i.val = true})
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩)
  intro s t h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp h ⟨i, hi⟩)
  · have e := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (s.isLt.trans_le e), Nat.testBit_lt_two_pow (t.isLt.trans_le e)]

noncomputable def decode (n : ℕ) : Word (2^n) ≃ Family n :=
  (bits (2^n)).trans (bits n).setCongr

theorem bit_mem (s : Word n) (x : Word (2^n)) :
    x.val.testBit s.val = true ↔ bits n s ∈ decode n x := by
  change s ∈ bits (2^n) x ↔ _ ∈ (bits n) '' (bits (2^n) x)
  exact ((bits n).injective.mem_set_image).symm

def ones (k : ℕ) := 2^(2^k) - 1
def neg (k m : ℕ) := ones k ^^^ m
def allOf {α : Type} (k : ℕ) (L : List α) (f : α → ℕ) :=
  L.foldr (fun a v => f a &&& v) (ones k)

theorem bit_neg (x : Word k) (m : ℕ) :
    (neg k m).testBit x.val = true ↔ ¬ m.testBit x.val = true := by
  simp [neg, ones, x.isLt]

theorem bit_allOf {α : Type} (x : Word k) (L : List α) (f : α → ℕ) :
    (allOf k L f).testBit x.val = true ↔ ∀ a ∈ L, (f a).testBit x.val = true := by
  induction L with
  | nil => simp [allOf, ones, x.isLt]
  | cons a L ih =>
    change (f a &&& allOf k L f).testBit x.val = true ↔ _
    simp [ih]

def every (k : ℕ) {m : ℕ} (f : Fin m → ℕ) := allOf k (List.finRange m) f

theorem bit_every (x : Word k) {m : ℕ} (f : Fin m → ℕ) :
    (every k f).testBit x.val = true ↔ ∀ a, (f a).testBit x.val = true := by
  simp only [every, bit_allOf, List.mem_finRange, forall_const]

def closed (n : ℕ) :=
  every (2^n) fun s : Word n => every (2^n) fun t : Word n =>
    neg (2^n) (stripe (2^n) s.val &&& stripe (2^n) t.val) ||| stripe (2^n) (s.val &&& t.val)

theorem bit_closed (x : Word (2^n)) :
    (closed n).testBit x.val = true ↔
      ∀ s t, s ∈ decode n x → t ∈ decode n x → s ∩ t ∈ decode n x := by
  simp only [closed, bit_every]
  refine (bits n).forall_congr fun s => (bits n).forall_congr fun t => ?_
  let u : Word n := ⟨s.val &&& t.val, Nat.and_lt_two_pow _ t.isLt⟩
  have e : bits n s ∩ bits n t = bits n u := by
    ext i
    exact (by simp [u] :
      (s.val.testBit i.val = true ∧ t.val.testBit i.val = true) ↔ u.val.testBit i.val = true)
  rw [e, Nat.testBit_or, Bool.or_eq_true, bit_neg, Nat.testBit_and,
    testBit_stripe s.isLt x.isLt, testBit_stripe t.isLt x.isLt,
    testBit_stripe u.isLt x.isLt, Bool.and_eq_true, ← bit_mem, ← bit_mem, ← bit_mem]
  change (¬ (_ ∧ _) ∨ x.val.testBit u.val = true) ↔ _
  grind only

def same (n : ℕ) (i j : Fin n) :=
  every (2^n) fun s : Word n =>
    if s.val.testBit i.val = s.val.testBit j.val then ones (2^n) else neg (2^n) (stripe (2^n) s.val)

theorem bit_same (x : Word (2^n)) (i j : Fin n) :
    (same n i j).testBit x.val = true ↔ ∀ s ∈ decode n x, i ∈ s ↔ j ∈ s := by
  rw [same, bit_every]
  refine (bits n).forall_congr fun s => ?_
  rw [← bit_mem]
  change _ ↔ _ → (s.val.testBit i.val = true ↔ s.val.testBit j.val = true)
  rw [← Bool.eq_iff_iff]
  split
  · simp [ones, x.isLt, *]
  · rw [bit_neg, testBit_stripe s.isLt x.isLt]
    simp [*]

def separated (n : ℕ) :=
  every (2^n) fun i : Fin n => every (2^n) fun j : Fin n =>
    if i = j then ones (2^n) else neg (2^n) (same n i j)

theorem bit_separated (x : Word (2^n)) :
    (separated n).testBit x.val = true ↔
      ∀ i j : Fin n, (∀ s ∈ decode n x, i ∈ s ↔ j ∈ s) → i = j := by
  simp only [separated, bit_every]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  split
  · simp [ones, x.isLt, *]
  · rw [bit_neg, bit_same]
    simp [*]

def ordered (n : ℕ) :=
  stripe (2^n) 0 &&& (stripe (2^n) (2^n - 1) &&& (closed n &&& separated n))

theorem bit_ordered (x : Word (2^n)) :
    (ordered n).testBit x.val = true ↔ Good (decode n x) := by
  let z : Word n := ⟨0, Nat.two_pow_pos _⟩
  let u : Word n := ⟨2^n-1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
  have ez : bits n z = ∅ := by
    ext i
    exact (by simp [z] : z.val.testBit i.val = true ↔ i ∈ (∅ : Set (Fin n)))
  have eu : bits n u = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    exact (by simp [u, i.isLt] : u.val.testBit i.val = true)
  simp only [ordered, Nat.testBit_and, Bool.and_eq_true, bit_closed, bit_separated, Good]
  rw [testBit_stripe (Nat.two_pow_pos n) x.isLt,
    testBit_stripe (Nat.sub_lt (Nat.two_pow_pos n) (by decide : 0 < 1)) x.isLt,
    ← ez, ← eu, ← bit_mem, ← bit_mem]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact and_congr ⟨fun h s hs t => h s t hs, fun h s t hs => h s hs t⟩ Iff.rfl

theorem card_ordered (n : ℕ) : Nat.card (Color n) = weight (2^n) (ordered n) := by
  rw [weight_eq_card]
  exact (Nat.card_congr (Equiv.subtypeEquiv (decode n) bit_ordered)).symm

def pack (L : List (Fin n)) (f : Fin n → Bool) :=
  L.foldr (fun i v => (if f i then 2^i.val else 0) ||| v) 0

theorem bit_pack (L : List (Fin n)) (f : Fin n → Bool) (i : Fin n) :
    (pack L f).testBit i.val = true ↔ i ∈ L ∧ f i = true := by
  induction L with
  | nil => simp [pack]
  | cons a L ih =>
    change ((if f a then 2^a.val else 0) ||| pack L f).testBit i.val = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    by_cases ha : i = a
    · subst a
      cases f i <;> simp
    · simp [ha, Ne.symm ha, apply_ite (fun v : ℕ => v.testBit i.val), Fin.val_inj]

/-- Compute the column preimage under the actual position permutation. -/
def pre (σ : Equiv.Perm (Fin n)) (s : Word n) : Word n :=
  ⟨pack (List.finRange n) (fun i => s.val.testBit (σ i).val) % 2^n,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem bits_pre (σ : Equiv.Perm (Fin n)) (s : Word n) :
    bits n (pre σ s) = σ ⁻¹' bits n s := by
  ext i
  change (pre σ s).val.testBit i.val = true ↔ s.val.testBit (σ i).val = true
  simp [pre, bit_pack, i.isLt]

noncomputable def code (A : Color n) : Word (2^n) := (decode n).symm A.val

theorem bit_code (s : Word n) (A : Color n) :
    (code A).val.testBit s.val = true ↔ bits n s ∈ A.val := by
  rw [bit_mem, code, Equiv.apply_symm_apply]

theorem bit_smul (A : Color n) (σ : Equiv.Perm (Fin n)) (s : Word n) :
    (code (σ • A)).val.testBit s.val = (code A).val.testBit (pre σ s).val := by
  rw [Bool.eq_iff_iff, bit_code, bit_code, bits_pre]
  rfl

def least (n : ℕ) :=
  allOf (2^n) (perms n) fun σ => leMask (2^n) (pre σ)

theorem bit_least (A : Color n) :
    (least n).testBit (code A).val = true ↔ ∀ B : Color n, orbit A = orbit B → code A ≤ code B := by
  rw [least, bit_allOf]
  constructor
  · intro h B hab
    obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin n), σ • A = B := Quotient.exact hab.symm
    exact (testBit_leMask _ _ _ (bit_smul A σ)).mp (h σ (mem_perms σ))
  · intro h σ _
    have he : orbit (σ • A) = orbit A := Quotient.sound ⟨σ, rfl⟩
    exact (testBit_leMask _ _ _ (bit_smul A σ)).mpr (h _ he.symm)

theorem card_orbit (n : ℕ) : Nat.card (Orbit n) = weight (2^n) (ordered n &&& least n) := by
  have hc : Function.Injective (code (n := n)) :=
    fun _ _ h => Subtype.ext ((decode n).symm.injective h)
  rw [← card_min orbit (orbit_surjective n) code hc, weight_eq_card]
  let P := fun A : Family n => (least n).testBit ((decode n).symm A).val = true
  have e : {A : Color n // ∀ B : Color n, orbit A = orbit B → code A ≤ code B} ≃
      {A : Family n // Good A ∧ P A} :=
    (Equiv.subtypeEquivRight (p := fun A : Color n =>
      ∀ B : Color n, orbit A = orbit B → code A ≤ code B) (q := fun A => P A.val)
      (fun A => (bit_least A).symm)).trans (Equiv.subtypeSubtypeEquivSubtypeInter Good P)
  refine (Nat.card_congr e).trans (Nat.card_congr (Equiv.subtypeEquiv (decode n) ?_)).symm
  intro x
  simp only [Nat.testBit_and, Bool.and_eq_true, bit_ordered, P, Equiv.symm_apply_apply]

end Count

/-- Lines 434–436, with arity zero recorded separately from the printed range. -/
theorem palette_card :
    (Nat.card (Color 1), Nat.card (Orbit 1)) = (1, 1) ∧
    (Nat.card (Color 2), Nat.card (Orbit 2)) = (3, 2) ∧
    (Nat.card (Color 3), Nat.card (Orbit 3)) = (35, 10) ∧
    (Nat.card (Color 4), Nat.card (Orbit 4)) = (2039, 138) := by
  simp only [Count.card_ordered, Count.card_orbit]
  decide +kernel

theorem palette_card_zero :
    (Nat.card (Color 0), Nat.card (Orbit 0)) = (1, 1) := by
  rw [Count.card_ordered, Count.card_orbit]
  decide +kernel

end InvariantsUniversality.Palette
