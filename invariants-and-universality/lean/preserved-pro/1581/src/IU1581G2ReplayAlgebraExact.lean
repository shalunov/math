import IU1581G2ReplayCommonExact
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Multiset.Count

section
set_option autoImplicit false

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u v

variable {Y : Type u} {L : Type v} [LieRing L]

def lieAdjoint (a : L) (b : Y → L) : ℕ × Y → L
  | (0,y) => b y
  | (n+1,y) => ⁅a,lieAdjoint a b (n,y)⁆

def treeValues {X : Type u} (gen : X → L) (d : ℕ) : Set L :=
  Set.range (fun t : WeightedLieTree X d => WeightedLieTree.evaluate gen t)

def treeSpan {X : Type u} (gen : X → L) (d : ℕ) : Submodule ℤ L :=
  Submodule.span ℤ (treeValues gen d)

theorem weight_bracket_mem {X : Type u} (gen : X → L) (m n : ℕ)
    {x y : L} (hx : x ∈ treeSpan gen m) (hy : y ∈ treeSpan gen n) :
    ⁅x,y⁆ ∈ treeSpan gen (m+n+1) := by
  let T := treeSpan gen (m+n+1)
  let right (a : L) : L →ₗ[ℤ] L := (LieRingModule.toEnd L L a).toIntLinearMap
  let left (b : L) : L →ₗ[ℤ] L := ((LieRingModule.toEnd L L).flip b).toIntLinearMap
  have ha (a : L) (h : a ∈ treeValues gen m) : treeSpan gen n ≤ T.comap (right a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    obtain ⟨p,rfl⟩ := h
    exact Submodule.subset_span ⟨WeightedLieTree.bracket p q,rfl⟩
  have hxy : treeSpan gen m ≤ T.comap (left y) := by
    apply Submodule.span_le.mpr
    exact fun a h => ha a h hy
  exact hxy hx

theorem adjoint_tree_preserves_weight (a : L) (b : Y → L) {d : ℕ}
    (t : WeightedLieTree (ℕ × Y) d) :
    ⁅a,WeightedLieTree.evaluate (lieAdjoint a b) t⁆ ∈ treeSpan (lieAdjoint a b) d := by
  induction t with
  | atom x =>
      obtain ⟨n,y⟩ := x
      refine Submodule.subset_span ⟨WeightedLieTree.atom (n+1,y),?_⟩
      simp only [WeightedLieTree.evaluate,lieAdjoint]
  | bracket x y hx hy =>
      simp only [WeightedLieTree.evaluate]
      rw [leibniz_lie]
      exact add_mem
        (weight_bracket_mem (lieAdjoint a b) _ _ hx (Submodule.subset_span ⟨y,rfl⟩))
        (weight_bracket_mem (lieAdjoint a b) _ _ (Submodule.subset_span ⟨x,rfl⟩) hy)

theorem adjoint_span_preserves_weight (a : L) (b : Y → L) (d : ℕ)
    {x : L} (hx : x ∈ treeSpan (lieAdjoint a b) d) :
    ⁅a,x⁆ ∈ treeSpan (lieAdjoint a b) d := by
  let f : L →ₗ[ℤ] L := (LieRingModule.toEnd L L a).toIntLinearMap
  have h : treeSpan (lieAdjoint a b) d ≤ (treeSpan (lieAdjoint a b) d).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact adjoint_tree_preserves_weight a b t
  exact h hx

/-- Number of atoms other than the distinguished letter, before eliminating it. -/
def otherAtoms : {d : ℕ} → WeightedLieTree (Option Y) d → ℕ
  | _, .atom none => 0
  | _, .atom (some _) => 1
  | _, .bracket x y => otherAtoms x + otherAtoms y

def fullGenerators (a : L) (b : Y → L) : Option Y → L
  | none => a
  | some y => b y

/-- Lazard elimination on actual bracket trees. A tree with at least one nondistinguished
atom is in the weight determined exactly by their number. Acting by the distinguished
letter increases the shift on a generator, never the count of nondistinguished atoms. -/
theorem exact_tree_elimination (a : L) (b : Y → L) {d : ℕ}
    (t : WeightedLieTree (Option Y) d) :
    if otherAtoms t = 0 then
      WeightedLieTree.evaluate (fullGenerators a b) t ∈ Submodule.span ℤ ({a} : Set L)
    else
      WeightedLieTree.evaluate (fullGenerators a b) t ∈ treeSpan (lieAdjoint a b) (otherAtoms t-1) := by
  induction t with
  | atom x =>
      cases x with
      | none => exact Submodule.mem_span_singleton_self a
      | some y =>
          refine Submodule.subset_span ⟨WeightedLieTree.atom (0,y),?_⟩
          simp only [WeightedLieTree.evaluate,lieAdjoint,fullGenerators]
  | bracket x y hx hy =>
      change (if otherAtoms x + otherAtoms y = 0 then
        ⁅WeightedLieTree.evaluate (fullGenerators a b) x,WeightedLieTree.evaluate (fullGenerators a b) y⁆ ∈
          Submodule.span ℤ ({a} : Set L)
        else
        ⁅WeightedLieTree.evaluate (fullGenerators a b) x,WeightedLieTree.evaluate (fullGenerators a b) y⁆ ∈
          treeSpan (lieAdjoint a b) (otherAtoms x + otherAtoms y-1))
      by_cases hx0 : otherAtoms x = 0
      · rw [ite_eq_left hx0] at hx
        obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hx
        by_cases hy0 : otherAtoms y = 0
        · rw [ite_eq_left hy0] at hy
          obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp hy
          have hxy : otherAtoms x + otherAtoms y = 0 := by omega
          rw [ite_eq_left hxy,← hk,← hl,zsmul_lie,lie_zsmul,lie_self,smul_zero,smul_zero]
          exact Submodule.zero_mem _
        · rw [ite_eq_right hy0] at hy
          have hxy : otherAtoms x + otherAtoms y ≠ 0 := by omega
          rw [ite_eq_right hxy,hx0,Nat.zero_add,← hk,zsmul_lie]
          exact Submodule.smul_mem _ k (adjoint_span_preserves_weight a b _ hy)
      · rw [ite_eq_right hx0] at hx
        by_cases hy0 : otherAtoms y = 0
        · rw [ite_eq_left hy0] at hy
          obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp hy
          have hxy : otherAtoms x + otherAtoms y ≠ 0 := by omega
          rw [ite_eq_right hxy,hy0,Nat.add_zero,← hl,lie_zsmul,
            ← lie_skew (WeightedLieTree.evaluate (fullGenerators a b) x) a]
          exact Submodule.smul_mem _ l (neg_mem (adjoint_span_preserves_weight a b _ hx))
        · rw [ite_eq_right hy0] at hy
          have hxy : otherAtoms x + otherAtoms y ≠ 0 := by omega
          have hdegree :
              (otherAtoms x-1)+(otherAtoms y-1)+1 = otherAtoms x+otherAtoms y-1 := by omega
          rw [ite_eq_right hxy,← hdegree]
          exact weight_bracket_mem (lieAdjoint a b) _ _ hx hy


end InvariantsUniversality.LastLayer1581.Lazard
end

section
set_option autoImplicit false

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u

variable {Y : Type u}

section FreeLift

theorem fullGenerators_freeLie (Y : Type u) :
    fullGenerators (IntegralFreeLie.of ℤ (none : Option Y))
      (fun y => IntegralFreeLie.of ℤ (some y)) = IntegralFreeLie.of ℤ := by
  funext x
  cases x <;> rfl

noncomputable def freeElimination (Y : Type u) :
    IntegralFreeLie ℤ (ℕ × Y) →ₗ⁅ℤ⁆ IntegralFreeLie ℤ (Option Y) :=
  IntegralFreeLie.lift ℤ (lieAdjoint (IntegralFreeLie.of ℤ none) (fun y => IntegralFreeLie.of ℤ (some y)))

theorem freeElimination_eval {d : ℕ} (t : WeightedLieTree (ℕ × Y) d) :
    freeElimination Y (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t) =
      WeightedLieTree.evaluate
        (lieAdjoint (IntegralFreeLie.of ℤ none) (fun y => IntegralFreeLie.of ℤ (some y))) t := by
  induction t with
  | atom x => exact IntegralFreeLie.lift_of_apply _ x
  | bracket x y hx hy =>
      simp only [WeightedLieTree.evaluate,LieHom.map_lie,hx,hy]

/-- Every finite span of trees with a fixed positive number of nondistinguished atoms
lifts into the same count of atoms of the new alphabet. There is no spanning assumption. -/
theorem freeElimination_lifts_fixed_other_count (k : ℕ) (hk : 0 < k)
    (x : IntegralFreeLie ℤ (Option Y))
    (hx : x ∈ Submodule.span ℤ {v | ∃ (d : ℕ) (t : WeightedLieTree (Option Y) d),
      otherAtoms t = k ∧ WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t = v}) :
    ∃ z ∈ treeSpan (IntegralFreeLie.of ℤ) (k-1), freeElimination Y z = x := by
  let a := IntegralFreeLie.of ℤ (none : Option Y)
  let b := fun y : Y => IntegralFreeLie.of ℤ (some y)
  let T := treeSpan (IntegralFreeLie.of ℤ : ℕ × Y → IntegralFreeLie ℤ (ℕ × Y)) (k-1)
  have he : treeSpan (lieAdjoint a b) (k-1) ≤ T.map (freeElimination Y).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact Submodule.mem_map.mpr ⟨WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t,
      Submodule.subset_span ⟨t,rfl⟩,freeElimination_eval t⟩
  have hs :
      Submodule.span ℤ {v | ∃ (d : ℕ) (t : WeightedLieTree (Option Y) d),
        otherAtoms t = k ∧ WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t = v} ≤
      T.map (freeElimination Y).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,t,ht,rfl⟩
    have h := exact_tree_elimination a b t
    rw [ht,ite_eq_right (Nat.ne_of_gt hk),show fullGenerators a b = IntegralFreeLie.of ℤ from
      fullGenerators_freeLie Y] at h
    exact he h
  exact Submodule.mem_map.mp (hs hx)

end FreeLift


end InvariantsUniversality.LastLayer1581.Lazard
end

section
set_option autoImplicit false

noncomputable section

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u

attribute [local instance 100] IntegralWordLie.associativeLieRing
attribute [local instance 10000] IntegralWordLie.associativeLieAlgebra

def treeContent {X : Type u} : {d : ℕ} → WeightedLieTree X d → Multiset X
  | _, .atom x => {x}
  | _, .bracket x y => treeContent x + treeContent y

theorem treeContent_card {X : Type u} {d : ℕ} (t : WeightedLieTree X d) :
    (treeContent t).card = d+1 := by
  induction t with
  | atom x => rfl
  | bracket x y hx hy =>
      simp only [treeContent,Multiset.card_add,hx,hy]
      omega

def wordContent {X : Type u} (w : FreeMonoid X) : Multiset X := ↑(FreeMonoid.toList w)

theorem wordContent_mul {X : Type u} (x y : FreeMonoid X) :
    wordContent (x*y) = wordContent x + wordContent y := rfl

def wordContentSubmodule (X : Type u) (c : Multiset X) : Submodule ℤ (WordAlgebra X) where
  carrier := {p | ∀ w, wordContent w ≠ c → p.coeff w = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy w hw => by
    simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,hx w hw,hy w hw,add_zero]
  smul_mem' := fun a _ hx w hw => by
    simp only [MonoidAlgebra.coeff_smul_apply,hx w hw,smul_zero]

private theorem mul_coefficient_zero_of_content {X : Type u} {c d : Multiset X}
    {p q : WordAlgebra X} (hp : p ∈ wordContentSubmodule X c) (hq : q ∈ wordContentSubmodule X d)
    (w : FreeMonoid X) (hw : wordContent w ≠ c+d) :
    (p*q).coeff w = 0 := by
  classical
  rw [MonoidAlgebra.coeff_mul,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro v hv
  have huc : wordContent u = c := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hu) (hp u h)
  have hvd : wordContent v = d := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hv) (hq v h)
  have huv : u*v ≠ w := by
    intro h
    exact hw (h ▸ (wordContent_mul u v).trans (congrArg₂ (·+·) huc hvd))
  rw [ite_eq_right huv]

theorem integralLieWords_tree_content {X : Type u} {d : ℕ} (t : WeightedLieTree X d) :
    integralLieWords X (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t) ∈
      wordContentSubmodule X (treeContent t) := by
  classical
  induction t with
  | atom x =>
      rw [WeightedLieTree.evaluate,integralLieWords_of]
      intro w hw
      have h : FreeMonoid.of x ≠ w := by
        intro h
        exact hw (h ▸ (rfl : wordContent (FreeMonoid.of x) = treeContent (.atom x)))
      simp only [singleWord,MonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right h]
  | bracket x y hx hy =>
      rw [WeightedLieTree.evaluate,LieHom.map_lie,Ring.lie_def]
      intro w hw
      change wordContent w ≠ treeContent x + treeContent y at hw
      rw [MonoidAlgebra.coeff_sub,Finsupp.sub_apply,
        mul_coefficient_zero_of_content hx hy w hw,
        mul_coefficient_zero_of_content hy hx w (by
          simpa only [add_comm] using hw),sub_zero]

def treeContentValues (X : Type u) (d : ℕ) (c : Multiset X) : Set (IntegralFreeLie ℤ X) :=
  {v | ∃ t : WeightedLieTree X d, treeContent t = c ∧
    WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t = v}

def treeContentSpan (X : Type u) (d : ℕ) (c : Multiset X) : Submodule ℤ (IntegralFreeLie ℤ X) :=
  Submodule.span ℤ (treeContentValues X d c)

theorem integralLieWords_span_content {X : Type u} {d : ℕ} {c : Multiset X}
    {x : IntegralFreeLie ℤ X} (hx : x ∈ treeContentSpan X d c) :
    integralLieWords X x ∈ wordContentSubmodule X c := by
  have h : treeContentSpan X d c ≤ (wordContentSubmodule X c).comap (integralLieWords X).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact ht ▸ integralLieWords_tree_content t
  exact h hx

theorem content_spans_iSup {X : Type u} (d : ℕ) :
    (⨆ c, treeContentSpan X d c) = treeSpan (IntegralFreeLie.of ℤ) d := by
  unfold treeContentSpan treeSpan
  rw [← Submodule.span_iUnion]
  apply congrArg (Submodule.span ℤ)
  ext v
  constructor
  · intro h
    obtain ⟨_,t,_,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact Set.mem_iUnion.mpr ⟨treeContent t,t,rfl,rfl⟩

private def coeffLetterWord {X : Type u} (w : FreeMonoid X) : WordAlgebra X →+ ℤ where
  toFun := fun p => p.coeff w
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An arbitrary finite linear combination at a fixed tree weight splits by exact
letter multisets. A zero associative image implies a zero image for every content part,
without any linear independence assumption on the original free Lie algebra. -/
theorem homogeneous_content_components {X : Type u} {d : ℕ} {x : IntegralFreeLie ℤ X}
    (hx : x ∈ treeSpan (IntegralFreeLie.of ℤ) d) (hzero : integralLieWords X x = 0) :
    ∃ f : Multiset X →₀ IntegralFreeLie ℤ X,
      (∀ c, f c ∈ treeContentSpan X d c ∧ integralLieWords X (f c) = 0) ∧
      (f.sum fun _ z => z) = x := by
  classical
  rw [← content_spans_iSup d] at hx
  obtain ⟨f,hf,hx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  refine ⟨f,fun c => ⟨hf c,?_⟩,hx⟩
  apply (MonoidAlgebra.coeff_eq_zero).mp
  ext w
  simp only [Finsupp.zero_apply]
  by_cases hw : wordContent w = c
  · by_cases hc : c ∈ f.support
    · let F := (coeffLetterWord w).comp (integralLieWords X).toLinearMap.toAddMonoidHom
      have hz : ∑ j ∈ f.support, F (f j) = 0 := by
        rw [← map_sum]
        exact congrArg (coeffLetterWord w) ((congrArg (integralLieWords X) hx).trans hzero)
      rw [Finset.sum_eq_single_of_mem c hc (fun j _ hne => ?_)] at hz
      · exact hz
      · exact integralLieWords_span_content (hf j) w (fun he => hne (he.symm.trans hw))
    · rw [Finsupp.notMem_support_iff.mp hc,map_zero,MonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  · exact integralLieWords_span_content (hf c) w hw


end InvariantsUniversality.LastLayer1581.Lazard
end
end

section
set_option autoImplicit false

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

attribute [local instance 100] IntegralWordLie.associativeLieRing
attribute [local instance 10000] IntegralWordLie.associativeLieAlgebra

variable (I : Type u)

theorem integralLieWords_fixed_length (d : ℕ) {z : IntegralFreeLie ℤ I}
    (hz : z ∈ Lazard.treeSpan (IntegralFreeLie.of ℤ) d) :
    Lazard.integralLieWords I z ∈ exactLengthWords I (d+1) := by
  have h : Lazard.treeSpan (IntegralFreeLie.of ℤ) d ≤
      (exactLengthWords I (d+1)).comap (Lazard.integralLieWords I).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    intro w hw
    have hwt : Lazard.wordContent w ≠ Lazard.treeContent t := by
      intro he
      exact hw ((congrArg Multiset.card he).trans (Lazard.treeContent_card t))
    exact Lazard.integralLieWords_tree_content t w hwt
  exact h hz


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u

variable {Y : Type u}

/-- The distinguished letter is `none`; the other letters are `some y`. A leading
elimination letter is the run `none^n some y`, with no trailing distinguished letter. -/
def leadingWord : List (ℕ × Y) → List (Option Y)
  | [] => []
  | (n,y) :: w => List.replicate n none ++ (some y :: leadingWord w)

def readRuns (carry : ℕ) : List (Option Y) → List (ℕ × Y)
  | [] => []
  | none :: w => readRuns (carry+1) w
  | some y :: w => (carry,y) :: readRuns 0 w

theorem readRuns_replicate (carry n : ℕ) (w : List (Option Y)) :
    readRuns carry (List.replicate n none ++ w) = readRuns (carry+n) w := by
  induction n generalizing carry with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ,List.cons_append,readRuns,ih]
      rw [show carry+1+n = carry+(n+1) by omega]

theorem readRuns_leadingWord (w : List (ℕ × Y)) : readRuns 0 (leadingWord w) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      obtain ⟨n,y⟩ := p
      simp only [leadingWord,readRuns_replicate,Nat.zero_add,readRuns,ih]

theorem leadingWord_injective : Function.Injective (leadingWord (Y:=Y)) :=
  (show Function.LeftInverse (readRuns 0) leadingWord from readRuns_leadingWord).injective

/-- Each coefficient term of an elimination generator can move some of its
distinguished letters from the beginning to the end. -/
structure Shift (Y : Type u) where
  count : ℕ
  label : Y
  moved : ℕ
  moved_le : moved ≤ count

def shiftWord : List (Shift Y) → List (Option Y)
  | [] => []
  | s :: t => List.replicate (s.count-s.moved) none ++
      (some s.label :: (List.replicate s.moved none ++ shiftWord t))

def leadingRuns (t : List (Shift Y)) : List (ℕ × Y) :=
  t.map (fun s => (s.count,s.label))

def shiftedRuns (carry : ℕ) : List (Shift Y) → List (ℕ × Y)
  | [] => []
  | s :: t => (carry + (s.count-s.moved),s.label) :: shiftedRuns s.moved t

theorem readRuns_shiftWord (carry : ℕ) (t : List (Shift Y)) :
    readRuns carry (shiftWord t) = shiftedRuns carry t := by
  induction t generalizing carry with
  | nil => rfl
  | cons s t ih =>
      simp only [shiftWord,readRuns_replicate,readRuns,Nat.zero_add,ih,shiftedRuns]

theorem shiftedRuns_preserves_labels (carry : ℕ) (t : List (Shift Y)) :
    (shiftedRuns carry t).map Prod.snd = (leadingRuns t).map Prod.snd := by
  induction t generalizing carry with
  | nil => rfl
  | cons s t ih =>
      simp only [shiftedRuns,leadingRuns,List.map_cons]
      exact congrArg (List.cons s.label) (ih s.moved)

theorem shiftWord_of_zero_movement (t : List (Shift Y))
    (h : ∀ s ∈ t, s.moved = 0) : shiftWord t = leadingWord (leadingRuns t) := by
  induction t with
  | nil => rfl
  | cons s t ih =>
      have hs := h s (List.mem_cons_self)
      have ht : ∀ q ∈ t, q.moved = 0 := fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [shiftWord,leadingRuns,List.map_cons,leadingWord,hs,Nat.sub_zero,
        List.replicate_zero,List.nil_append,ih ht]

/-- A nonleading product term is strictly smaller in the read sequence of gaps
between other letters. The first nonzero movement decreases its preceding gap;
later shifts and the final distinguished run do not affect this comparison. -/
theorem shiftWord_gaps_strict (t : List (Shift Y)) (h : ∃ s ∈ t, 0 < s.moved) :
    List.Lex (· < ·) ((readRuns 0 (shiftWord t)).map Prod.fst)
      ((leadingRuns t).map Prod.fst) := by
  rw [readRuns_shiftWord]
  induction t with
  | nil => obtain ⟨s,hs,_⟩ := h; exact (List.not_mem_nil hs).elim
  | cons s t ih =>
      by_cases hs : s.moved = 0
      · have ht : ∃ q ∈ t, 0 < q.moved := by
          obtain ⟨q,hq,hp⟩ := h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact (Nat.lt_irrefl 0 (hs ▸ hp)).elim
          · exact ⟨q,hq,hp⟩
        simpa only [shiftedRuns,leadingRuns,List.map_cons,Nat.zero_add,hs,Nat.sub_zero] using
          (List.Lex.cons (a:=s.count) (ih ht))
      · simp only [shiftedRuns,leadingRuns,List.map_cons,Nat.zero_add]
        apply List.Lex.rel
        have hm := s.moved_le
        omega


end InvariantsUniversality.LastLayer1581.Lazard
end

section
set_option autoImplicit false

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u v

variable {Y : Type u}

abbrev SignedShift (Y : Type u) := ℤ × Shift Y

def leadingShift (n : ℕ) (y : Y) : SignedShift Y := (1,⟨n,y,0,Nat.zero_le n⟩)

def front (x : SignedShift Y) : SignedShift Y :=
  (x.1,⟨x.2.count+1,x.2.label,x.2.moved,x.2.moved_le.trans (Nat.le_succ _)⟩)

def back (x : SignedShift Y) : SignedShift Y :=
  (-x.1,⟨x.2.count+1,x.2.label,x.2.moved+1,Nat.succ_le_succ x.2.moved_le⟩)

/-- Exact signed occurrences, prior to combining equal terms. Recursing by left and
right multiplication avoids requiring a binomial division or a characteristic assumption. -/
def adjointTerms : ℕ → Y → List (SignedShift Y)
  | 0, y => [leadingShift 0 y]
  | n+1, y => (adjointTerms n y).map front ++ (adjointTerms n y).map back

def keepLeading (s : SignedShift Y) : Bool := decide (s.2.moved = 0)

theorem adjointTerms_labels_counts (n : ℕ) (y : Y) {s : SignedShift Y}
    (h : s ∈ adjointTerms n y) : s.2.count = n ∧ s.2.label = y := by
  induction n generalizing s with
  | zero =>
      simp only [adjointTerms,List.mem_singleton] at h
      subst s
      exact ⟨rfl,rfl⟩
  | succ n ih =>
      simp only [adjointTerms,List.mem_append,List.mem_map] at h
      rcases h with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
      · exact ⟨congrArg Nat.succ (ih hx).1,(ih hx).2⟩
      · exact ⟨congrArg Nat.succ (ih hx).1,(ih hx).2⟩

/-- There is precisely one zero-movement occurrence, with coefficient +1. -/
theorem adjointTerms_leading (n : ℕ) (y : Y) :
    (adjointTerms n y).filter keepLeading = [leadingShift n y] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hf : keepLeading ∘ (front (Y:=Y)) = keepLeading := rfl
      have hb : (adjointTerms n y).filter (keepLeading ∘ back) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x _
        simp [Function.comp_apply,keepLeading,back]
      rw [adjointTerms,List.filter_append,List.filter_map,List.filter_map,hf,hb,ih]
      rfl

section RingExpansion

variable {A : Type v} [Ring A] (a : A) (b : Y → A)

def associativeAdjoint : ℕ → Y → A
  | 0, y => b y
  | n+1, y => a * associativeAdjoint n y - associativeAdjoint n y * a

def adjointTermValue (s : SignedShift Y) : A :=
  s.1 • (a ^ (s.2.count-s.2.moved) * b s.2.label * a ^ s.2.moved)

theorem adjointTermValue_front (s : SignedShift Y) :
    adjointTermValue a b (front s) = a * adjointTermValue a b s := by
  have ht : s.2.count+1-s.2.moved = (s.2.count-s.2.moved)+1 := by
    have h := s.2.moved_le
    omega
  have hm (z : ℤ) (x : A) : a * (z • x) = z • (a * x) :=
    (AddMonoidHom.mulLeft a).map_zsmul z x
  simp only [adjointTermValue,front,ht,pow_succ',hm,mul_assoc]

theorem adjointTermValue_back (s : SignedShift Y) :
    adjointTermValue a b (back s) = -(adjointTermValue a b s * a) := by
  have ht : s.2.count+1-(s.2.moved+1) = s.2.count-s.2.moved := by omega
  have hm (z : ℤ) (x : A) : (z • x) * a = z • (x * a) :=
    (AddMonoidHom.mulRight a).map_zsmul z x
  simp only [adjointTermValue,back,ht,pow_succ,neg_zsmul,hm,mul_assoc]

private theorem list_sum_map_neg {α : Type*} (t : List α) (f : α → A) :
    (t.map (fun x => -f x)).sum = -(t.map f).sum := by
  induction t with
  | nil => simp only [List.map_nil,List.sum_nil,neg_zero]
  | cons x t ih => simp only [List.map_cons,List.sum_cons,ih,neg_add]

theorem associativeAdjoint_exact_expansion (n : ℕ) (y : Y) :
    associativeAdjoint a b n y =
      ((adjointTerms n y).map (adjointTermValue a b)).sum := by
  induction n with
  | zero =>
      simp only [associativeAdjoint,adjointTerms,leadingShift,adjointTermValue,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Nat.sub_zero,pow_zero,one_mul,mul_one,one_zsmul,add_zero]
  | succ n ih =>
      simp only [associativeAdjoint,adjointTerms,ih,List.map_append,List.sum_append,List.map_map]
      have hf : adjointTermValue a b ∘ front = fun s => a * adjointTermValue a b s :=
        funext (adjointTermValue_front a b)
      have hb : adjointTermValue a b ∘ back = fun s => -(adjointTermValue a b s * a) :=
        funext (adjointTermValue_back a b)
      rw [hf,hb,List.sum_map_mul_left,list_sum_map_neg,List.sum_map_mul_right,sub_eq_add_neg]

end RingExpansion


end InvariantsUniversality.LastLayer1581.Lazard
end

section
set_option autoImplicit false

noncomputable section

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u

variable {Y : Type u}

abbrev ProductTerm (Y : Type u) := ℤ × List (Shift Y)

def productPush (s : SignedShift Y) (t : ProductTerm Y) : ProductTerm Y :=
  (s.1*t.1,s.2 :: t.2)

def productTerms : List (ℕ × Y) → List (ProductTerm Y)
  | [] => [(1,[])]
  | (n,y) :: w => (adjointTerms n y).flatMap (fun s => (productTerms w).map (productPush s))

def productLeading (w : List (ℕ × Y)) : ProductTerm Y :=
  (1,w.map (fun a => (leadingShift a.1 a.2).2))

def productKeepLeading (p : ProductTerm Y) : Bool := p.2.all (fun s => decide (s.moved = 0))

theorem productTerms_runs (w : List (ℕ × Y)) {p : ProductTerm Y} (hp : p ∈ productTerms w) :
    leadingRuns p.2 = w := by
  induction w generalizing p with
  | nil =>
      simp only [productTerms,List.mem_singleton] at hp
      subst p
      rfl
  | cons a w ih =>
      obtain ⟨n,y⟩ := a
      simp only [productTerms,List.mem_flatMap,List.mem_map] at hp
      obtain ⟨s,hs,t,ht,rfl⟩ := hp
      obtain ⟨hn,hy⟩ := adjointTerms_labels_counts n y hs
      simp only [productPush,leadingRuns,List.map_cons,hn,hy]
      exact congrArg (List.cons (n,y)) (ih ht)

private theorem list_filter_product {α β γ : Type*} (xs : List α) (ys : List β)
    (f : α → β → γ) (p : γ → Bool) (q : α → Bool) (r : β → Bool)
    (h : ∀ a b, p (f a b) = (q a && r b)) :
    ((xs.flatMap (fun a => ys.map (f a))).filter p) =
      (xs.filter q).flatMap (fun a => (ys.filter r).map (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      by_cases ha : q a <;>
        simp [List.flatMap_cons,List.filter_map,Function.comp_def,h,ha,ih]

theorem productTerms_filter_leading (w : List (ℕ × Y)) :
    (productTerms w).filter productKeepLeading = [productLeading w] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      obtain ⟨n,y⟩ := a
      calc
        _ = [productPush (leadingShift n y) (productLeading w)] := by
          rw [productTerms,list_filter_product _ _ productPush productKeepLeading keepLeading
            productKeepLeading (fun _ _ => rfl),adjointTerms_leading,ih]
          rfl
        _ = _ := rfl

theorem productLeading_runs (w : List (ℕ × Y)) : leadingRuns (productLeading w).2 = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      simp only [leadingRuns,productLeading,leadingShift,List.map_cons]
      exact congrArg (List.cons (a.1,a.2)) ih

theorem productLeading_word (w : List (ℕ × Y)) :
    shiftWord (productLeading w).2 = leadingWord w := by
  rw [shiftWord_of_zero_movement,productLeading_runs]
  intro s hs
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs
  rfl

def distinguishedWord : WordAlgebra (Option Y) := singleWord (FreeMonoid.of none)

def otherWord (y : Y) : WordAlgebra (Option Y) := singleWord (FreeMonoid.of (some y))

def signedWordPolynomial (p : ProductTerm Y) : WordAlgebra (Option Y) :=
  MonoidAlgebra.single (FreeMonoid.ofList (shiftWord p.2)) p.1

private theorem distinguished_pow (n : ℕ) :
    (distinguishedWord (Y:=Y))^n = singleWord (FreeMonoid.ofList (List.replicate n none)) := by
  induction n with
  | zero => exact MonoidAlgebra.one_def
  | succ n ih =>
      rw [pow_succ',ih,List.replicate_succ]
      exact MonoidAlgebra.single_mul_single _ _ _ _

private theorem signedWordPolynomial_single (s : SignedShift Y) :
    adjointTermValue (distinguishedWord (Y:=Y)) otherWord s = signedWordPolynomial (s.1,[s.2]) := by
  simp only [adjointTermValue,distinguished_pow,otherWord,singleWord,
    MonoidAlgebra.single_mul_single,mul_one,MonoidAlgebra.smul_single,smul_eq_mul,
    signedWordPolynomial,shiftWord,List.append_nil,FreeMonoid.of,
    ← FreeMonoid.ofList_append,List.append_assoc,List.singleton_append]

theorem signedWordPolynomial_push (s : SignedShift Y) (p : ProductTerm Y) :
    signedWordPolynomial (productPush s p) =
    signedWordPolynomial (s.1,[s.2]) * signedWordPolynomial p := by
  rw [signedWordPolynomial,signedWordPolynomial,signedWordPolynomial,MonoidAlgebra.single_mul_single]
  apply congrArg (fun w => MonoidAlgebra.single w (s.1*p.1))
  rw [← FreeMonoid.ofList_append]
  simp only [productPush,shiftWord,List.append_nil,List.append_assoc,List.cons_append]

/-- Substitute the actual associative adjoint polynomial for each letter of a free
word of the elimination alphabet. -/
def expandedAdjointWord : List (ℕ × Y) → WordAlgebra (Option Y)
  | [] => 1
  | (n,y) :: w => associativeAdjoint distinguishedWord otherWord n y * expandedAdjointWord w

private theorem list_sum_flatMap_value {α β A : Type*} [AddMonoid A]
    (xs : List α) (f : α → List β) (v : β → A) :
    ((xs.flatMap f).map v).sum = (xs.map (fun x => ((f x).map v).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem expandedAdjointWord_exact (w : List (ℕ × Y)) :
    expandedAdjointWord w = ((productTerms w).map signedWordPolynomial).sum := by
  induction w with
  | nil => simpa only [expandedAdjointWord,productTerms,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,signedWordPolynomial,shiftWord,FreeMonoid.ofList_nil] using
      (MonoidAlgebra.one_def : (1 : WordAlgebra (Option Y)) = _)
  | cons a w ih =>
      obtain ⟨n,y⟩ := a
      rw [expandedAdjointWord,productTerms,list_sum_flatMap_value,associativeAdjoint_exact_expansion,ih]
      have hf : adjointTermValue (distinguishedWord (Y:=Y)) otherWord =
          fun s => signedWordPolynomial (s.1,[s.2]) :=
        funext signedWordPolynomial_single
      have hinner (s : SignedShift Y) :
          (((productTerms w).map (productPush s)).map signedWordPolynomial).sum =
            signedWordPolynomial (s.1,[s.2]) * ((productTerms w).map signedWordPolynomial).sum := by
        have hs : signedWordPolynomial ∘ productPush s =
            fun p => signedWordPolynomial (s.1,[s.2]) * signedWordPolynomial p :=
          funext (signedWordPolynomial_push s)
        rw [List.map_map,hs,List.sum_map_mul_left]
      rw [hf,funext hinner,List.sum_map_mul_right]


end InvariantsUniversality.LastLayer1581.Lazard
end
end

section
set_option autoImplicit false

open scoped BigOperators Classical

noncomputable section

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u

variable {Y : Type u}

def gapKey (v : List (ℕ × Y)) : List ℕ := v.map Prod.fst

private def leadingCoeff (v : List (ℕ × Y)) : WordAlgebra (Option Y) →ₗ[ℤ] ℤ :=
  (Finsupp.lapply (FreeMonoid.ofList (leadingWord v))).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

private theorem leadingCoeff_signed (v : List (ℕ × Y)) (p : ProductTerm Y) :
    leadingCoeff v (signedWordPolynomial p) =
      if shiftWord p.2 = leadingWord v then p.1 else 0 := by
  classical
  change (MonoidAlgebra.single (FreeMonoid.ofList (shiftWord p.2)) p.1).coeff
    (FreeMonoid.ofList (leadingWord v)) = _
  simp only [MonoidAlgebra.coeff_single,Finsupp.single_apply,Equiv.apply_eq_iff_eq]

private theorem sum_filter_only {α : Type*} (l : List α) (p : α → Bool) (v : α → ℤ)
    (h : ∀ a ∈ l, p a = false → v a = 0) :
    (l.map v).sum = ((l.filter p).map v).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      have ht : ∀ a ∈ l, p a = false → v a = 0 :=
        fun a ha hpa => h a (List.mem_cons_of_mem _ ha) hpa
      cases hx : p x with
      | false =>
          rw [List.filter_cons_of_neg (p:=p) (a:=x) (by simp [hx])]
          simp only [List.map_cons,List.sum_cons,h x List.mem_cons_self hx,zero_add,ih ht]
      | true =>
          rw [List.filter_cons_of_pos (p:=p) (a:=x) hx]
          simp only [List.map_cons,List.sum_cons,ih ht]

/-- At or above a word's own gap key the actual coefficient is purely diagonal.
Equal gap keys for different ordered label strings do not introduce ties. -/
theorem expandedAdjointWord_monic (v w : List (ℕ × Y)) (h : gapKey w ≤ gapKey v) :
    leadingCoeff v (expandedAdjointWord w) = if w = v then 1 else 0 := by
  classical
  let S := productTerms w
  let F := fun p => leadingCoeff v (signedWordPolynomial p)
  have hz (p : ProductTerm Y) (hp : p ∈ S) (hnot : productKeepLeading p = false) : F p = 0 := by
    change leadingCoeff v (signedWordPolynomial p) = 0
    rw [leadingCoeff_signed]
    apply ite_eq_right
    intro he
    have hr := productTerms_runs w hp
    have hpos : ∃ s ∈ p.2, 0 < s.moved := by
      obtain ⟨s,hs,hm⟩ := List.all_eq_false.mp hnot
      exact ⟨s,hs,Nat.pos_of_ne_zero (fun hz => hm (decide_eq_true hz))⟩
    have hlt := shiftWord_gaps_strict p.2 hpos
    rw [he,readRuns_leadingWord,hr] at hlt
    exact (not_lt_of_ge h) (show gapKey v < gapKey w from hlt)
  calc
    _ = (S.map F).sum := by
      rw [expandedAdjointWord_exact]
      exact (List.sum_map_hom S signedWordPolynomial (leadingCoeff v)).symm
    _ = ((S.filter productKeepLeading).map F).sum := sum_filter_only S productKeepLeading F hz
    _ = _ := by
      rw [show S = productTerms w from rfl,productTerms_filter_leading]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      change leadingCoeff v (signedWordPolynomial (productLeading w)) = _
      rw [leadingCoeff_signed,productLeading_word]
      by_cases he : w = v
      · have hw : leadingWord w = leadingWord v := congrArg leadingWord he
        rw [ite_eq_left hw,ite_eq_left he]
        rfl
      · have hw : leadingWord w ≠ leadingWord v := fun hv => he (leadingWord_injective hv)
        rw [ite_eq_right hw,ite_eq_right he]

theorem expandedAdjointWord_append (x y : List (ℕ × Y)) :
    expandedAdjointWord (x++y) = expandedAdjointWord x * expandedAdjointWord y := by
  induction x with
  | nil => simp only [List.nil_append,expandedAdjointWord,one_mul]
  | cons a x ih =>
      obtain ⟨n,y'⟩ := a
      simp only [List.cons_append,expandedAdjointWord,ih,mul_assoc]

def adjointMonoidSubstitution : FreeMonoid (ℕ × Y) →* WordAlgebra (Option Y) where
  toFun w := expandedAdjointWord (FreeMonoid.toList w)
  map_one' := rfl
  map_mul' x y := by rw [FreeMonoid.toList_mul,expandedAdjointWord_append]

def adjointWordSubstitution : WordAlgebra (ℕ × Y) →ₐ[ℤ] WordAlgebra (Option Y) :=
  MonoidAlgebra.lift ℤ (WordAlgebra (Option Y)) (FreeMonoid (ℕ × Y)) adjointMonoidSubstitution

theorem adjointWordSubstitution_on (n : ℕ) (y : Y) :
    adjointWordSubstitution (singleWord (FreeMonoid.of (n,y))) =
      associativeAdjoint distinguishedWord otherWord n y := by
  rw [singleWord,adjointWordSubstitution,MonoidAlgebra.lift_single]
  change (1 : ℤ) • expandedAdjointWord (FreeMonoid.toList (FreeMonoid.of (n,y))) = _
  rw [FreeMonoid.toList_of,expandedAdjointWord,one_smul]
  change _ * (1 : WordAlgebra (Option Y)) = _
  exact mul_one _

/-- The integral substitution of all literal iterated adjoints into the free
associative word algebra is injective. This is the triangular half of elimination. -/
theorem adjointWordSubstitution_injective :
    Function.Injective (adjointWordSubstitution (Y:=Y)) := by
  classical
  apply (injective_iff_map_eq_zero (adjointWordSubstitution (Y:=Y))).mpr
  intro p hp
  by_contra hnonzero
  have hs : p.coeff.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hnonzero (MonoidAlgebra.coeff_eq_zero.mp (Finsupp.support_eq_empty.mp h)))
  let key := fun w : FreeMonoid (ℕ × Y) => gapKey (FreeMonoid.toList w)
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image p.coeff.support key hs
  let read := leadingCoeff (FreeMonoid.toList i)
  have hz : ∑ w ∈ p.coeff.support, p.coeff w *
      read (expandedAdjointWord (FreeMonoid.toList w)) = 0 := by
    have hf := congrArg read hp
    have hvalue (w : FreeMonoid (ℕ × Y)) :
        adjointMonoidSubstitution w = expandedAdjointWord (FreeMonoid.toList w) := rfl
    simpa only [adjointWordSubstitution,MonoidAlgebra.lift_apply,Finsupp.sum,map_sum,map_smul,
      map_zero,smul_eq_mul,hvalue] using hf
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hne => ?_)] at hz
  · have he := expandedAdjointWord_monic (FreeMonoid.toList i) (FreeMonoid.toList i) le_rfl
    rw [ite_eq_left rfl] at he
    have hi' : read (expandedAdjointWord (FreeMonoid.toList i)) = 1 := he
    rw [hi',mul_one] at hz
    exact (Finsupp.mem_support_iff.mp hi) hz
  · have he := expandedAdjointWord_monic (FreeMonoid.toList i) (FreeMonoid.toList j) (hmax j hj)
    have hd : FreeMonoid.toList j ≠ FreeMonoid.toList i := fun ht => hne (FreeMonoid.toList.injective ht)
    rw [ite_eq_right hd] at he
    exact congrArg (fun z => p.coeff j * z) he |>.trans (mul_zero _)


end InvariantsUniversality.LastLayer1581.Lazard
end
end

section
set_option autoImplicit false

noncomputable section

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u

attribute [local instance 100] IntegralWordLie.associativeLieRing
attribute [local instance 10000] IntegralWordLie.associativeLieAlgebra

variable {X Y : Type u}

def mapLieTree (f : X → Y) : {d : ℕ} → WeightedLieTree X d → WeightedLieTree Y d
  | _, .atom x => .atom (f x)
  | _, .bracket p q => .bracket (mapLieTree f p) (mapLieTree f q)

def relabelFreeLie (f : X → Y) : IntegralFreeLie ℤ X →ₗ⁅ℤ⁆ IntegralFreeLie ℤ Y :=
  IntegralFreeLie.lift ℤ (fun x => IntegralFreeLie.of ℤ (f x))

theorem relabelFreeLie_of (f : X → Y) (x : X) :
    relabelFreeLie f (IntegralFreeLie.of ℤ x) = IntegralFreeLie.of ℤ (f x) :=
  IntegralFreeLie.lift_of_apply _ x

theorem relabelFreeLie_leftInverse (e : X ≃ Y) :
    Function.LeftInverse (relabelFreeLie e.symm) (relabelFreeLie e) := by
  have h : (relabelFreeLie e.symm).comp (relabelFreeLie e) = LieHom.id := by
    apply IntegralFreeLie.hom_ext
    intro x
    change relabelFreeLie e.symm (relabelFreeLie e (IntegralFreeLie.of ℤ x)) =
      IntegralFreeLie.of ℤ x
    rw [relabelFreeLie_of,relabelFreeLie_of,Equiv.symm_apply_apply]
  intro x
  exact DFunLike.congr_fun h x

theorem mapLieTree_eval (f : X → Y) {d : ℕ} (t : WeightedLieTree X d) :
    relabelFreeLie f (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t) =
    WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) (mapLieTree f t) := by
  induction t with
  | atom x => exact relabelFreeLie_of f x
  | bracket x y hx hy => simp only [WeightedLieTree.evaluate,LieHom.map_lie,mapLieTree,hx,hy]

def relabelWord (f : X → Y) : WordAlgebra X →ₐ[ℤ] WordAlgebra Y :=
  MonoidAlgebra.mapDomainAlgHom ℤ ℤ (FreeMonoid.map f)

theorem relabelWord_single (f : X → Y) (x : X) :
    relabelWord f (singleWord (FreeMonoid.of x)) = singleWord (FreeMonoid.of (f x)) := by
  change MonoidAlgebra.mapDomain (FreeMonoid.map f) (MonoidAlgebra.single (FreeMonoid.of x) (1 : ℤ)) = _
  rw [MonoidAlgebra.mapDomain_single,FreeMonoid.map_of]
  rfl


theorem relabel_word_square (f : X → Y) :
    (integralLieWords Y).comp (relabelFreeLie f) =
      (IntegralWordLie.asLieHom (relabelWord f)).comp (integralLieWords X) := by
  apply IntegralFreeLie.hom_ext
  intro x
  change integralLieWords Y (relabelFreeLie f (IntegralFreeLie.of ℤ x)) =
    relabelWord f (integralLieWords X (IntegralFreeLie.of ℤ x))
  calc
    _ = integralLieWords Y (IntegralFreeLie.of ℤ (f x)) :=
      congrArg (integralLieWords Y) (relabelFreeLie_of f x)
    _ = singleWord (FreeMonoid.of (f x)) := integralLieWords_of (f x)
    _ = relabelWord f (singleWord (FreeMonoid.of x)) := (relabelWord_single f x).symm
    _ = _ := congrArg (relabelWord f) (integralLieWords_of x).symm

theorem integralLieWords_relabel_zero (f : X → Y) (x : IntegralFreeLie ℤ X)
    (h : integralLieWords X x = 0) : integralLieWords Y (relabelFreeLie f x) = 0 := by
  have hf := DFunLike.congr_fun (relabel_word_square f) x
  exact hf.trans (by rw [LieHom.comp_apply,h,map_zero])

theorem relabel_otherAtoms [DecidableEq X] (a : X) {d : ℕ} (t : WeightedLieTree X d) :
    otherAtoms (mapLieTree (Equiv.optionSubtypeNe a).symm t) =
      (treeContent t).countP (fun x => x ≠ a) := by
  induction t with
  | atom b =>
      by_cases hb : b = a
      · subst b
        calc
          _ = 0 := by simp [mapLieTree,otherAtoms]
          _ = _ := by
            change 0 = Multiset.countP (fun x : X => x ≠ a) (a ::ₘ 0)
            rw [Multiset.countP_cons_of_neg (p:=fun x : X => x ≠ a) (0 : Multiset X)
                (show ¬ (a ≠ a) from fun h => h rfl),
              Multiset.countP_zero]
      · calc
          _ = 1 := by simp [mapLieTree,otherAtoms,Equiv.optionSubtypeNe_symm_of_ne hb]
          _ = _ := by
            change 1 = Multiset.countP (fun x : X => x ≠ a) (b ::ₘ 0)
            rw [Multiset.countP_cons_of_pos (p:=fun x : X => x ≠ a) (0 : Multiset X) hb,Multiset.countP_zero]
  | bracket x y hx hy => simp only [mapLieTree,otherAtoms,treeContent,Multiset.countP_add,hx,hy]

section EliminationSquare

variable (Y : Type u)

theorem elimination_generator_word (n : ℕ) (y : Y) :
    integralLieWords (Option Y)
      (lieAdjoint (IntegralFreeLie.of ℤ none) (fun t => IntegralFreeLie.of ℤ (some t)) (n,y)) =
    associativeAdjoint distinguishedWord otherWord n y := by
  induction n with
  | zero =>
      rw [lieAdjoint,associativeAdjoint]
      exact integralLieWords_of (some y)
  | succ n ih =>
      simp only [lieAdjoint,LieHom.map_lie,integralLieWords_of,ih,Ring.lie_def,distinguishedWord,
        associativeAdjoint]

/-- The actual associative substitution and actual free Lie elimination commute. -/
theorem word_elimination_square :
    (integralLieWords (Option Y)).comp (freeElimination Y) =
      (IntegralWordLie.asLieHom (adjointWordSubstitution (Y:=Y))).comp (integralLieWords (ℕ × Y)) := by
  apply IntegralFreeLie.hom_ext
  rintro ⟨n,y⟩
  change integralLieWords (Option Y) (freeElimination Y (IntegralFreeLie.of ℤ (n,y))) =
    adjointWordSubstitution (Y:=Y) (integralLieWords (ℕ × Y) (IntegralFreeLie.of ℤ (n,y)))
  have hgen : freeElimination Y (IntegralFreeLie.of ℤ (n,y)) =
      lieAdjoint (IntegralFreeLie.of ℤ none) (fun t => IntegralFreeLie.of ℤ (some t)) (n,y) :=
    IntegralFreeLie.lift_of_apply _ _
  rw [hgen,elimination_generator_word,integralLieWords_of,adjointWordSubstitution_on]

theorem integralLieWords_elimination_zero (z : IntegralFreeLie ℤ (ℕ × Y))
    (hz : integralLieWords (Option Y) (freeElimination Y z) = 0) :
    integralLieWords (ℕ × Y) z = 0 := by
  apply adjointWordSubstitution_injective (Y:=Y)
  exact (DFunLike.congr_fun (word_elimination_square Y) z).symm.trans (hz.trans (map_zero _).symm)

end EliminationSquare


end InvariantsUniversality.LastLayer1581.Lazard
end
end

section
set_option autoImplicit false

noncomputable section

namespace InvariantsUniversality.LastLayer1581.Lazard

universe u

attribute [local instance 100] IntegralWordLie.associativeLieRing
attribute [local instance 10000] IntegralWordLie.associativeLieAlgebra

private theorem generators_of_option (Y : Type u) :
    fullGenerators (IntegralFreeLie.of ℤ (none : Option Y))
      (fun y => IntegralFreeLie.of ℤ (some y)) = IntegralFreeLie.of ℤ := by
  funext x
  cases x <;> rfl

private theorem marked_line_kernel {Y : Type u} {z : IntegralFreeLie ℤ (Option Y)}
    (h : z ∈ Submodule.span ℤ ({IntegralFreeLie.of ℤ none} : Set (IntegralFreeLie ℤ (Option Y))))
    (hz : integralLieWords (Option Y) z = 0) : z = 0 := by
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp h
  have hk := congrArg (fun p : WordAlgebra (Option Y) => p.coeff (FreeMonoid.of none)) hz
  have hzero : k = 0 := by
    classical
    let w := FreeMonoid.of (none : Option Y)
    change (integralLieWords (Option Y) (k • IntegralFreeLie.of ℤ (none : Option Y))).coeff w =
      (0 : WordAlgebra (Option Y)).coeff w at hk
    have hm : integralLieWords (Option Y) (k • IntegralFreeLie.of ℤ (none : Option Y)) =
        k • integralLieWords (Option Y) (IntegralFreeLie.of ℤ (none : Option Y)) :=
      (integralLieWords (Option Y)).toLinearMap.map_smul k _
    rw [hm,integralLieWords_of,MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hk
    have hw : (singleWord w).coeff w = (1 : ℤ) := by
      rw [singleWord,MonoidAlgebra.coeff_single,Finsupp.single_eq_same]
    rw [hw,smul_eq_mul,mul_one] at hk
    exact hk
  rw [hzero,zero_smul]

private theorem contentSpan_empty_of_card {X : Type u} {d : ℕ} {c : Multiset X}
    (hc : c.card ≠ d+1) (z : IntegralFreeLie ℤ X)
    (hz : z ∈ treeContentSpan X d c) : z = 0 := by
  have h : treeContentSpan X d c ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,_⟩
    exact (hc (ht ▸ treeContent_card t)).elim
  exact (Submodule.mem_bot ℤ).mp (h hz)

/-- Integral homogeneous PBW for the literal free Lie-to-word map. The induction is
on bracket length, uniformly over all alphabets (including the larger shifted alphabet).
After splitting by content a marked letter occurs in every monomial, giving a strict
decrease in the remaining letter count. No field or torsion-freeness premise is used. -/
theorem integralLieWords_homogeneous_kernel_aux (n : ℕ) :
    ∀ (X : Type u) (d : ℕ), d+1 = n → ∀ z : IntegralFreeLie ℤ X,
      z ∈ treeSpan (IntegralFreeLie.of ℤ) d → integralLieWords X z = 0 → z = 0 := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro X d hd z hz hzero
      obtain ⟨f,hf,hsum⟩ := homogeneous_content_components hz hzero
      have hall (c : Multiset X) : f c = 0 := by
        by_cases hc : c.card = d+1
        · have hpos : 0 < c.card := hc.symm ▸ Nat.succ_pos d
          obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
          let Y := {x : X // x ≠ a}
          let e : X ≃ Option Y := (Equiv.optionSubtypeNe a).symm
          let L := IntegralFreeLie ℤ (Option Y)
          let z' : L := relabelFreeLie e (f c)
          have hzero' : integralLieWords (Option Y) z' = 0 :=
            integralLieWords_relabel_zero e (f c) (hf c).2
          let k := c.countP (fun x => x ≠ a)
          have hkn : k < n := by
            have hj := Multiset.card_eq_countP_add_countP (fun x : X => x ≠ a) c
            have hk' : 0 < c.countP (fun x : X => ¬ x ≠ a) :=
              Multiset.countP_pos_of_mem ha (by simp)
            dsimp only [k]
            omega
          apply (relabelFreeLie_leftInverse e).injective
          rw [map_zero]
          show z' = 0
          by_cases hk : k = 0
          · let P : Submodule ℤ L := Submodule.span ℤ {IntegralFreeLie.of ℤ (none : Option Y)}
            have hp : treeContentSpan X d c ≤ P.comap (relabelFreeLie e).toLinearMap := by
              apply Submodule.span_le.mpr
              rintro _ ⟨t,ht,rfl⟩
              show relabelFreeLie e (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t) ∈ P
              rw [mapLieTree_eval]
              have hel := exact_tree_elimination (IntegralFreeLie.of ℤ (none : Option Y))
                (fun y => IntegralFreeLie.of ℤ (some y)) (mapLieTree (Equiv.optionSubtypeNe a).symm t)
              rw [relabel_otherAtoms,ht,show c.countP (fun x => x ≠ a) = 0 from hk,
                ite_eq_left rfl,generators_of_option] at hel
              exact hel
            exact marked_line_kernel (hp (hf c).1) hzero'
          · let P : Submodule ℤ L := Submodule.span ℤ {v |
              ∃ (m : ℕ) (t : WeightedLieTree (Option Y) m), otherAtoms t = k ∧
                WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t = v}
            have hp : treeContentSpan X d c ≤ P.comap (relabelFreeLie e).toLinearMap := by
              apply Submodule.span_le.mpr
              rintro _ ⟨t,ht,rfl⟩
              show relabelFreeLie e (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) t) ∈ P
              rw [mapLieTree_eval]
              refine Submodule.subset_span ⟨d,mapLieTree e t,?_,rfl⟩
              exact (relabel_otherAtoms a t).trans (congrArg (Multiset.countP (fun x => x ≠ a)) ht)
            have hkp : 0 < k := Nat.pos_of_ne_zero hk
            obtain ⟨v,hv,hev⟩ := freeElimination_lifts_fixed_other_count k hkp z' (hp (hf c).1)
            have hev0 : integralLieWords (ℕ × Y) v = 0 := integralLieWords_elimination_zero Y v
              ((congrArg (integralLieWords (Option Y)) hev).trans hzero')
            have hv0 : v = 0 := ih k hkn (ℕ × Y) (k-1) (Nat.sub_add_cancel hkp) v hv hev0
            rw [← hev,hv0,map_zero]
        · exact contentSpan_empty_of_card hc (f c) (hf c).1
      rw [← hsum]
      simp only [Finsupp.sum,hall,Finset.sum_const_zero]

theorem integralLieWords_homogeneous_kernel (X : Type u) (d : ℕ)
    {z : IntegralFreeLie ℤ X} (hz : z ∈ treeSpan (IntegralFreeLie.of ℤ) d)
    (hzero : integralLieWords X z = 0) : z = 0 :=
  integralLieWords_homogeneous_kernel_aux (d+1) X d rfl z hz hzero

theorem integralLieWords_homogeneous_injective (X : Type u) (d : ℕ) :
    Set.InjOn (integralLieWords X) (treeSpan (IntegralFreeLie.of ℤ : X → IntegralFreeLie ℤ X) d).carrier := by
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  apply integralLieWords_homogeneous_kernel X d (sub_mem hx hy)
  rw [map_sub,hxy,sub_self]


end InvariantsUniversality.LastLayer1581.Lazard
end
end

#print axioms InvariantsUniversality.LastLayer1581.integralLieWords_fixed_length
#print axioms InvariantsUniversality.LastLayer1581.Lazard.integralLieWords_homogeneous_kernel
#print axioms InvariantsUniversality.LastLayer1581.Lazard.integralLieWords_homogeneous_injective
