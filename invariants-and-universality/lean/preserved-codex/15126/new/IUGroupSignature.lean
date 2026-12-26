import IUGroupBase
import IUPrinted15121ActualResidualFiniteFiberBooleanCofinality
import IUPrinted15122PrintedUniversalDetectorActualOrdinaryBooleanPowerEmbedding
import Mathlib.Tactic.FinCases

/-!
# Groups in the public residual detector language

The nullary, unary and binary operations recover a group on the same carrier.
Each identity is translated at a finite arity covering both of its words.
-/

open InvariantsUniversality.ResidualDetector
open IU.Root.Ch17.JointGroups.Boundary

namespace IUGroupPrinted

universe u w

inductive Op where
  | one
  | inv
  | mul

abbrev gSig : Signature where
  Op := Op
  arity
    | .one => 0
    | .inv => 1
    | .mul => 2

instance : Finite gSig.Op := by
  let f : Fin 3 → Op := ![Op.one, Op.inv, Op.mul]
  apply Finite.of_surjective f
  intro o
  cases o with
  | one => exact ⟨0, rfl⟩
  | inv => exact ⟨1, rfl⟩
  | mul => exact ⟨2, rfl⟩

scoped instance (priority := low) groupAlgebra (G : Type u) [Group G] :
    AlgebraOf gSig G where
  eval
    | Op.one, _ => 1
    | Op.inv, a => (a 0)⁻¹
    | Op.mul, a => a 0 * a 1

variable {V : Type w}

def tOne : Term gSig V := .app Op.one ![]
def tInv (x : Term gSig V) : Term gSig V := .app Op.inv ![x]
def tMul (x y : Term gSig V) : Term gSig V := .app Op.mul ![x, y]

private theorem algebra_eq {A : Type u} {a b : AlgebraOf gSig A}
    (h : ∀ o v, @AlgebraOf.eval gSig A a o v = @AlgebraOf.eval gSig A b o v) : a = b := by
  have he := funext (fun o => funext (h o))
  cases a
  cases b
  cases he
  rfl

theorem pointwise_eq (I G : Type u) [Group G] :
    @actualPointwisePowerAlgebra gSig I G (groupAlgebra G) = groupAlgebra (I → G) := by
  apply algebra_eq
  intro o v
  cases o <;> rfl

section Homomorphisms

variable {G H : Type u} [Group G] [Group H]

def toAlgHom (f : G →* H) : Hom gSig G H where
  toFun := f
  preserves o a := by
    cases o with
    | one => exact map_one f
    | inv => exact map_inv f (a 0)
    | mul => exact map_mul f (a 0) (a 1)

def toGroupHom (f : Hom gSig G H) : G →* H where
  toFun := f.toFun
  map_one' := f.preserves Op.one ![]
  map_mul' x y := f.preserves Op.mul ![x, y]

theorem injective_hom_iff :
    (∃ f : Hom gSig G H, Function.Injective f.toFun) ↔
      ∃ f : G →* H, Function.Injective f :=
  ⟨fun ⟨f, hf⟩ => ⟨toGroupHom f, hf⟩, fun ⟨f, hf⟩ => ⟨toAlgHom f, hf⟩⟩

end Homomorphisms

/-- All variable indices in a word are strictly below this arity. -/
def wordArity : GroupWord → ℕ
  | .one => 0
  | .var i => i + 1
  | .inv w => wordArity w
  | .mul w z => max (wordArity w) (wordArity z)

def wordTerm {n : ℕ} : (w : GroupWord) → wordArity w ≤ n → Term gSig (Fin n)
  | .one, _ => tOne
  | .var i, h => .var ⟨i, h⟩
  | .inv w, h => tInv (wordTerm w h)
  | .mul w z, h => tMul (wordTerm w ((le_max_left _ _).trans h))
      (wordTerm z ((le_max_right _ _).trans h))

theorem wordTerm_eval {G : Type u} [Group G] {n : ℕ} (v : ℕ → G)
    (a : Fin n → G) (ha : ∀ i, a i = v i) (w : GroupWord) (h : wordArity w ≤ n) :
    (wordTerm w h).eval a = w.eval v := by
  induction w with
  | one => rfl
  | var i => exact ha ⟨i, h⟩
  | inv w ih => exact congrArg Inv.inv (ih h)
  | mul w z ihw ihz =>
    exact congrArg₂ (· * ·) (ihw ((le_max_left _ _).trans h)) (ihz ((le_max_right _ _).trans h))

def wordEquation (e : GroupWord × GroupWord) : Equation gSig where
  arity := max (wordArity e.1) (wordArity e.2)
  left := wordTerm e.1 (le_max_left _ _)
  right := wordTerm e.2 (le_max_right _ _)

private theorem wordEquation_iff {G : Type u} [Group G] (e : GroupWord × GroupWord) :
    (∀ a : Fin (wordEquation e).arity → G,
      (wordEquation e).left.eval a = (wordEquation e).right.eval a) ↔
      ∀ v : ℕ → G, e.1.eval v = e.2.eval v := by
  constructor
  · intro h v
    let a : Fin (wordEquation e).arity → G := fun i => v i
    have ha : ∀ i, a i = v i := fun _ => rfl
    exact (wordTerm_eval v a ha e.1 (le_max_left _ _)).symm.trans
      ((h a).trans (wordTerm_eval v a ha e.2 (le_max_right _ _)))
  · intro h a
    let v : ℕ → G := fun i => if hi : i < (wordEquation e).arity then a ⟨i, hi⟩ else 1
    have ha : ∀ i, a i = v i := fun i => by simp only [v, dite_eq_left i.isLt]
    exact (wordTerm_eval v a ha e.1 (le_max_left _ _)).trans
      ((h v).trans (wordTerm_eval v a ha e.2 (le_max_right _ _)).symm)

private abbrev assocLaw : Equation gSig :=
  ⟨3, tMul (tMul (.var 0) (.var 1)) (.var 2), tMul (.var 0) (tMul (.var 1) (.var 2))⟩

private abbrev leftLaw : Equation gSig :=
  ⟨1, tMul tOne (.var 0), .var 0⟩

private abbrev rightLaw : Equation gSig :=
  ⟨1, tMul (.var 0) tOne, .var 0⟩

private abbrev invLaw : Equation gSig :=
  ⟨1, tMul (tInv (.var 0)) (.var 0), tOne⟩

variable {E : Set (GroupWord × GroupWord)}

/-- The variety includes the laws making the operations a group. -/
def groupEquations (E : Set (GroupWord × GroupWord)) : Set (Equation gSig) :=
  {q | q = assocLaw ∨ q = leftLaw ∨ q = rightLaw ∨ q = invLaw ∨ q ∈ wordEquation '' E}

theorem models_iff {G : Type u} [Group G] :
    ModelsEquations (groupEquations E) G ↔ GroupModels E G := by
  constructor
  · intro h e he
    exact (wordEquation_iff e).mp
      (h _ (.inr (.inr (.inr (.inr ⟨e, he, rfl⟩)))))
  · intro h q hq
    rcases hq with rfl | rfl | rfl | rfl | ⟨e, he, rfl⟩
    · intro a
      exact mul_assoc (a 0) (a 1) (a 2)
    · intro a
      exact one_mul (a 0)
    · intro a
      exact mul_one (a 0)
    · intro a
      exact inv_mul_cancel (a 0)
    · exact (wordEquation_iff e).mpr (h e he)

section Recognition

variable {A : Type u} [inst : AlgebraOf gSig A]

private def aOne : A := AlgebraOf.eval (σ := gSig) Op.one ![]
private def aInv (x : A) : A := AlgebraOf.eval (σ := gSig) Op.inv ![x]
private def aMul (x y : A) : A := AlgebraOf.eval (σ := gSig) Op.mul ![x, y]

private theorem eval_one (v : V → A) :
    tOne.eval v = aOne := by
  apply congrArg (AlgebraOf.eval (σ := gSig) (A := A) Op.one)
  exact funext (fun i => Fin.elim0 i)

private theorem eval_inv (x : Term gSig V) (v : V → A) :
    (tInv x).eval v = aInv (x.eval v) := by
  apply congrArg (AlgebraOf.eval (σ := gSig) (A := A) Op.inv)
  funext i
  change Fin 1 at i
  fin_cases i
  rfl

private theorem eval_mul (x y : Term gSig V) (v : V → A) :
    (tMul x y).eval v = aMul (x.eval v) (y.eval v) := by
  apply congrArg (AlgebraOf.eval (σ := gSig) (A := A) Op.mul)
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

private abbrev recognizedGroup (h : ModelsEquations (groupEquations E) A) : Group A where
  one := aOne
  inv := aInv
  mul := aMul
  mul_assoc x y z := by
    have he := h assocLaw (.inl rfl) ![x, y, z]
    simp only [assocLaw, eval_mul] at he
    exact he
  one_mul x := by
    have he := h leftLaw (.inr (.inl rfl)) ![x]
    simp only [leftLaw, eval_mul, eval_one] at he
    exact he
  mul_one x := by
    have he := h rightLaw (.inr (.inr (.inl rfl))) ![x]
    simp only [rightLaw, eval_mul, eval_one] at he
    exact he
  inv_mul_cancel x := by
    have he := h invLaw (.inr (.inr (.inr (.inl rfl)))) ![x]
    simp only [invLaw, eval_mul, eval_inv, eval_one] at he
    exact he

/-- The recovered group uses the given operations on the given carrier. -/
theorem recognize (h : ModelsEquations (groupEquations E) A) :
    ∃ g : Group A, inst = @groupAlgebra A g ∧ @GroupModels E A g := by
  let g := recognizedGroup h
  have he : inst = @groupAlgebra A g := by
    apply algebra_eq
    intro o v
    cases o with
    | one =>
      apply congrArg (AlgebraOf.eval (σ := gSig) (A := A) Op.one)
      exact funext (fun i => Fin.elim0 i)
    | inv =>
      apply congrArg (AlgebraOf.eval (σ := gSig) (A := A) Op.inv)
      funext i
      change Fin 1 at i
      fin_cases i
      rfl
    | mul =>
      apply congrArg (AlgebraOf.eval (σ := gSig) (A := A) Op.mul)
      funext i
      change Fin 2 at i
      fin_cases i <;> rfl
  refine ⟨g, he, (@models_iff E A g).mp ?_⟩
  exact he ▸ h

end Recognition

end IUGroupPrinted
