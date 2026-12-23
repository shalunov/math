module
public import JointGroupsCircleTorsionExact
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
universe u

namespace InvariantsUniversality.LevelDivision
open scoped Nat
noncomputable section

abbrev Residues (X : Type u) (m : ℕ) := X →₀ ZMod m

def reduceResidues (X : Type u) {m n : ℕ} (h : m ∣ n) : Residues X n →+ Residues X m :=
  Finsupp.mapRange.addMonoidHom (ZMod.castHom h (ZMod m)).toAddMonoidHom

@[simp] theorem reduceResidues_apply {X : Type u} {m n : ℕ} (h : m ∣ n)
    (x : Residues X n) (i : X) : reduceResidues X h x i = ZMod.castHom h (ZMod m) (x i) := by
  rw [reduceResidues, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply]
  rfl

theorem reduceResidues_trans {X : Type u} {m n l : ℕ} (h : m ∣ n) (g : n ∣ l)
    (x : Residues X l) : reduceResidues X h (reduceResidues X g x) =
      reduceResidues X (dvd_trans h g) x := by
  ext i
  simp only [reduceResidues_apply]
  exact DFunLike.congr_fun (ZMod.castHom_comp h g) (x i)

theorem reduceResidues_refl {X : Type u} {m : ℕ} (x : Residues X m) :
    reduceResidues X (dvd_refl m) x = x := by
  ext i
  rw [reduceResidues_apply, ZMod.castHom_self]
  rfl

def factorialCompatible (X : Type u) : AddSubgroup (∀ n : ℕ, Residues X (Nat.factorial n)) where
  carrier := {x | ∀ a b (h : a ≤ b), reduceResidues X (Nat.factorial_dvd_factorial h) (x b) = x a}
  zero_mem' := fun a b h => (reduceResidues X (Nat.factorial_dvd_factorial h)).map_zero
  add_mem' := by
    intro x y hx hy a b h
    change reduceResidues X (Nat.factorial_dvd_factorial h) (x b + y b) = x a + y a
    rw [map_add, hx a b h, hy a b h]
  neg_mem' := by
    intro x hx a b h
    change reduceResidues X (Nat.factorial_dvd_factorial h) (- x b) = - x a
    rw [map_neg, hx a b h]

abbrev FactorialCompletion (X : Type u) : Type u := ↥(factorialCompatible X)

theorem factorialCompatible_iff_consecutive {X : Type u} (x : ∀ n : ℕ, Residues X (Nat.factorial n)) :
    x ∈ factorialCompatible X ↔
      ∀ n, reduceResidues X (Nat.factorial_dvd_factorial (Nat.le_succ n)) (x (n + 1)) = x n := by
  constructor
  · intro h n
    exact h n (n + 1) (Nat.le_succ n)
  · intro h a b hab
    induction hab with
    | refl => exact reduceResidues_refl (x a)
    | @step n han ih =>
      exact (reduceResidues_trans (Nat.factorial_dvd_factorial han)
        (Nat.factorial_dvd_factorial (Nat.le_succ n)) (x (n+1))).symm.trans
        (by rw [h n, ih])

def reduce (X : Type u) (m : ℕ) (hm : 0 < m) : FactorialCompletion X →+ Residues X m where
  toFun x := reduceResidues X (Nat.dvd_factorial hm le_rfl) (x.val m)
  map_zero' := (reduceResidues X (Nat.dvd_factorial hm le_rfl)).map_zero
  map_add' x y := (reduceResidues X (Nat.dvd_factorial hm le_rfl)).map_add (x.val m) (y.val m)

theorem reduce_at_later_stage {X : Type u} (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (x : FactorialCompletion X) :
    reduce X m hm x = reduceResidues X (Nat.dvd_factorial hm hmn) (x.val n) := by
  change reduceResidues X (Nat.dvd_factorial hm le_rfl) (x.val m) = _
  rw [← x.property m n hmn, reduceResidues_trans]

theorem reduce_mod_of_dvd {X : Type u} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m ∣ n) (x : FactorialCompletion X) :
    reduceResidues X h (reduce X n hn x) = reduce X m hm x := by
  change reduceResidues X h (reduceResidues X (Nat.dvd_factorial hn le_rfl) (x.val n)) = _
  rw [reduceResidues_trans, reduce_at_later_stage m n hm (Nat.le_of_dvd hn h)]

def integerResidues (X : Type u) (m : ℕ) : (X →₀ ℤ) →+ Residues X m :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod m))

@[simp] theorem integerResidues_apply {X : Type u} (m : ℕ) (f : X →₀ ℤ) (x : X) :
    integerResidues X m f x = (f x : ZMod m) := by
  rw [integerResidues, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply]
  rfl

theorem integerResidues_reduce {X : Type u} {m n : ℕ} (h : m ∣ n) (f : X →₀ ℤ) :
    reduceResidues X h (integerResidues X n f) = integerResidues X m f := by
  ext i
  simp only [reduceResidues_apply, integerResidues_apply, map_intCast]

def completionFromIntegers (X : Type u) (f : X →₀ ℤ) : FactorialCompletion X :=
  ⟨fun n => integerResidues X (Nat.factorial n) f, fun _a _b h =>
    integerResidues_reduce (Nat.factorial_dvd_factorial h) f⟩

def completionBasis {X : Type u} (x : X) : FactorialCompletion X :=
  completionFromIntegers X (Finsupp.single x 1)

@[simp] theorem reduce_completionFromIntegers {X : Type u} (m : ℕ) (hm : 0 < m) (f : X →₀ ℤ) :
    reduce X m hm (completionFromIntegers X f) = integerResidues X m f :=
  integerResidues_reduce (Nat.dvd_factorial hm le_rfl) f

@[simp] theorem reduce_completionBasis {X : Type u} (m : ℕ) (hm : 0 < m) (x : X) :
    reduce X m hm (completionBasis x) = Finsupp.single x 1 := by
  unfold completionBasis
  rw [reduce_completionFromIntegers, integerResidues, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapRange_single]
  simp

theorem reduction_surjective {X : Type u} (m : ℕ) (hm : 0 < m) :
    Function.Surjective (reduce X m hm) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  intro x
  let f := x.mapRange (fun r => (r.val : ℤ)) (by simp)
  refine ⟨completionFromIntegers X f, ?_⟩
  rw [reduce_completionFromIntegers]
  ext i
  rw [integerResidues_apply]
  dsimp only [f, Finsupp.mapRange_apply]
  simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (x i)

end
end InvariantsUniversality.LevelDivision

#print axioms InvariantsUniversality.LevelDivision.factorialCompatible_iff_consecutive
#print axioms InvariantsUniversality.LevelDivision.reduction_surjective
