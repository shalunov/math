module
public import IU157Languages

/-! Fixed varieties, unrestricted reducts, and intermediate classes. -/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

variable {L L' : Language.{u,u}}

def reducts (ρ : L →ᴸ L') (C : Class L') : Class L := fun M s =>
  ∃ t : L'.Structure M, C M t ∧ s = @LHom.reduct _ _ ρ M t

def External (ρ : L →ᴸ L') (C : Class L') (H : Class L) : Prop :=
  ∃ n, ∃ p : Tests L n, p.QF ∧ p.FiniteDiagrams (reducts ρ C) ∧ p.Strong H

def lieRed (K : Type u) : lieLang →ᴸ addLang K where
  onFunction := fun {k} (f : AddFn PEmpty k) => match k, f with
    | _, .zero => AddFn.zero
    | _, .neg => AddFn.neg
    | _, .add => AddFn.add
    | _, .mul => AddFn.mul
    | _, .smul t => t.elim
  onRelation := fun {_} (r : PEmpty) => r.elim

def mulRed (K : Type u) : semiLang →ᴸ addLang K where
  onFunction := fun {k} (f : SemiFn k) => match k, f with
    | _, .mul => AddFn.mul
  onRelation := fun {_} (r : PEmpty) => r.elim

def zeroRed : semiLang.{u} →ᴸ zeroLang.{u} where
  onFunction := fun {k} (f : SemiFn k) => match k, f with
    | _, .mul => ZeroFn.mul
  onRelation := fun {_} (r : PEmpty) => r.elim

def allGroups : Class groupLang.{u} := fun M s => ∃ (_ : Group M), s = groupStr M
def allLies : Class lieLang.{u} := fun M s => ∃ (_ : LieRing M), s = lieStr M
def allSemis : Class semiLang.{u} := fun M s => ∃ (_ : Semigroup M), s = semiStr M

def groups (E : Set (GroupWord × GroupWord)) : Class groupLang.{u} := fun M s =>
  ∃ (_ : Group M), GroupModels E M ∧ s = groupStr M

def lies (K : Type u) [Field K] (E : Set (AdditiveWord K × AdditiveWord K)) :
    Class (addLang K) := fun M s =>
  ∃ (_ : LieRing M) (_ : LieAlgebra K M),
    LieModels E M ∧ s = addStr (fun x y => ⁅x,y⁆) (fun k x => k • x)

def rings (E : Set (RingWord × RingWord)) : Class (addLang PEmpty.{u+1}) := fun M s =>
  ∃ (_ : NonUnitalRing M), RingModels E M ∧ s = addStr (· * ·) PEmpty.elim

def algebras (K : Type u) [Field K] (E : Set (AdditiveWord K × AdditiveWord K)) :
    Class (addLang K) := fun M s =>
  ∃ (_ : NonUnitalRing M) (_ : Module K M) (_ : IsScalarTower K M M) (_ : SMulCommClass K M M),
    AlgebraModels K E M ∧ s = addStr (· * ·) (fun k x => k • x)

def semis (E : Set (Word × Word)) : Class zeroLang.{u} := fun M s =>
  ∃ (_ : SemigroupWithZero M), Models E M ∧ s = zeroStr M

end IU.Root.Ch17.JointGroups.Boundary.Olive
