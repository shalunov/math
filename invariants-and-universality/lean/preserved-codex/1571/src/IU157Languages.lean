module
public import IU157Obstruction
public import IU156Boundary

/-! The actual signatures. A unary symbol for every scalar belongs to the full
language of a fixed-field algebra. The semigroup reduct has no named zero. -/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

inductive GroupFn : ℕ → Type u where
  | one : GroupFn 0
  | inv : GroupFn 1
  | mul : GroupFn 2

inductive AddFn (K : Type u) : ℕ → Type u where
  | zero : AddFn K 0
  | neg : AddFn K 1
  | add : AddFn K 2
  | mul : AddFn K 2
  | smul (k : K) : AddFn K 1

inductive SemiFn : ℕ → Type u where
  | mul : SemiFn 2

inductive ZeroFn : ℕ → Type u where
  | zero : ZeroFn 0
  | mul : ZeroFn 2

def groupLang : Language.{u,u} := ⟨GroupFn, fun _ => PEmpty⟩
def addLang (K : Type u) : Language.{u,u} := ⟨AddFn K, fun _ => PEmpty⟩
abbrev lieLang := addLang PEmpty.{u+1}
def semiLang : Language.{u,u} := ⟨SemiFn, fun _ => PEmpty⟩
def zeroLang : Language.{u,u} := ⟨ZeroFn, fun _ => PEmpty⟩

@[instance_reducible] def groupStr (M : Type u) [Group M] : groupLang.{u}.Structure M where
  funMap := fun {k} (f : GroupFn k) => match k, f with
    | _, .one => fun _ => 1
    | _, .inv => fun v => (v 0)⁻¹
    | _, .mul => fun v => v 0 * v 1
  RelMap := fun {_} (r : PEmpty) => r.elim

@[instance_reducible] def addStr {K : Type u} {M : Type u} [AddCommGroup M]
    (m : M → M → M) (s : K → M → M) : (addLang K).Structure M where
  funMap := fun {k} (f : AddFn K k) => match k, f with
    | _, .zero => fun _ => 0
    | _, .neg => fun v => -v 0
    | _, .add => fun v => v 0 + v 1
    | _, .mul => fun v => m (v 0) (v 1)
    | _, .smul k => fun v => s k (v 0)
  RelMap := fun {_} (r : PEmpty) => r.elim

@[instance_reducible] def lieStr (M : Type u) [LieRing M] : lieLang.Structure M :=
  addStr (fun x y => ⁅x,y⁆) PEmpty.elim

@[instance_reducible] def semiStr (M : Type u) [Semigroup M] : semiLang.{u}.Structure M where
  funMap := fun {k} (f : SemiFn k) => match k, f with
    | _, .mul => fun v => v 0 * v 1
  RelMap := fun {_} (r : PEmpty) => r.elim

@[instance_reducible] def zeroStr (M : Type u) [SemigroupWithZero M] : zeroLang.{u}.Structure M where
  funMap := fun {k} (f : ZeroFn k) => match k, f with
    | _, .zero => fun _ => 0
    | _, .mul => fun v => v 0 * v 1
  RelMap := fun {_} (r : PEmpty) => r.elim

end IU.Root.Ch17.JointGroups.Boundary.Olive
