import CostIdentities1636

/-! The three ambient reduct classes of the printed counting argument.
Repeated multiplication codes the single-operation languages. No zero
or extra law is imposed on the semigroup embedding. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

open Expr3 in
def SemigroupReduct {V : Ultra A} (D F G : Obj V) :=
  F = G ∧ Identity3 D F G (null V) (mul (mul x y) z) (mul x (mul y z))

open Expr3 in
def GroupAt {V : Ultra A} (D F e : Obj V) :=
  e ∈ D ∧
  Identity3 D F F e (mul (mul x y) z) (mul x (mul y z)) ∧
  Identity3 D F F e (mul unit x) x ∧ Identity3 D F F e (mul x unit) x ∧
  ∀ a ∈ D, ∃ b ∈ D, App F a b e ∧ App F b a e

def GroupReduct {V : Ultra A} (D F G : Obj V) :=
  F = G ∧ ∃ e, GroupAt D F e

open Expr3 in
def LieReduct {V : Ultra A} (D F G : Obj V) :=
  ∃ e, GroupAt D F e ∧
    Identity3 D F G e (mul x y) (mul y x) ∧
    Identity3 D F G e (bracket x x) unit ∧
    Identity3 D F G e (bracket (mul x y) z) (mul (bracket x z) (bracket y z)) ∧
    Identity3 D F G e (bracket x (mul y z)) (mul (bracket x y) (bracket x z)) ∧
    Identity3 D F G e (mul (mul (bracket (bracket x y) z) (bracket (bracket y z) x))
      (bracket (bracket z x) y)) unit

theorem SectionName.group_at {D F E : ∀ V : Ultra A, Obj V}
    (d : SectionName D) (f : SectionName F) (e : SectionName E) :
    Local (fun V => GroupAt (D V) (F V) (E V)) := by
  unfold GroupAt
  exact (e.belongs d).and ((d.identity3 f f e _ _).and ((d.identity3 f f e _ _).and
    ((d.identity3 f f e _ _).and (Local.all fun a => ((raw a).belongs d).imp
      (Local.ex fun b => ((raw b).belongs d).and
        ((f.app (raw a) (raw b) e).and (f.app (raw b) (raw a) e)))))))

theorem semigroup_class : LocalClass (fun _ : Ultra A => SemigroupReduct) := by
  intro x f g
  unfold SemigroupReduct
  open SectionName in
    exact ((raw f).equal (raw g)).and ((raw x).identity3 (raw f) (raw g) bottom _ _)

theorem group_class : LocalClass (fun _ : Ultra A => GroupReduct) := by
  intro x f g
  unfold GroupReduct
  open SectionName in
    exact ((raw f).equal (raw g)).and (Local.ex fun e => (raw x).group_at (raw f) (raw e))

theorem lie_class : LocalClass (fun _ : Ultra A => LieReduct) := by
  intro x f g
  unfold LieReduct
  open SectionName in
    exact Local.ex fun e => ((raw x).group_at (raw f) (raw e)).and
      (((raw x).identity3 (raw f) (raw g) (raw e) _ _).and
      (((raw x).identity3 (raw f) (raw g) (raw e) _ _).and
      (((raw x).identity3 (raw f) (raw g) (raw e) _ _).and
      (((raw x).identity3 (raw f) (raw g) (raw e) _ _).and
        ((raw x).identity3 (raw f) (raw g) (raw e) _ _)))))

def AmbientUpper (U : Ultra A) :=
  UpperBound (V := U) GroupReduct ∧ UpperBound (V := U) LieReduct ∧
    UpperBound (V := U) SemigroupReduct

theorem ambient_upper (a : Arithmetic U) : AmbientUpper U :=
  ⟨count_reducts a group_class,count_reducts a lie_class,count_reducts a semigroup_class⟩
end IU.Model1636.Extension
