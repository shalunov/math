import PairedAD874
import IU892MAD
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open FirstOrder FirstOrder.Language
open scoped IU.SmallTests

instance smallWorld (B : Model.{u}) : IU.SmallTests.L.Structure B.obj where
  funMap := fun x => nomatch x
  RelMap := fun {_} h => match h with
    | .member => fun v => B.mem (v 0) (v 1)

theorem sm_mem {x y : B.obj} : (x ∈ₘ y) ↔ B.mem x y := Iff.rfl

theorem term_d {α : Type u} (t : IU.SmallTests.L.Term α)
    {v : Γ → α → B.obj} (d : ∀ i, V A (fun a => v a i)) :
    V A (fun a => t.realize (v a)) := by
  cases t with
  | var i => exact d i
  | func f _ => exact (show Empty from f).elim

theorem bounded_d {α : Type u} {l : Nat} (t : IU.SmallTests.L.BoundedFormula α l)
    {v : Γ → α → B.obj} {b : Γ → Fin l → B.obj}
    (d : ∀ i, V A (fun a => v a i)) (e : ∀ i, V A (fun a => b a i)) :
    D A (fun a => t.Realize (v a) (b a)) := by
  induction t generalizing Γ with
  | falsum => exact D.no A
  | equal t r =>
    have u : ∀ i, V A (fun a => Sum.elim (v a) (b a) i) := by
      rintro (i|i); exact d i; exact e i
    exact (term_d t u).eq (term_d r u)
  | rel h t =>
    cases h
    have u : ∀ i, V A (fun a => Sum.elim (v a) (b a) i) := by
      rintro (i|i); exact d i; exact e i
    exact (term_d (t 0) u).mem (term_d (t 1) u)
  | imp _ _ ih jh => exact (ih d e).imp (jh d e)
  | @all n p ih =>
    apply D.all (r:=fun a y => p.Realize (v a) (Fin.snoc (b a) y))
    apply ih (Γ:=Γ × B.obj) (A:=A.up) (v:=fun a => v a.1) (b:=fun a => Fin.snoc (b a.1) a.2) (fun i => (d i).up)
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact V.last A
    · simp only [Fin.snoc_castSucc]; exact (e j).up

theorem formula_d {α : Type u} (t : IU.SmallTests.L.Formula α)
    {v : Γ → α → B.obj} (d : ∀ i, V A (fun a => v a i)) :
    D A (fun a => t.Realize (v a)) :=
  bounded_d t (b:=fun _ => default) d (fun i => Fin.elim0 i)

#print axioms formula_d
end IU874.Link
