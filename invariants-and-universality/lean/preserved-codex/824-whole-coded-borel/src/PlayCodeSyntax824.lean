import BridgeReal824
import D8111Connectives

/-! The original indexed circuit equations in the public model's
definability calculus. All syntactic assignments use the same membership
relation as the underlying candidate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace Brief824.Degree.PlayCode
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ}
variable {a b c X Y Z : Γ → M.obj} {i : Γ → N M} {q : M.obj}

theorem syntaxD (p : Formula) (s : Γ → Nat → M.obj)
    (d : ∀ n, V A (fun z => s z n)) : D A (fun z => p.holds M.mem (s z)) := by
  induction p generalizing Γ with
  | eq l j => exact (d l).eq (d j)
  | mem l j => exact (d l).mem (d j)
  | bot => exact D.no A
  | imp _ _ u v => exact (u s d).imp (v s d)
  | all p e =>
    apply D.all (r := fun z x => p.holds M.mem (push x (s z)))
    apply e (fun t : Γ × M.obj => push t.2 (s t.1))
    rintro (_|n)
    · exact V.last A
    · exact (d n).up

include h
theorem indexD (u : V A a) (v : V A b) (w : V A c) :
    D A (fun z => idx M.toSets (a z) (b z) (c z)) := by
  let s := fun z => push (a z) (push (b z) (push (c z) fun _ => M.omega))
  have d : ∀ n, V A (fun z => s z n) := by
    rintro (_|_|_|n)
    · exact u
    · exact v
    · exact w
    · exact V.const _
  exact (syntaxD (Syntax.index 3 0 1 2) s d).congr
    (fun z => Syntax.index_ok h (s z) 3 0 1 2 rfl)

theorem edgeD (cp : code M.toSets q) (u : V A a) (v : V A b) :
    D A (fun z => edge M.toSets q (a z) (b z)) := by
  let s := fun z => push (a z) (push (b z) (push M.omega (push M.one fun _ => q)))
  have d : ∀ n, V A (fun z => s z n) := by
    rintro (_|_|_|_|n)
    · exact u
    · exact v
    · exact V.const _
    · exact V.const _
    · exact V.const _
  exact (syntaxD (Syntax.arc 2 3 4 0 1) s d).congr
    (fun z => Syntax.arc_ok h (s z) 2 3 4 0 1 rfl rfl cp.1)

theorem correctD (cp : code M.toSets q)
    (u : V A X) (v : V A Y) (w : V A Z)
    (rx : ∀ z, real M.toSets (X z)) (ry : ∀ z, real M.toSets (Y z)) :
    D A (fun z => Circuit.correct M.toSets q (X z) (Y z) (Z z)) := by
  apply D.and
  · apply D.all
    exact ((V.last A).mem w.up).imp ((V.last A).mem (V.const M.omega))
  apply D.all
  apply D.all
  apply D.all
  let l := (V.last A).up.up
  let k := (V.last A.up).up
  let j := V.last A.up.up
  let C := A.up.up.up
  let a := l.eq (V.const M.empty)
  let b := l.eq (V.const M.one)
  let r := (k.ord (V.const M.one)).mem u.up.up.up
  let s := (k.ord (V.const M.one)).mem v.up.up.up
  have f : D C (fun t => ∀ z, edge M.toSets q t.2 z → ¬ M.mem z (Z t.1.1.1)) := by
    apply D.all
    exact (edgeD h cp j.up (V.last C)).imp ((V.last C).mem w.up.up.up.up).neg
  let g := (l.mem (V.const M.two)).neg.and f
  have d := (indexD h l k j).imp
    ((j.mem w.up.up.up).iff ((a.and r).or ((b.and s).or g)))
  refine d.congr ?_
  intro t
  refine imp_congr_right fun y => iff_congr Iff.rfl ?_
  exact or_congr (and_congr Iff.rfl (h.cell_app (rx _) y.2.1 M.one))
    (or_congr (and_congr Iff.rfl (h.cell_app (ry _) y.2.1 M.one)) Iff.rfl)

end Brief824.Degree.PlayCode
