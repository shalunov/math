import CollapseImage16410
import SkolemTruth16410
import ClassOrdinals16410

/-! Elementarity gives extensionality of the induced membership structure.
Transfer all membership formulas through the internal collapse, including
the distinction between genuine ordinals and arbitrary hull members. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
namespace IU16410.Construct.Condense
open ZFCModel Stage
variable {M : ZFCModel.{0}} {H D R F G A B S T x y t : M.obj}

namespace Elementary
variable (el : Elementary M H A)
include el

theorem subset (tr : M.isTrans A) (inc : M.sub H A)
    (u : M.mem x H) (v : M.mem y H) (a : ∀ z, M.mem z H → M.mem z x → M.mem z y) :
    M.sub x y := by
  let e := push x (fun _ => y)
  have ok : ∀ i, M.mem (e i) H := by rintro (_|i); exact u; exact v
  have s := el (.all (.imp (.mem 0 1) (.mem 0 2))) e ok
  exact fun z m => s.mp a z (tr _ (inc _ u) z m) m

theorem extensional (tr : M.isTrans A) (inc : M.sub H A) : Extensional M H := by
  intro x y hx hy agree
  have a := el.subset tr inc hx hy (fun z hz => (agree z hz).mp)
  have b := el.subset tr inc hy hx (fun z hz => (agree z hz).mpr)
  exact M.laws.ext _ _ fun z => ⟨a z,b z⟩

theorem higher (tr : M.isTrans A) (inc : M.sub H A)
    (u : M.mem x H) (w : ∃ y, M.mem y A ∧ M.Ordinal y ∧ M.mem x y) :
    ∃ y, M.mem y H ∧ M.Ordinal y ∧ M.mem x y := by
  let e : Nat → M.obj := fun _ => x
  by_contra no
  have all := el (.all (.imp (.mem 1 0) (.imp ordF .bot))) e (fun _ => u)
  obtain ⟨z,hz,oz,mz⟩ := w
  have small : ∀ y, M.mem y H → M.mem x y → relHolds M H (push y e) ordF → False := by
    intro y hy my o
    have eq := el ordF (push y e) (by rintro (_|j); exact hy; exact u)
    exact no ⟨y,hy,(rel_ord tr (inc y hy) e).mp (eq.mp o),my⟩
  exact all.mp small z hz mz ((rel_ord tr hz e).mpr oz)

end Elementary

namespace Collapse
variable (c : Collapse M H F R)
include c

theorem truth (p : Formula) (e : Nat → M.obj) (d : ∀ i, M.mem (e i) H) :
    relHolds M H e p ↔ relHolds M R (fun i => M.ev F (e i)) p := by
  induction p generalizing e with
  | eq i j => exact ⟨congrArg (M.ev F),ev_inj c.graph c.injective (d i) (d j)⟩
  | mem i j => exact (c.mem_iff (d i) (d j)).symm
  | bot => exact Iff.rfl
  | imp p q u v => exact imp_congr (u e d) (v e d)
  | all p ih =>
    have at_point (x) (h : M.mem x H) :
        relHolds M H (push x e) p ↔
          relHolds M R (push (M.ev F x) (fun i => M.ev F (e i))) p := by
      have t := ih (push x e) (by rintro (_|j); exact h; exact d _)
      have a : (fun i => M.ev F (push x e i)) =
          push (M.ev F x) (fun i => M.ev F (e i)) := by
        funext i; cases i <;> rfl
      rw [a] at t
      exact t
    rw [relHolds,relHolds]
    constructor
    · intro u y hy
      obtain ⟨x,hx,rfl⟩ := (c.range_iff y).mp hy
      exact (at_point x hx).mp (u x hx)
    exact fun v x hx => (at_point x hx).mpr (v _ (ev_mem c.graph hx))

theorem elementary_image (el : Elementary M H A) (p : Formula)
    (e : Nat → M.obj) (d : ∀ i, M.mem (e i) H) :
    relHolds M R (fun i => M.ev F (e i)) p ↔ relHolds M A e p :=
  (c.truth p e d).symm.trans (el p e d)

theorem ordinal_iff (el : Elementary M H A) (tr : M.isTrans A)
    (inc : M.sub H A) (u : M.mem x H) : M.Ordinal (M.ev F x) ↔ M.Ordinal x := by
  have a := c.elementary_image el ordF (fun _ => x) (fun _ => u)
  have e (z : M.obj) : (fun _ : Nat => z) = push z (fun _ => z) := by
    funext i; cases i <;> rfl
  change relHolds M R (fun _ => M.ev F x) ordF ↔ relHolds M A (fun _ => x) ordF at a
  rw [e (M.ev F x),e x] at a
  exact (rel_ord c.transitive (ev_mem c.graph u) _).symm.trans
    (a.trans (rel_ord tr (inc _ u) _))

end Collapse
end IU16410.Construct.Condense
