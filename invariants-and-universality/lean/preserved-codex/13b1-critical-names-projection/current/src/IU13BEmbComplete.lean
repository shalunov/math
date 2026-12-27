import IU13BEmbClosed

/-! Preservation of both directions of the row test, including at
names in the image domain which need not themselves be images. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU11121.Extension IU11121.Forcing
variable {M : ZFCModel.{0}} {X N j R W T p x y : M.obj}

namespace Emb.BisimTest

def ClosedIn (M : ZFCModel.{0}) (X R W T : M.obj) :=
  ∀ p, M.mem p X → ∀ a, M.mem a X → ∀ b, M.mem b X →
    Link M X R p p → M.mem a W → M.mem b W →
    (RowIn M X T p a b ↔ StepIn M X R T p a b ∧ StepIn M X R T p b a)

/-- Coordinate 5 holds the domain outside the step tests. Each step
test binds its own coordinate 5, independently of this free occurrence. -/
theorem closed_test (M : ZFCModel.{0}) :
    Adm M (fun X v => ClosedIn M X (v 0) (v 5) (v 1)) := by
  have valid := edge_test M 0 2 2 (by decide) (by decide) (by decide)
  have row := row_test M 2 3 4 (by decide) (by decide) (by decide)
  have f := step_test M 3 4 (by decide) (by decide)
  have g := step_test M 4 3 (by decide) (by decide)
  have test := (member M 3 5).imp ((member M 4 5).imp (row.iff (f.and g)))
  exact (((valid.imp test).all 4).all 3).all 2

theorem closed_iff (tx : M.isTrans X) {P : IU11121.Forcing.Order M.toSets}
    (C : Presentation P) (mr : M.mem C.edges X) (mw : M.mem W X) (mt : M.mem T X) :
    ClosedIn M X C.edges W T ↔ CompleteRows C W T := by
  constructor
  · intro h p a b v aw bw
    have d := (diag C).mpr v
    have mp := key_mem tx mr d
    have ma := tx _ mw _ aw
    have mb := tx _ mw _ bw
    have e := h _ mp _ ma _ mb ((link_iff tx mr mp mp).mpr d) aw bw
    exact (row_iff tx mt mp ma mb).symm.trans (e.trans
      (and_congr (step_in_iff tx mr mt mp ma mb) (step_in_iff tx mr mt mp mb ma)))
  · intro h p mp a ma b mb d aw bw
    have e := h p a b ((diag C).mp ((link_iff tx mr mp mp).mp d)) aw bw
    exact (row_iff tx mt mp ma mb).trans (e.trans
      (and_congr (step_in_iff tx mr mt mp ma mb).symm (step_in_iff tx mr mt mp mb ma).symm))

end Emb.BisimTest

open Emb.BisimTest

theorem Elementary.completeRows (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
    {W T : M.obj} (mr : M.mem C.edges X) (fr : M.app j C.edges = C.edges)
    (mw : M.mem W X) (mt : M.mem T X) (h : CompleteRows C W T) :
    CompleteRows C (M.app j W) (M.app j T) := by
  have t : ClosedIn M N (M.app j C.edges) (M.app j W) (M.app j T) :=
    (e.transfer3 (closed_test M) mr mt mw).mp ((closed_iff tx C mr mw mt).mpr h)
  have m := (e.1.2 _ mr).1
  rw [fr] at m t
  exact (closed_iff tn C m (e.1.2 _ mw).1 (e.1.2 _ mt).1).mp t

/-- Reflect even a negative row test without assuming that the outer
Kuratowski pair belongs to X. The inner pair already bounds x and y. -/
theorem Elementary.row_iff (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (mt : M.mem T X) (mp : M.mem p X)
    (_mx : M.mem x X) (_my : M.mem y X) (mo : M.mem (M.ordered x y) X) :
    M.atPair (M.app j T) (M.app j p) (M.ordered (M.app j x) (M.app j y)) ↔
      M.atPair T p (M.ordered x y) := by
  have t := e.transfer3 (edge_test M 0 1 2 (by decide) (by decide) (by decide)) mt mp mo
  rw [← e.ordered tx tn mo]
  exact (Emb.link_iff tn (e.1.2 _ mt).1 (e.1.2 _ mp).1 (e.1.2 _ mo).1).symm.trans
    (t.symm.trans (Emb.link_iff tx mt mp mo))

end IU13B1.Large
