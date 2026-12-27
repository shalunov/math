import IU13BEmbBisimFormula

/-! Transfer the very same certificate under an elementary map fixing
the actual order edges. This also transfers the witness row, without
a separate hypothesis on either of the two names. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU11121.Extension IU11121.Forcing
open Emb.BisimTest
variable {M : ZFCModel.{0}} {X N j : M.obj}

theorem Elementary.certificate (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
    {T : M.obj} (mr : M.mem C.edges X) (fr : M.app j C.edges = C.edges)
    (mt : M.mem T X) (h : Certificate P T) : Certificate P (M.app j T) := by
  have t : CertIn M N (M.app j C.edges) (M.app j T) :=
    (e.transfer3 (certificate_test M) mr mt mt).mp ((cert_in_iff tx C mr mt).mpr h)
  have m := (e.1.2 _ mr).1
  rw [fr] at m t
  exact (cert_in_iff tn C m (e.1.2 _ mt).1).mp t

theorem Elementary.row (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) {T p x y : M.obj} (mt : M.mem T X)
    (h : M.atPair T p (M.ordered x y)) :
    M.atPair (M.app j T) (M.app j p) (M.ordered (M.app j x) (M.app j y)) := by
  have r := e.atPair tx tn mt h
  rwa [e.ordered tx tn (Emb.edge_mem tx mt h)] at r

end IU13B1.Large
