import LiteralLevel16410

/-! Agreement for the actual subtype implementation of the inner universe. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}

theorem class_full (M : ZFCModel.{0}) (a b k : Obj M) (z : (inner M a b k).ZFC)
    (s : Nat → Obj M) (P : Pred) (h : U P) :
    let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
    P M (InL M) (fun j => (s j).val) ↔ P V (fun _ => True) s := by
  let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
  obtain ⟨p,d⟩ := h
  have w : World V (fun _ => True) := ⟨fun _ _ => trivial,trivial⟩
  exact (d M _ (universeL M) (fun j => (s j).val) (fun i => (s i).2)).symm.trans
    ((truthL _ _ _).trans ((obj_truth p s).symm.trans
      ((truthFull V s p).symm.trans (d V _ w s (fun _ => trivial)))))

theorem inner_level (M : ZFCModel.{0}) (a b k : Obj M) (z : (inner M a b k).ZFC)
    (i : Obj M) (o : M.Ordinal i.val) :
    let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
    (show Obj M from L V i).val = L M i.val := by
  let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
  let y : Obj M := ⟨_,inL_level o⟩
  have p : Cert V (fun _ => True) i y :=
    (class_full M a b k z (push i (fun _ => y)) _ (U.cert 0 1)).mp (cert_class o)
  exact congrArg (fun x : Obj M => x.val) (cert_read p).2.symm

theorem inner_constructible (M : ZFCModel.{0}) (a b k : Obj M) (z : (inner M a b k).ZFC) :
    let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
    ∀ x, InL V x := by
  let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
  intro _ x
  change Obj M at x
  obtain ⟨i,o,m⟩ := x.property
  let j : Obj M := ⟨i,inL_ordinal o⟩
  refine ⟨j,(inner_ord a b k j).mpr o,?_⟩
  change M.mem x.val (show Obj M from L V j).val
  rw [show (show Obj M from L V j).val=L M j.val from inner_level M a b k z j o]
  exact m

end Readback
end IU16410.Construct
