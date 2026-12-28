import IU13BTransportCardinal

namespace IU13B1.Transport
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large IU13B1.Ground
open IU13B.ModelBT.Wadge.Projective
variable {M E : ZFCModel.{0}} (e : Inclusion M E) (onto : Function.Surjective e.j)
  {A B C F G H T U V X Y f g j k n m x y z a b c d i l δ κ : M.obj}
set_option maxHeartbeats 2400000


include onto

theorem columns (n X x y i : M.obj) :
    column E (e.j n) (e.j X) (e.j x) (e.j y) (e.j i) ↔ column M n X x y i := by
  rw [←column_rel,←column_rel]
  simp only [ColumnRel,onto.forall,onto.exists,maps e,e.graph,e.mem,Ne,equal e]

theorem closed (n X Y U V H : M.obj) :
    ClosedRel E (e.j n) (e.j X) (e.j Y) (e.j U) (e.j V) (e.j H) ↔
      ClosedRel M n X Y U V H := by
  simp only [ClosedRel,Atomic,minus,meet,Large.project,columns e onto,onto.forall,onto.exists,
    e.mem,e.graph,equal e]

theorem elementary (o X Y j : M.obj) :
    ElemRel E (e.j o) (e.j X) (e.j Y) (e.j j) ↔ ElemRel M o X Y j := by
  unfold ElemRel
  rw [injection e]
  simp only [codes,Through,closed e onto,onto.forall,onto.exists,maps e,e.mem,e.graph]

theorem levels (a H : M.obj) : LevelsRel E (e.j a) (e.j H) ↔ LevelsRel M a H := by
  simp only [LevelsRel,onto.forall,onto.exists,←e.succ,equal e,maps e,e.mem,e.graph,subset e]

theorem strength (o δ A κ l : M.obj) :
    StrongRel E (e.j o) (e.j δ) (e.j A) (e.j κ) (e.j l) ↔ StrongRel M o δ A κ l := by
  simp only [StrongRel,levels e onto,elementary e onto,ordinal e onto,transitive e onto,
    onto.forall,onto.exists,e.mem,e.graph,subset e]

theorem woodin (δ : M.obj) : Woodin E (e.j δ) ↔ Woodin M δ := by
  rw [←wood_iff,←wood_iff,←e.natural]
  simp only [WoodRel,inaccessible e onto,levels e onto,cardinal e onto,strength e onto,
    onto.forall,onto.exists,e.mem,e.graph,subset e]

theorem retained (h : Woodin M δ) (d : M.mem δ κ) (k : Large.Measurable M κ) :
    Woodin E (e.j δ) ∧ E.mem (e.j δ) (e.j κ) ∧ Large.Measurable E (e.j κ) :=
  ⟨(woodin e onto _).mpr h,(e.mem _ _).mpr d,(measurable e onto _).mpr k⟩

end IU13B1.Transport
