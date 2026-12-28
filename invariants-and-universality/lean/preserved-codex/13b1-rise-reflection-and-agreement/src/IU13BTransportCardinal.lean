import IU13BTransportMaps

namespace IU13B1.Transport
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large IU13B1.Ground
open IU13B.ModelBT.Wadge.Projective
variable {M E : ZFCModel.{0}} (e : Inclusion M E) (onto : Function.Surjective e.j)
  {A B C F G H T U V X Y f g j k n m x y z a b c d i l δ κ : M.obj}
set_option maxHeartbeats 2400000


include onto

theorem transitive (A : M.obj) : E.isTrans (e.j A) ↔ M.isTrans A := by
  simp only [Sets.isTrans,onto.forall,e.mem,subset e]

theorem ordinal (A : M.obj) : E.Ordinal (e.j A) ↔ M.Ordinal A := by
  simp only [Sets.Ordinal,transitive e onto,onto.forall,e.mem,equal e]

theorem cardinal (A : M.obj) : E.Card (e.j A) ↔ M.Card A := by
  simp only [Sets.Card,ordinal e onto,onto.forall,e.mem,equinum e onto]

theorem small (a k : M.obj) : Large.Small E (e.j k) (e.j a) ↔ Large.Small M k a := by
  simp only [Large.Small,onto.exists,e.mem,atMost e onto]

theorem cofinal (a k : M.obj) : Cof E (e.j a) (e.j k) ↔ Cof M a k := by
  rw [←cof_iff,←cof_iff]
  simp only [CofRel,onto.exists,onto.forall,maps e,e.mem,e.graph,equal e]

theorem cofinality (a k : M.obj) :
    E.Cofinality (e.j a) (e.j k) ↔ M.Cofinality a k := by
  change (E.Card (e.j a) ∧ Cof E (e.j a) (e.j k) ∧
    ∀ d, E.mem d (e.j a) → ¬Cof E d (e.j k)) ↔
      (M.Card a ∧ Cof M a k ∧ ∀ d, M.mem d a → ¬Cof M d k)
  simp only [cardinal e onto,cofinal e onto,onto.forall,e.mem]

theorem inaccessible (o k : M.obj) :
    InaccRel E (e.j o) (e.j k) ↔ InaccRel M o k := by
  simp only [InaccRel,cardinal e onto,cofinality e onto,onto.forall,e.mem,onto.exists,
    power e onto,equal e,small e onto]

theorem measure (k U : M.obj) : MeasureRel E (e.j k) (e.j U) ↔ MeasureRel M k U := by
  simp only [MeasureRel,onto.forall,onto.exists,e.mem,e.graph,subset e,maps e,Ne,equal e]

theorem measurable (k : M.obj) : Large.Measurable E (e.j k) ↔ Large.Measurable M k := by
  simp only [Large.Measurable,←e.natural,cardinal e onto,e.mem,onto.exists,
    ←measure_iff,measure e onto]

end IU13B1.Transport
