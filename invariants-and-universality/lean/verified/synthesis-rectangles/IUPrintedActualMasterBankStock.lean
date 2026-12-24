import IUPrintedActualMiddleNonbitFullReshufflesStock
universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 1800000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

inductive ActualMasterSite (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
  | bit (q r : Rank a) (h : q.1+1=r.1) (x : U.BitQuotient S k q r h)
  | payload (r : Rank a) (h : r.1=0) (x : U.VertexQuotient S k r)
  | path (r : Rank a) (h : IsSuccLimit r.1) (x : U.VertexQuotient S k r)

abbrev ActualMasterSite.Fibre {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a} :
    ActualMasterSite U S k→Type
  | .bit ..=>Bool
  | .payload ..=>PrintedCantor
  | .path ..=>ℕ→ℕ

instance actualMasterSite_topology {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (i : ActualMasterSite U S k) : TopologicalSpace i.Fibre := by
  cases i <;> dsimp [ActualMasterSite.Fibre] <;> infer_instance

instance actualMasterSite_nonempty {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (i : ActualMasterSite U S k) : Nonempty i.Fibre := by
  cases i <;> dsimp [ActualMasterSite.Fibre] <;> infer_instance

instance actualMasterSite_polish {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (i : ActualMasterSite U S k) : PolishSpace i.Fibre := by
  cases i with
  | bit q r h x=>
    have H : PolishSpace ((Shape.successor (r:=r)
        ⟨q,(lt_add_one q.1).trans_eq h⟩ h none).Entry) := shapeEntryPolish _
    exact (show PolishSpace Bool by infer_instance)
  | payload r h x=>exact shapeEntryPolish (.base (r:=r) h)
  | path r h x=>infer_instance

abbrev ActualMasterBank (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :=
  (i : ActualMasterSite U S k)→i.Fibre

def ActualMasterBank.readFields {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (d : ActualMasterBank U S k) : U.GlobalDiagramFields S k where
  bits q r h x := d (.bit q r h x)
  payload r h x := d (.payload r h x)
  paths r h x := d (.path r h x)

theorem actualMasterBitCountable (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k q r : Rank a)
    (h : q.1+1=r.1) : Countable (U.BitQuotient S k q r h) := by
  apply Function.Surjective.countable (f:=Quot.mk (U.bitSiteStep S k q r h))
  intro y
  exact Quot.inductionOn y fun x=>⟨x,rfl⟩

instance actualMasterSite_countable [Countable (Rank a)]
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) :
    Countable (ActualMasterSite U S k) := by
  let I := {qr : Rank a×Rank a // qr.1.1+1=qr.2.1}
  let Z := {r : Rank a // r.1=0}
  let K := {r : Rank a // IsSuccLimit r.1}
  letI (i : I) : Countable (U.BitQuotient S k i.1.1 i.1.2 i.2) := U.actualMasterBitCountable S k _ _ i.2
  letI (r : Rank a) := U.countableActualVertexOwners S k r
  let W := (Σ i : I,U.BitQuotient S k i.1.1 i.1.2 i.2) ⊕
    ((Σ r : Z,U.VertexQuotient S k r.1) ⊕ (Σ r : K,U.VertexQuotient S k r.1))
  let f : W→ActualMasterSite U S k
    | .inl ⟨q,x⟩=>.bit q.1.1 q.1.2 q.2 x
    | .inr (.inl ⟨r,x⟩)=>.payload r.1 r.2 x
    | .inr (.inr ⟨r,x⟩)=>.path r.1 r.2 x
  apply Function.Surjective.countable (f:=f)
  intro x
  cases x with
  | bit q r h x=>exact ⟨.inl ⟨⟨(q,r),h⟩,x⟩,rfl⟩
  | payload r h x=>exact ⟨.inr (.inl ⟨⟨r,h⟩,x⟩),rfl⟩
  | path r h x=>exact ⟨.inr (.inr ⟨⟨r,h⟩,x⟩),rfl⟩

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualMasterSite_countable