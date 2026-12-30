import B2Wins
import IU13BLTraceTests
import IU13BLzTotal
import IU13BDySquare
import IU13BLzIntervalsReduction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B.ModelBT IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals
open IU13B.ModelBT.Line.Dyad IU13B.ModelBT.Wadge.Rank

theorem eventFamily (s : SigmaOn V X B) : sigmaOn V X B := by
  refine ⟨fun _ h => (V.laws.power_spec _ _).mpr (s.sets _ h),?_,?_,?_⟩
  · intro U D u d
    obtain ⟨W,w,p⟩ := s.compl _ u
    have e : W = D := V.laws.ext _ _ fun x => (p x).trans (d x).symm
    exact e ▸ w
  · intro U D F u d f
    obtain ⟨W,w,p⟩ := inter_borel s u d
    have e : W = F := V.laws.ext _ _ fun x => (p x).trans (f x).symm
    exact e ▸ w
  · intro f U m h
    obtain ⟨W,w,p⟩ := s.union _ m
    have e : W = U := V.laws.ext _ _ fun x => (p x).trans (h x).symm
    exact e ▸ w

theorem fromGenerated (ct : ∀ U, V.mem U T ↔ CantorOpen V U)
    (c : Generated V (C V) T B) (h : V.mem A B) : BorelC V A := by
  refine ⟨c.sigma.sets _ h,fun F p => c.least F ?_ ?_ _ h⟩
  · refine ⟨fun _ m => (V.laws.power_spec _ _).mp (p.1 _ m),?_,?_,?_⟩
    · exact p.2.1 _ ⟨fun _ m => m,fun _ _ =>
        ⟨_,V.laws.infinity.1.1,fun _ m _ => m⟩⟩
    · intro U u
      obtain ⟨D,d⟩ := V.cut (C V) (V.env U) (fun s => ¬V.mem (s 0) (s 1)) (by int16410)
      exact ⟨D,p.2.2.1 _ _ u d,d⟩
    · intro f m
      obtain ⟨W,w⟩ := V.cut (C V) (push f (V.env V.omega))
        (fun s => ∃ i, V.mem i (s 2) ∧ ∃ a, V.atPair (s 1) i a ∧ V.mem (s 0) a) (by int16410)
      have v : Rise.UnionOf V f W := by
        intro x
        refine (w x).trans ⟨?_,?_⟩
        · rintro ⟨_,i,hi,a,ha,xa⟩
          exact ⟨i,hi,(map_at m ha).symm ▸ xa⟩
        rintro ⟨i,hi,xi⟩
        exact ⟨(V.laws.power_spec _ _).mp (p.1 _ (m.2 _ hi).1) _ xi,i,hi,_,(m.2 _ hi).2,xi⟩
      exact ⟨W,p.2.2.2.2 _ _ ⟨⟨m.1,fun _ i => ⟨p.1 _ (m.2 _ i).1,(m.2 _ i).2⟩⟩,
        fun _ i => (m.2 _ i).1⟩ v,v⟩
  exact fun _ m => p.2.1 _ ((ct _).mp m)

end IU13B2.Dyadic.InternalTree.Loom
