import IU13BRunOriginal

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open IU13B1.Large Rank Line.Lz Line.Dyad Line.Intervals

/-- Agreement on both spaces in the same model with the preserved
cardinals. This is the agreement step of the proof, not BT. -/
def Agreements (E : ZFCModel.{0}) :=
  ∃ (L : Line E) (T C₀ t B I r W : E.obj), L.Valid ∧
    (∀ U, E.mem U T ↔ CantorOpen E U) ∧ Generated E (C E) T C₀ ∧
    (∀ U, E.mem U t ↔ L.Open U) ∧ Generated E L.X t B ∧
    Segment E L.X L.order L.z L.o I ∧ Subspace E I t r ∧ Generated E I r W ∧
    Agreement E (C E) T ∧ Agreement E I r

theorem both_spaces (h : IU16410.Consistent Premise) :
    IU16410.Consistent (fun E : ZFCModel.{0} => Premise E ∧ Agreements E ∧
      (∀ t, (∀ U, E.mem U t ↔ CantorOpen E U) → SequenceCover E t)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sys,_,_,d,_,_,_,_,g,
    _,_,_,_,_,w,l,k,s,_⟩ := run h
  exact ⟨_,⟨_,_,w,l,k⟩,Successor.both s,fun _ t => Successor.cover t s⟩

end IU13B1.RealRun
