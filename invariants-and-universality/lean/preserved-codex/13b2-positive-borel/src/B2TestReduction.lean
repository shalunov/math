import B2InternalSquare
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

theorem closedBT.squareOnTraces (h : closedBT V)
    (ct : ∀ U, V.mem U T ↔ CantorOpen V U) (c : Generated V (C V) T B)
    (p : V.Product (C V) (C V) P) (u : V.sub A P) (e : Sections V (C V) B A)
    (t : Traces V T B A) : BorelSquare V P T A :=
  internalSquare ct p (h _ (fun _ m => (p _).mp (u _ m)) (internalSections ct c e)
    (internalTraces ct c t))

theorem closedBT.cantorTests (h : closedBT V) : CantorBT V := by
  obtain ⟨T,B,ct,c⟩ := cantor_events V
  exact ⟨T,B,ct,c,fun _ p _ u e t =>
    h.squareOnTraces ct c p u e (cantor_traces c t)⟩

theorem closedBT.lineTests (h : closedBT V) {L : Line V} (l : L.Valid)
    (top : ∀ U, V.mem U T ↔ L.Open U) (s : Generated V L.X T B) :
    L.RealBT T B := by
  intro P p A u e t
  by_contra bad
  obtain ⟨I,Q,r,d,D,y,sp,_,c,q,a,se,te,fail⟩ :=
    unit_obstruction l top s p u e t bad
  obtain ⟨T',B',ct,cb⟩ := cantor_events V
  obtain ⟨X,z⟩ := V.cartesian (C V) (C V)
  obtain ⟨J,F,f,g,b⟩ := Line.Dyad.construct l y
  obtain ⟨W,m,n⟩ := inverse_relation z b.exp.map D
  obtain ⟨v,w⟩ := interval_traces ct cb b.exp top sp c n se te
  exact fail (return_square b top sp c ct z q a n (h.squareOnTraces ct cb z m v w))

end IU13B2.Dyadic.InternalTree.Loom
