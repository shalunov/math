import LoomSettle
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment
open BinaryNames (Below dBelow)

def Reject (V : ZFCModel.{0}) (o X Q B a : V.obj) :=
  Fixed V a B ∧ ∃ s J L, V.sub L a ∧ Defeat V o X Q a B s J L

def RejectCut (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ P X Q B, V.mem P U → V.mem X U → V.mem Q U → V.mem B U →
    ∃ D, V.mem D U ∧ ∀ a, V.mem a D ↔ V.mem a P ∧
      (Reject V V.omega X Q B a ∨ ¬ ∃ b, Below V P b a ∧ Reject V V.omega X Q B b)

theorem dReject (V : ZFCModel.{0}) (o X Q B a : Nat) :
    V.D (fun e => Reject V (e o) (e X) (e Q) (e B) (e a)) := by
  unfold Reject
  apply ZFCModel.D.both
  · unfold Fixed Has
    int16410
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.both
  · apply ZFCModel.D.sub
  apply dDefeat

theorem regular_reject (h : Universe V k d H) : RejectCut V H := by
  intro P X Q B p _ _ _
  obtain ⟨D,t⟩ := V.cut P (push V.omega (push X (push Q (push B (V.env P)))))
    (fun e => Reject V (e 1) (e 2) (e 3) (e 4) (e 0) ∨
      ¬ ∃ b, Below V (e 5) b (e 0) ∧ Reject V (e 1) (e 2) (e 3) (e 4) b)
    (by
      apply ZFCModel.D.either
      · apply dReject
      apply ZFCModel.D.neg
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · apply BinaryNames.dBelow
      apply dReject)
  exact ⟨D,h.subset p (fun _ i => ((t _).mp i).1),t⟩

theorem from_failure (o : Basis V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (m : V.mem a P) (u : V.mem B U) (h : Fixed V a B)
    (g : Slice.FailureIn V U V.omega X Q a B) :
    ∃ b, Below V P b a ∧ Reject V V.omega X Q B b := by
  obtain ⟨s,J,L,x,y,l,d⟩ := g
  obtain ⟨b,i,j,t⟩ := settle o r w m l d
  have v : Window V U X := ⟨o,r.points⟩
  have test := (v.defeat w ((r.entries _).mp m).1 u x y l).mp d
  exact ⟨b,⟨i,m,j⟩,fixed_up h j,_,_,_,t,(v.defeat w ((r.entries _).mp i).1 u x y l).mpr
    (persisting test h j t (r.ok i))⟩

end IU13B2.Dyadic.InternalTree.Loom
