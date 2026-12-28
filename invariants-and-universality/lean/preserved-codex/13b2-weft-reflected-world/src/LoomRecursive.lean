import LoomProgram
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

def Computed (V : ZFCModel.{0}) (o z u π X Y T L t D F : V.obj) :=
  V.sub F o ∧ Downward V o L D ∧ ∀ i, V.mem i D →
    (V.mem i F ↔ Computes V o z u π X Y T t F i)

def ResultBit (V : ZFCModel.{0}) (o z u π X Y T L t i : V.obj) :=
  ∃ D F, Computed V o z u π X Y T L t D F ∧ V.mem i D ∧ V.mem i F

theorem computed_def (V : ZFCModel.{0}) (o z u π X Y T L t D F : Nat) :
    V.D (fun e => Computed V (e o) (e z) (e u) (e π) (e X) (e Y) (e T) (e L) (e t) (e D) (e F)) := by
  unfold Computed Downward
  repeat first | apply computes_def | apply ZFCModel.D.sub | apply ZFCModel.D.atPair |
    apply ZFCModel.D.atom | apply ZFCModel.D.every | apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.iff

theorem result_def (V : ZFCModel.{0}) (o z u π X Y T L t i : Nat) :
    V.D (fun e => ResultBit V (e o) (e z) (e u) (e π) (e X) (e Y) (e T) (e L) (e t) (e i)) := by
  unfold ResultBit
  repeat first | apply computed_def | apply D.some | apply D.both | apply D.atom

theorem consistent (a : Narrow V X Y T L) (k : Ranked V L)
    (u : Computed V V.omega V.empty V.one π X Y T L t D F)
    (v : Computed V V.omega V.empty V.one π X Y T L t S H) (m : V.mem i D) (j : V.mem i S) :
    V.mem i F ↔ V.mem i H := by
  obtain ⟨B,b⟩ := V.cut D (push S (push F (V.env H)))
    (fun z => V.mem (z 0) (z 1) ∧ ¬ (V.mem (z 0) (z 2) ↔ V.mem (z 0) (z 3))) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x D ∧ V.mem x S ∧ ¬ (V.mem x F ↔ V.mem x H) at b
  apply Classical.byContradiction
  intro n
  obtain ⟨x,y,w⟩ := k B (fun _ r => u.2.1.1 _ ((b _).mp r).1) ⟨_,(b _).mpr ⟨m,j,n⟩⟩
  obtain ⟨p,q,r⟩ := (b _).mp y
  apply r
  rw [u.2.2 _ p,v.2.2 _ q]
  apply causal a (u.2.1.1 _ p) u.1 v.1
  intro z l
  have h (e : V.mem z V.omega) := fun n => w _ l
    ((b _).mpr ⟨u.2.1.2 _ _ p e l,v.2.1.2 _ _ q e l,n⟩)
  exact ⟨fun i => Classical.byContradiction fun n => h (u.1 _ i) fun o => n (o.mp i),
    fun i => Classical.byContradiction fun n => h (v.1 _ i) fun o => n (o.mpr i)⟩

end IU13B2.Dyadic.InternalTree.Loom
