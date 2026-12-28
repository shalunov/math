import IU11121RowsUniversalRefresh
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {n₀ : Iℕ V}
variable {car : V.obj}

def ReadyAt (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N car p r i : V.obj) :=
  ∃ T d x y z u m k l,
    powerNat V.toSets V.two i d ∧ NatMul V.toSets (numeral V.toSets 4) d x ∧
    NatMul V.toSets (numeral V.toSets 32) d y ∧ NatAdd V.toSets i (numeral V.toSets 6) z ∧
    u = V.succ d ∧ m = V.succ i ∧ k = V.succ y ∧ V.mem l V.omega ∧
    InternalTree.Tree V.toSets κ Φ N p T r ∧ Norms V.toSets T p ∧
    Sustains V κ N p T r u x ∧ DecidingFront V κ Φ N p car y k z m p T l

open IU16410.CohenRealization
namespace UniversalCode
macro "decisionCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.minNormC | apply UniversalCode.sustainC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem decisionC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 : ℕ) :
    UniversalCode (fun M s => Deciding M d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8) (s j9)) := by
  unfold Deciding 
  decisionCProof11121

macro "sliceCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.decisionC | apply UniversalCode.minNormC | apply UniversalCode.sustainC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem sliceC (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => RootSlice M (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold RootSlice 
  sliceCProof11121

macro "decFrontCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.sliceC | apply UniversalCode.decisionC | apply UniversalCode.minNormC | apply UniversalCode.sustainC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem decFrontC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 : ℕ) :
    UniversalCode (fun M s => DecidingFront M d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8) (s j9) (s j10)) := by
  unfold DecidingFront 
  decFrontCProof11121

macro "readyCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.decFrontC | apply UniversalCode.sliceC | apply UniversalCode.decisionC | apply UniversalCode.minNormC | apply UniversalCode.sustainC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem readyC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => ReadyAt M d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold ReadyAt 
  readyCProof11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
