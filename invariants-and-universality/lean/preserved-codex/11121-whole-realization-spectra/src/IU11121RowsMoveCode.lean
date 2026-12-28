import IU11121RowsProjectedDensity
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

def TreeMove (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N car p q j : V.obj) :=
  InternalTree.Refines V.toSets q p ∧
    ∃ r, ReadyAt V κ Φ N car q r j ∧
      ∀ i, V.mem i V.omega → j = V.succ i → ReadyAt V κ Φ N car p r i ∧ Guarded V q p i

def CanMove (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N car p j : V.obj) :=
  ∀ i, V.mem i V.omega → j = V.succ i → ∃ r, ReadyAt V κ Φ N car p r i

def TreeReads (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N q D : V.obj) :=
  ∃ U r, InternalTree.Tree V.toSets κ Φ N q U r ∧ FiniteRead V κ Φ N q U D

def ReadingMove (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N car p q j D : V.obj) :=
  TreeMove V κ Φ N car p q j ∧ TreeReads V κ Φ N q D

namespace UniversalCode
macro "finiteCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.guardC | apply UniversalCode.readyC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem finiteC (j0 : ℕ) :
    UniversalCode (fun M s => FiniteSet M (s j0)) := by
  unfold FiniteSet 
  finiteCProof11121

macro "finiteReadCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.finiteC | apply UniversalCode.guardC | apply UniversalCode.readyC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem finiteReadC (d : Measured.Kind) (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => FiniteRead M d (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold FiniteRead 
  finiteReadCProof11121

macro "readsCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.finiteReadC | apply UniversalCode.finiteC | apply UniversalCode.guardC | apply UniversalCode.readyC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem readsC (d : Measured.Kind) (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => TreeReads M d (s j0) (s j1) (s j2) (s j3)) := by
  unfold TreeReads 
  readsCProof11121

macro "canMoveCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.readsC | apply UniversalCode.finiteReadC | apply UniversalCode.finiteC | apply UniversalCode.guardC | apply UniversalCode.readyC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem canMoveC (d : Measured.Kind) (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => CanMove M d (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold CanMove 
  canMoveCProof11121

macro "moveCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.canMoveC | apply UniversalCode.readsC | apply UniversalCode.finiteReadC | apply UniversalCode.finiteC | apply UniversalCode.guardC | apply UniversalCode.readyC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem moveC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => TreeMove M d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold TreeMove 
  moveCProof11121

macro "readingMoveCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.moveC | apply UniversalCode.canMoveC | apply UniversalCode.readsC | apply UniversalCode.finiteReadC | apply UniversalCode.finiteC | apply UniversalCode.guardC | apply UniversalCode.readyC | apply UniversalCode.refineC | apply UniversalCode.conditionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem readingMoveC (d : Measured.Kind) (j0 j1 j2 j3 j4 j5 j6 : ℕ) :
    UniversalCode (fun M s => ReadingMove M d (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6)) := by
  unfold ReadingMove 
  readingMoveCProof11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
