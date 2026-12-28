import IU11121RowsRunPlan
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
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

namespace UniversalCode
macro "freeRowCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem freeRowC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => FreeRow M (s j0) (s j1) (s j2) (s j3)) := by
  unfold FreeRow 
  freeRowCProof11121

macro "matchTapeCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.freeRowC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem matchTapeC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => MatchesTape M (s j0) (s j1) (s j2) (s j3)) := by
  unfold MatchesTape 
  matchTapeCProof11121

macro "stopCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.matchTapeC | apply UniversalCode.freeRowC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem stopC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => StopsBy M (s j0) (s j1) (s j2) (s j3)) := by
  unfold StopsBy 
  stopCProof11121

macro "runCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.stopC | apply UniversalCode.matchTapeC | apply UniversalCode.freeRowC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem runC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => RunsForever M (s j0) (s j1) (s j2)) := by
  unfold RunsForever 
  runCProof11121

macro "sameBitsCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.runC | apply UniversalCode.stopC | apply UniversalCode.matchTapeC | apply UniversalCode.freeRowC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem sameBitsC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => SameBits M (s j0) (s j1) (s j2)) := by
  unfold SameBits 
  sameBitsCProof11121

macro "planCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.sameBitsC | apply UniversalCode.runC | apply UniversalCode.stopC | apply UniversalCode.matchTapeC | apply UniversalCode.freeRowC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem planC (j0 j1 j2 j3 j4 j5 j6 j7 : ℕ) :
    UniversalCode (fun M s => RunPlan M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7)) := by
  unfold RunPlan RowView
  planCProof11121

macro "firstRunCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.planC | apply UniversalCode.sameBitsC | apply UniversalCode.runC | apply UniversalCode.stopC | apply UniversalCode.matchTapeC | apply UniversalCode.freeRowC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem firstRunC (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => FirstRun M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold FirstRun RowView
  firstRunCProof11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
