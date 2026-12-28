import IU11121RowsVisibleBoard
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

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

def StageValue (V : ZFCModel.{0}) (G C i x y : V.obj) :=
  ∃ U, AtFilter V G C i U ∧ Valued V U x y

def TapeValue (V : ZFCModel.{0}) (G C f i w : V.obj) :=
  ∃ q t, V.atPair f i (V.ordered q t) ∧ StageValue V G C i t w

def AgreePast (V : ZFCModel.{0}) (G C I h f i w : V.obj) :=
  ∀ j, V.mem j I → V.mem j i → ∃ y H, V.atPair h j H ∧ TapeValue V G C f j y ∧ SameBits V H w y

def Previous (V : ZFCModel.{0}) (I i j : V.obj) :=
  V.mem j I ∧ V.mem j i ∧ ∀ u, V.mem u I → V.mem u i → ¬ V.mem j u

def HasRun (V : ZFCModel.{0}) (G C J A p j w : V.obj) :=
  ∃ U t u F x, AtFilter V G C j U ∧ V.atPair A j t ∧ V.atPair p j x ∧
    Valued V U x u ∧ Board V G U j F ∧ Recorded V J t u w F

def LastRun (V : ZFCModel.{0}) (G C J I A p i w : V.obj) :=
  ∀ j, Previous V I i j → HasRun V G C J A p j w

def Pending (V : ZFCModel.{0}) (G C I L h f i S w : V.obj) :=
  InClosure V L S w ∧ AgreePast V G C I h f i w

def Preferred (V : ZFCModel.{0}) (G C J I L A h p f i S w : V.obj) :=
  Pending V G C I L h f i S w ∧ ((∃ z, Pending V G C I L h f i S z ∧
    LastRun V G C J I A p i z) → LastRun V G C J I A p i w)

theorem preferred (m : Pending V G C I L h f i S w) (J A p : V.obj) :
    ∃ z, Preferred V G C J I L A h p f i S z := by
  by_cases a : ∃ z, Pending V G C I L h f i S z ∧ LastRun V G C J I A p i z
  · obtain ⟨z,h,l⟩ := a
    exact ⟨z,h,fun _ => l⟩
  exact ⟨w,m,fun b => (a b).elim⟩

namespace UniversalCode
macro "stageValCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.sameBitsC | apply UniversalCode.boardC | apply UniversalCode.recordedC | apply UniversalCode.inClosureC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem stageValC (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => StageValue M (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold StageValue 
  stageValCProof11121

macro "tapeValCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.stageValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.sameBitsC | apply UniversalCode.boardC | apply UniversalCode.recordedC | apply UniversalCode.inClosureC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem tapeValC (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => TapeValue M (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold TapeValue 
  tapeValCProof11121

macro "agreePastCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.tapeValC | apply UniversalCode.stageValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.sameBitsC | apply UniversalCode.boardC | apply UniversalCode.recordedC | apply UniversalCode.inClosureC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem agreePastC (j0 j1 j2 j3 j4 j5 j6 : ℕ) :
    UniversalCode (fun M s => AgreePast M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6)) := by
  unfold AgreePast 
  agreePastCProof11121

macro "previousCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.agreePastC | apply UniversalCode.tapeValC | apply UniversalCode.stageValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.sameBitsC | apply UniversalCode.boardC | apply UniversalCode.recordedC | apply UniversalCode.inClosureC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem previousC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => Previous M (s j0) (s j1) (s j2)) := by
  unfold Previous 
  previousCProof11121

macro "hasRunCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.previousC | apply UniversalCode.agreePastC | apply UniversalCode.tapeValC | apply UniversalCode.stageValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.sameBitsC | apply UniversalCode.boardC | apply UniversalCode.recordedC | apply UniversalCode.inClosureC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem hasRunC (j0 j1 j2 j3 j4 j5 j6 : ℕ) :
    UniversalCode (fun M s => HasRun M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6)) := by
  unfold HasRun 
  hasRunCProof11121

macro "lastRunCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.hasRunC | apply UniversalCode.previousC | apply UniversalCode.agreePastC | apply UniversalCode.tapeValC | apply UniversalCode.stageValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.sameBitsC | apply UniversalCode.boardC | apply UniversalCode.recordedC | apply UniversalCode.inClosureC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem lastRunC (j0 j1 j2 j3 j4 j5 j6 j7 : ℕ) :
    UniversalCode (fun M s => LastRun M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7)) := by
  unfold LastRun 
  lastRunCProof11121

macro "pendingCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.lastRunC | apply UniversalCode.hasRunC | apply UniversalCode.previousC | apply UniversalCode.agreePastC | apply UniversalCode.tapeValC | apply UniversalCode.stageValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.sameBitsC | apply UniversalCode.boardC | apply UniversalCode.recordedC | apply UniversalCode.inClosureC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem pendingC (j0 j1 j2 j3 j4 j5 j6 j7 j8 : ℕ) :
    UniversalCode (fun M s => Pending M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8)) := by
  unfold Pending 
  pendingCProof11121

macro "preferredCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.pendingC | apply UniversalCode.lastRunC | apply UniversalCode.hasRunC | apply UniversalCode.previousC | apply UniversalCode.agreePastC | apply UniversalCode.tapeValC | apply UniversalCode.stageValC | apply UniversalCode.atFilterC | apply UniversalCode.valuedC | apply UniversalCode.sameBitsC | apply UniversalCode.boardC | apply UniversalCode.recordedC | apply UniversalCode.inClosureC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem preferredC (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 : ℕ) :
    UniversalCode (fun M s => Preferred M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8) (s j9) (s j10) (s j11)) := by
  unfold Preferred 
  preferredCProof11121

end UniversalCode

end
end IU11121.Spectra.FreshRows
