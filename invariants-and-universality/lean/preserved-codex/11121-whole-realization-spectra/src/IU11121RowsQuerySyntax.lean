import IU11121RowsAnswerPack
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

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

def TapeQuery (V : ZFCModel.{0}) (Y b μ a f y h E t u S : V.obj) :=
  ArgCode V f y h E t u ∧ SpareMap V h ∧ V.Map t V.omega V.omega ∧
    CloseList V Y a u S ∧ IU11121.Positive V.toSets b μ S

def Profile (V : ZFCModel.{0}) (o D x : V.obj) :=
  ∃ j, V.mem j o ∧ FibreSet V D (V.ordered V.one j) x

def Response (V : ZFCModel.{0}) (Y b μ a o F h E t S D : V.obj) :=
  ∃ w H, FirstCode V D w ∧ CloseList V Y a w H ∧ V.sub H S ∧
    IU11121.Positive V.toSets b μ H ∧ ∀ z x y, V.mem z H → V.mem x Y →
      V.atPair F x y → ProbeBits V h E z x → OutputList V a t z y → Profile V o D x

def Reply (V : ZFCModel.{0}) (Y b μ a f o F y D : V.obj) :=
  ∀ h E t u S, TapeQuery V Y b μ a f y h E t u S → Response V Y b μ a o F h E t S D

namespace UniversalCode

macro "argCodeCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem argCodeC (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => ArgCode M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold ArgCode Marks MarkedWord Twin FibreSet
  argCodeCProof11121

macro "spareMapCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.argCodeC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem spareMapC (j0 : ℕ) :
    UniversalCode (fun M s => SpareMap M (s j0)) := by
  unfold SpareMap Sets.InjOn
  spareMapCProof11121

macro "closeListCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.spareMapC | apply UniversalCode.argCodeC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem closeListC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => CloseList M (s j0) (s j1) (s j2) (s j3)) := by
  unfold CloseList Sets.sub
  closeListCProof11121

macro "tapeQueryCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.closeListC | apply UniversalCode.spareMapC | apply UniversalCode.argCodeC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem tapeQueryC (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 : ℕ) :
    UniversalCode (fun M s => TapeQuery M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8) (s j9) (s j10)) := by
  unfold TapeQuery IU11121.Positive
  tapeQueryCProof11121


macro "probeBitsCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.iff | apply UniversalCode.closeListC | apply UniversalCode.tapeQueryC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem probeBitsC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => ProbeBits M (s j0) (s j1) (s j2) (s j3)) := by
  unfold ProbeBits 
  probeBitsCProof11121

macro "outputListCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.probeBitsC | apply UniversalCode.iff | apply UniversalCode.closeListC | apply UniversalCode.tapeQueryC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem outputListC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => OutputList M (s j0) (s j1) (s j2) (s j3)) := by
  unfold OutputList 
  outputListCProof11121

macro "replyProfileCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.outputListC | apply UniversalCode.probeBitsC | apply UniversalCode.iff | apply UniversalCode.closeListC | apply UniversalCode.tapeQueryC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem replyProfileC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => Profile M (s j0) (s j1) (s j2)) := by
  unfold Profile FibreSet
  replyProfileCProof11121

macro "tapeResponseCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.replyProfileC | apply UniversalCode.outputListC | apply UniversalCode.probeBitsC | apply UniversalCode.iff | apply UniversalCode.closeListC | apply UniversalCode.tapeQueryC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem tapeResponseC (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 : ℕ) :
    UniversalCode (fun M s => Response M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8) (s j9) (s j10)) := by
  unfold Response FirstCode FibreSet IU11121.Positive
  tapeResponseCProof11121

macro "replyCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.tapeResponseC | apply UniversalCode.replyProfileC | apply UniversalCode.outputListC | apply UniversalCode.probeBitsC | apply UniversalCode.iff | apply UniversalCode.closeListC | apply UniversalCode.tapeQueryC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem replyC (j0 j1 j2 j3 j4 j5 j6 j7 j8 : ℕ) :
    UniversalCode (fun M s => Reply M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8)) := by
  unfold Reply 
  replyCProof11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
