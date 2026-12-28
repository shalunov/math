import IU11121RowsScoreFormula
import IU11121RowsOuterFormula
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

def BitScore (V : ZFCModel.{0}) (j x c f : V.obj) :=
  FieldOf V j x c ∧ (∃ r, V.Map f c r) ∧ ∀ e t, V.mem e c → V.atPair f e t → CodedScore V j x e t

def BitExtension (V : ZFCModel.{0}) (b c f g : V.obj) :=
  (∃ t, V.Map g b t) ∧ ∀ a t, V.mem a b → V.atPair g a t → Outer V c f a t

theorem bitScore_iff : BitScore V j x c f ↔ Ledger V j x c f := by
  refine and_congr Iff.rfl (and_congr_right ?_)
  rintro ⟨r,mr⟩
  exact ⟨fun h e m => score_iff.mpr (h e _ m (mr.2 _ m).2),
    fun h e t m p => map_at mr p ▸ score_iff.mp (h e m)⟩

theorem bitExtension_iff : BitExtension V b c f g ↔ ExtensionMap V b c f g := by
  refine and_congr_right ?_
  rintro ⟨r,mr⟩
  exact ⟨fun h e m => h e _ m (mr.2 _ m).2, fun h e t m p => map_at mr p ▸ h e m⟩

namespace UniversalCode
macro "bitScoreCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.fieldLawC | apply UniversalCode.codedScoreC | apply UniversalCode.outerLawC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem bitScoreC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => BitScore M (s j0) (s j1) (s j2) (s j3)) := by
  unfold BitScore 
  bitScoreCProof11121

macro "bitExtensionCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.bitScoreC | apply UniversalCode.fieldLawC | apply UniversalCode.codedScoreC | apply UniversalCode.outerLawC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem bitExtensionC (j0 j1 j2 j3 : ℕ) :
    UniversalCode (fun M s => BitExtension M (s j0) (s j1) (s j2) (s j3)) := by
  unfold BitExtension 
  bitExtensionCProof11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
