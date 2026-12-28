import IU11121RowsReply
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

def ReplySystem (V : ZFCModel.{0}) (X f J d o Y b c g μ a F r : V.obj) :=
  Data V V.omega Y b c g μ ∧ RosterLift V Y c J d a ∧ V.Map F Y Y ∧
    AnswerMap V Y b μ a f o F X r

def ReplyScript (V : ZFCModel.{0}) (X f J d o Y b c g μ a F r : V.obj) :=
  ∃ j P, j = V.omega ∧ (∀ x, V.mem x P ↔ V.sub x X) ∧
    ProductSpace.Algebra V j Y b ∧ BitScore V j Y c g ∧ BitExtension V b c g μ ∧
    RosterLift V Y c J d a ∧ V.Map F Y Y ∧ V.Map r Y P ∧
    ∀ y D, V.mem y Y → V.atPair r y D → Reply V Y b μ a f o F y D

theorem replyScript_iff :
    ReplyScript V X f J d o Y b c g μ a F r ↔ ReplySystem V X f J d o Y b c g μ a F r := by
  constructor
  · rintro ⟨j,P,rfl,m,al,sc,ex,rs,mf,mr,ans⟩
    have eq : P = V.power X := V.laws.ext _ _ fun x => (m x).trans (V.laws.power_spec _ _).symm
    subst P
    exact ⟨⟨al,bitScore_iff.mp sc,bitExtension_iff.mp ex⟩,rs,mf,mr,ans⟩
  rintro ⟨p,rs,mf,mr,ans⟩
  exact ⟨_,_,rfl,fun _ => V.laws.power_spec _ _,p.alg,bitScore_iff.mpr p.led,
    bitExtension_iff.mpr p.ext,rs,mf,mr,ans⟩

namespace UniversalCode

macro "rosterLiftCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.iff | apply UniversalCode.replyC | apply UniversalCode.algLawC | apply UniversalCode.bitScoreC | apply UniversalCode.bitExtensionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem rosterLiftC (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => RosterLift M (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold RosterLift Sets.Onto
  rosterLiftCProof11121

macro "replyScriptCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.rosterLiftC | apply UniversalCode.iff | apply UniversalCode.replyC | apply UniversalCode.algLawC | apply UniversalCode.bitScoreC | apply UniversalCode.bitExtensionC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem replyScriptC (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 : ℕ) :
    UniversalCode (fun M s => ReplyScript M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7) (s j8) (s j9) (s j10) (s j11) (s j12)) := by
  unfold ReplyScript 
  replyScriptCProof11121


end UniversalCode

end
end IU11121.Spectra.FreshRows
