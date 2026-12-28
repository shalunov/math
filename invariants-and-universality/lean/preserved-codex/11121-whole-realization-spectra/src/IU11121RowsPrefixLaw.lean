import IU11121RowsLedgerFormula
import IU11121RowsAlgebraFormula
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

def PrefixLaw (V : ZFCModel.{0}) (X H h μ q b c f : V.obj) :=
  Data V V.omega X b c f μ ∧ MeetsPositive V b μ H ∧
    V.Map h V.omega c ∧ V.Onto h V.omega c ∧ V.mem q (V.app μ X)

def PrefixCode (V : ZFCModel.{0}) (X H h μ q b c f : V.obj) :=
  ∃ j, j = V.omega ∧ ProductSpace.Algebra V j X b ∧ BitScore V j X c f ∧
    BitExtension V b c f μ ∧ MeetsPositive V b μ H ∧
    V.Map h j c ∧ V.Onto h j c ∧ V.mem q (V.app μ X)

theorem prefixCode_iff : PrefixCode V X H h μ q b c f ↔ PrefixLaw V X H h μ q b c f := by
  constructor
  · rintro ⟨j,rfl,al,sc,ex,r⟩
    exact ⟨⟨al,bitScore_iff.mp sc, bitExtension_iff.mp ex⟩,r⟩
  · rintro ⟨p,r⟩
    exact ⟨_,rfl,p.alg,bitScore_iff.mpr p.led,bitExtension_iff.mpr p.ext,r⟩

namespace UniversalCode
macro "meetsPosCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.algLawC | apply UniversalCode.bitScoreC | apply UniversalCode.bitExtensionC | apply UniversalCode.ontoMap | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem meetsPosC (j0 j1 j2 : ℕ) :
    UniversalCode (fun M s => MeetsPositive M (s j0) (s j1) (s j2)) := by
  unfold MeetsPositive IU11121.Positive
  meetsPosCProof11121

macro "prefixCodeCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.meetsPosC | apply UniversalCode.algLawC | apply UniversalCode.bitScoreC | apply UniversalCode.bitExtensionC | apply UniversalCode.ontoMap | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem prefixCodeC (j0 j1 j2 j3 j4 j5 j6 j7 : ℕ) :
    UniversalCode (fun M s => PrefixCode M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7)) := by
  unfold PrefixCode 
  prefixCodeCProof11121


end UniversalCode


theorem force_prefix_law (book : ScaleBook D₀) (mk : V.mem k J)
    (g : Generic (D₀.stages k).forcing G')
    (val : PrefixLaw (GroundAt book mk g) (g.name X) (g.name H) (g.name h) (g.name μ)
      (g.name q) (g.name b) (g.name c) (g.name f)) :
    ∃ u, u ∈ G' ∧ ∀ G, ∀ g' : Generic (D₀.stages k).forcing G, u ∈ G →
     PrefixLaw (GroundAt book mk g') (g'.name X) (g'.name H) (g'.name h) (g'.name μ)
      (g'.name q) (g'.name b) (g'.name c) (g'.name f) := by
  let r := push X (push H (push h (push μ (push q (push b (push c (V.env f)))))))
  obtain ⟨φ,t⟩ := UniversalCode.prefixCodeC 0 1 2 3 4 5 6 7
  have spec (G) (g' : Generic (D₀.stages k).forcing G) : φ.holds g'.mem (g'.name ∘ r) ↔
     PrefixLaw (GroundAt book mk g') (g'.name X) (g'.name H) (g'.name h) (g'.name μ)
      (g'.name q) (g'.name b) (g'.name c) (g'.name f) :=
    (t _ (normalized (book.table.code k mk) g') _).trans prefixCode_iff
  obtain ⟨u,gu,l⟩ := (g.truth r φ).mp ((spec _ g).mpr val)
  exact ⟨u,gu,fun _ g' m => (spec _ g').mp ((g'.truth r φ).mpr ⟨u,m,l⟩)⟩

end
end IU11121.Spectra.FreshRows
