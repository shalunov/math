import IU11121RowsTagCatalogue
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

theorem prefix_real_tag [Countable V.obj] {it : MeasuredIteration V Z V.omegaTwo}
    (book : ScaleBook it) (gch : V.GCH)
    (gen : Generic it.order G₀) (mi : V.mem i V.omegaTwo) (cf : V.Cofinality V.omegaOne i)
    (step : EmbeddedStep it G₀ gen i κ)
    (alph : StemAlphabet V A) (code : AboveFormula φ)
    (lab : TagLabels V it.presentation.carrier B)
    {a : (extension step.stage step.pref).obj} (ma : (extension step.stage step.pref).Map a
      (extension step.stage step.pref).omega (extension step.stage step.pref).two) :
    ∃ K z, V.mem K i ∧
      IndexedTag V φ V.omegaTwo book.conditions book.edges it.presentation.carrier B A K z ∧
      gen.name z = step.before a := by
  obtain ⟨K,mk,h⟩ := prefix_stream_code book gen mi cf step.stage step.pref alph ma
  obtain ⟨L,_,Y,box,letters⟩ := trace_alphabet gch (V.laws.omegaTwo_spec.1.1.1 _ mi _ mk) alph.1
  obtain ⟨T,mT,ev⟩ := h L ⟨Y,box,letters⟩
  obtain ⟨z,t,pairs⟩ := clean_tag V φ V.omegaTwo book.conditions book.edges
    it.presentation.carrier B T
  have sub := (letters _).mp mT
  refine ⟨K,z,mk,⟨Y,T,box,sub.1,sub.2,t,pairs⟩,?_⟩
  have bc := ground_change step.stage step.pref
  rw [← bc.omega,← bc.two] at ma
  have mw := step.base.map ma
  rw [step.ground,step.ground] at mw
  apply tag_eval book code lab t gen mw
  intro n x mn
  rw [ev _ _ mn,← step.ground n,← step.ground x,step.base.app ma ((bc.mem _ _).mpr mn)]
  exact step.base.inject.eq_iff.symm

end
end IU11121.Spectra.FreshRows
