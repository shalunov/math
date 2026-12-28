import IU11121RowsTagSize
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

variable [Countable V.obj]

theorem stream_size (it : MeasuredIteration V Z V.omegaTwo) (gch : V.GCH)
    (split : Forcing.Split V.toSets Z) (gen : Generic it.order G₀)
    {Y : (FinalModel gen).obj} (sp : Space (FinalModel gen) (FinalModel gen).omega Y) :
    (FinalModel gen).AtMost Y (FinalModel gen).omegaTwo := by
  obtain ⟨book⟩ := calibration_table it
  obtain ⟨A,alph⟩ := stem_alphabet V
  obtain ⟨B,lab⟩ := tag_labels V it.presentation.carrier
  obtain ⟨φ,code⟩ := UniversalCode.aboveC 0 1
  obtain ⟨L,tags⟩ := active_tags book φ B A V.omegaTwo
  let W := FinalModel gen
  let j := finalMap gen
  have bc : BaseChange V W j := ground_change _ _
  obtain ⟨E,T,mE,ev⟩ := IU11121.Extension.evaluation_map it.presentation gen L
  have sm : W.AtMost (j L) W.omegaTwo := by
    have n := bc.bound (tags.size gch alph)
    have e : j V.omegaTwo = W.omegaTwo := iteration_omegaTwo gch gen
    exact e ▸ n
  apply image_small mE sm
  intro x mx
  obtain ⟨a,ma,late⟩ := late_stream gen ((sp x).mp mx)
  obtain ⟨i,mi,ai⟩ := split_above split ma
  have h := split.1 _ mi
  obtain ⟨step⟩ := random_step gen h mi
  obtain ⟨u,mu,e⟩ := late i h ((ord_mem V.laws.omegaTwo_spec.1.1 h).1 _ ai) _ step
  obtain ⟨K,z,mk,t,eq⟩ := prefix_real_tag book gch gen h (split.2.1 _ mi) step alph code lab mu
  have mz := (tags z).mpr ⟨K,V.laws.omegaTwo_spec.1.1.1 _ h _ mk,t⟩
  exact ⟨j z,(bc.mem _ _).mpr mz,(ev _ mz).trans (eq.trans e)⟩

end
end IU11121.Spectra.FreshRows
