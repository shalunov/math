import IU11121RowsAdjacentTape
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

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

theorem TapeCycle.successor_run (job : TapeCycle book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (fr : StageFrame book gen mi W ι H₁) (m : V.mem i I)
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃)
    (prior : ∀ j, V.mem j I → V.mem j i →
      Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι j) X₃)
    (pre : Previous V I i j) :
    ∃ y, TapeValue W H₁ (ι book.conditions) (ι f) (ι i) y ∧
      HasRun W H₁ (ι book.conditions) (ι K) (ι A) (ι p) (ι j) y := by
  let M := Before book gen mi
  let c := earlier book gen mi
  let g := prefix_generic gen mi
  have bc : BaseChange V M c := ground_change _ _
  obtain ⟨w,S,lab,rfl,here,pref,_⟩ := job.reply seed gs fr m av prior
  have oi := ord_mem D₀.ord mi
  obtain ⟨frame⟩ := stage_frame book gen (job.index pre.1) bc (normalized _ _)
    (visible_earlier gen mi pre.2.1) (before_filter book gen mi)
  obtain ⟨z,y,zc,e,yv,py,run⟩ := job.achieve seed gs frame pre.1 here (by
    intro a ma aj
    have ai := oi.1 _ pre.2.1 _ aj
    exact fr.earlier_settled ai here.sub (prior _ ma ai))
  obtain ⟨_,mh⟩ := job.trials.masks
  rw [← bc.app mh pre.1] at e
  have sys := job.trials.lift bc
  have pend := (bc.predecessor.mpr pre).pending (bc.ord oi) sys zc e yv py
  have rr := pref.2 ⟨z,pend,pre.congr bc oi run⟩ _ (bc.predecessor.mpr pre)
  have r := rr.lift fr.base (fr.keeps pre.2.1) fr.sub sys ((bc.mem _ _).mpr pre.1) pref.1.1.1
  unfold c at r
  simp only [fr.ground] at r
  obtain ⟨_,mf⟩ := job.names
  exact ⟨_,(fr.tape mf lab).mpr rfl,r⟩

end
end IU11121.Spectra.FreshRows
