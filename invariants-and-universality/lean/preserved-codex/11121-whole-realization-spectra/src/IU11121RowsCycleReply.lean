import IU11121RowsTapeCycle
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

theorem TapeCycle.supply (job : TapeCycle book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (mi : V.mem i J) (m : V.mem i I) :
    let c := earlier book gen mi
    ∃ S, AvailableTape (Before book gen mi) (atStageFilter book gen mi) (c book.conditions)
      (c K) (c L) (c I) (c h) (c A) (c k) (c τ) S := by
  rcases job.later _ m with ki|e
  · have bc : BaseChange V (Before book gen mi) (earlier book gen mi) := ground_change _ _
    obtain ⟨fr⟩ := stage_frame book gen mk bc (normalized _ _) (visible_earlier gen mi ki)
      (before_filter book gen mi)
    exact ⟨_,fr.available job.trials seed⟩
  subst k
  exact ⟨_,own_seed job.trials seed⟩

theorem TapeCycle.reply (job : TapeCycle book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (fr : StageFrame book gen mi W ι H₁) (m : V.mem i I)
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃) (prior : ∀ j, V.mem j I → V.mem j i →
      Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι j) X₃) :
    let M := Before book gen mi
    let c := earlier book gen mi
    let g := prefix_generic gen mi
    ∃ w S, V.atPair f i (V.ordered (V.app s i) w) ∧ fr.lift S = X₃ ∧
      AvailableTape M (atStageFilter book gen mi) (c book.conditions)
        (c K) (c L) (c I) (c h) (c A) (c k) (c τ) S ∧
      Preferred M (atStageFilter book gen mi) (c book.conditions) (c K) (c I) (c L) (c A)
        (c h) (c p) (c f) (c i) S (g.name w) ∧
      PlanAt M (c K) (c L) (c (V.app h i)) (c (V.app A i)) S
        (g.name (V.app p i)) (g.name w) (g.name (V.app s i)) := by
  let P := book.table.code i mi
  let g := prefix_generic gen mi
  let M := Before book gen mi
  let c := earlier book gen mi
  have bc : BaseChange V M c := ground_change P g
  obtain ⟨S,here⟩ := job.supply seed mi m
  obtain rfl := fr.source_le (job.later _ m) here av
  obtain ⟨r,u,w,φ,pr,pu,lab,code,mv⟩ := job.move i mi m
  refine ⟨w,S,lab,rfl,here,?_⟩
  have gu := prefix_in gen mi (gen.weaker _ gs _ job.ref) pu
  have ans := mv.read P (g.valid _ gu) code g gu
  change ChoiceMove TapeMove M (atStageFilter book gen mi)
    (c (V.ordered i (V.ordered (tapeRequest V book.conditions K I L A h p k τ) r)))
    (g.name (D₀.stages i).relation) (g.name (V.app p i)) (g.name (V.app s i)) (g.name w) at ans
  rw [bc.ordered,bc.ordered,bc.request] at ans
  obtain ⟨a,b,e⟩ := book.complete _ mi
  obtain ⟨_,mh⟩ := job.trials.masks
  obtain ⟨_,ma⟩ := job.trials.views
  have act := select_tape here (job.trials.lift bc) ((bc.mem _ _).mpr m) (bc.prefix pr) ans
    (book.correct _ mi a b e _ g) (fr.earlier_exist job.trials here prior)
  rw [bc.app mh m,bc.app ma m] at act
  exact act

end
end IU11121.Spectra.FreshRows
