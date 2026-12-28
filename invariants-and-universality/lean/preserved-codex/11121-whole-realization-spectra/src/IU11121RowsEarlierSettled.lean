import IU11121RowsTapeAnswer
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

theorem StageFrame.source (fr : StageFrame book gen mi W ι H₁)
    (ki : V.mem k i) {S : (Before book gen mi).obj}
    (av : AvailableTape (Before book gen mi) (atStageFilter book gen mi)
      (earlier book gen mi book.conditions) (earlier book gen mi K) (earlier book gen mi L)
      (earlier book gen mi I) (earlier book gen mi h) (earlier book gen mi A) (earlier book gen mi k)
      (earlier book gen mi τ) S)
    (out : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃) :
    fr.lift S = X₃ := by
  apply out.unique
  have step := ((fr.keeps ki).value fr.base).mpr ⟨S,av.value,rfl⟩
  simp only [fr.ground] at step
  exact step

theorem StageFrame.earlier_settled (fr : StageFrame book gen mi W ι H₁)
    (ji : V.mem j i) {S : (Before book gen mi).obj}
    (sz : ∀ z, (Before book gen mi).mem z S →
      (Before book gen mi).Map z (earlier book gen mi L) (Before book gen mi).two)
    (set : Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι j) (fr.lift S)) :
    let c := earlier book gen mi
    Settled (Before book gen mi) (atStageFilter book gen mi) (c book.conditions)
      (c I) (c L) (c h) (c f) (c j) S := by
  obtain ⟨y,t,p,u⟩ := set
  have eq := fun z => (fr.keeps ji).tape (f:=earlier book gen mi f) (y₁:=z) fr.base
  simp only [fr.ground] at eq
  obtain ⟨v,m,rfl⟩ := (eq _).mp t
  refine ⟨v,m,(fr.pending ((ord_mem D₀.ord mi).1 _ ji) sz).mp p,?_⟩
  intro z mz
  exact fr.base.inject (u _ ((eq _).mpr ⟨z,mz,rfl⟩))

theorem StageFrame.earlier_exist (fr : StageFrame book gen mi W ι H₁)
    (sys : TrialSystem V K L I h A) {S : (Before book gen mi).obj}
    (av : AvailableTape (Before book gen mi) (atStageFilter book gen mi)
      (earlier book gen mi book.conditions) (earlier book gen mi K) (earlier book gen mi L)
      (earlier book gen mi I) (earlier book gen mi h) (earlier book gen mi A) (earlier book gen mi k)
      (earlier book gen mi τ) S)
    (prior : ∀ j, V.mem j I → V.mem j i →
      Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι j) (fr.lift S)) :
    let c := earlier book gen mi
    ∃ z, Pending (Before book gen mi) (atStageFilter book gen mi) (c book.conditions)
      (c I) (c L) (c h) (c f) (c i) S z := by
  have bc : BaseChange V (Before book gen mi) (earlier book gen mi) := ground_change _ _
  have row := sys.lift bc
  obtain ⟨_,mh⟩ := row.masks
  apply pending_limit (normalized _ _) (bc.ord (ord_mem D₀.ord mi)) row.small mh
    (fun _ m => (row.row _ m).sub) av.start
  intro j mj ji
  obtain ⟨a,ma,rfl⟩ := (bc.members _ _).mp mj
  have ai := (bc.mem _ _).mp ji
  exact fr.earlier_settled ai av.sub (prior _ ma ai)

end
end IU11121.Spectra.FreshRows
