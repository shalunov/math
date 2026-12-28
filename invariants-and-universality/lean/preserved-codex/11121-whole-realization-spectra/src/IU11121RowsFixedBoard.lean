import IU11121RowsReadingLift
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

theorem StageFrame.old_stem (fr : StageFrame book gen mk W ι H₁)
    (ik : V.mem i k) (x : V.obj) :
    BoardStem (Before book gen mk) (atStageFilter book gen mk)
      (earlier book gen mk book.conditions) (earlier book gen mk J) (earlier book gen mk i)
      (earlier book gen mk x) ↔ BoardStem W H₁ (ι book.conditions) (ι J) (ι i) (ι x) := by
  let c := earlier book gen mk
  have mi := D₀.ord.1 _ mk _ ik
  have bc : BaseChange V (Before book gen mk) c := ground_change _ _
  obtain ⟨a⟩ := stage_frame book gen mi bc (normalized _ _) (visible_earlier gen mk ik)
    (before_filter book gen mk)
  obtain ⟨F,hf⟩ := a.board_at
  have up : BoardAt W H₁ (ι book.conditions) (ι i) (fr.lift F) := by
    obtain ⟨U,u,b⟩ := hf
    rw [← fr.ground book.conditions,← fr.ground i]
    exact ⟨_,((fr.keeps ik).cut fr.base).mpr ⟨_,u,rfl⟩,b.up fr.base fr.sub⟩
  obtain ⟨a'⟩ := stage_frame book gen mi fr.outer fr.standard
    (by
      have prior := visible_earlier gen mk ik
      refine ⟨fr.view.sub,fun _ hp => fr.view.prior (prior.prior hp),?_⟩
      intro p hp u
      obtain ⟨q,m,k⟩ := prior.rows p hp u
      exact ⟨q,fr.view.prior m,k⟩)
    fr.inside
  have sub : W.sub (ι x) (fr.lift F) ↔ (Before book gen mk).sub (c x) F := by
    rw [← fr.ground x]
    exact fr.base.sub _ _
  constructor
  · rintro ⟨_,Y,m,e⟩
    obtain rfl := a.det m hf
    exact ⟨(fr.outer.mem _ _).mpr mi,_,up,sub.mpr e⟩
  rintro ⟨_,Y,m,e⟩
  rw [a'.det m up] at e
  exact ⟨(bc.mem _ _).mpr mi,F,hf,sub.mp e⟩

end
end IU11121.Spectra.FreshRows
