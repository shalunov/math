import IU11121RowsEarlierSettled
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

theorem TapeJob.settle_one (job : TapeJob book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (fr : StageFrame book gen mi W ι H₁) (m : V.mem i I)
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃)
    (prior : ∀ j, V.mem j I → V.mem j i →
      Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι j) X₃) :
    Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι i) X₃ := by
  obtain ⟨w,lab⟩ := job.label m
  obtain ⟨S,here⟩ := job.earlier_supply seed mi m
  obtain rfl := fr.source (job.later _ m) here av
  have ex := fr.earlier_exist job.trials here prior
  obtain ⟨pref,_⟩ := job.answer gen gs mi m lab here ex
  obtain ⟨_,mf⟩ := job.names
  exact ⟨_,(fr.tape mf lab).mpr rfl,(fr.pending (j:=i) (fun _ e => e) here.sub).mpr pref.1,
    fun _ t => ((fr.tape mf lab).mp t).symm⟩

theorem TapeJob.settle (job : TapeJob book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (bc : BaseChange V W ι) (std : StandardApp W) (inside : ContainsFilter V W ι G' H₁)
    (views : ∀ i, V.mem i I → Visible D₀ G₀ i G')
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃) :
    ∀ i, W.mem i (ι I) → Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) i X₃ := by
  apply settled_induction std
  intro i mi prior
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mi
  obtain ⟨fr⟩ := stage_frame book gen (job.index mj) bc std (views j mj) inside
  exact job.settle_one seed gs fr mj av fun _ a b => prior _ ((bc.mem _ _).mpr a) ((bc.mem _ _).mpr b)

theorem TapeJob.fully_settled (job : TapeJob book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃) (bc : BaseChange V W ι) (std : StandardApp W)
    (inside : ContainsFilter V W ι G₀ H₁) :
    ∀ i, V.mem i I → Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι i) X₃ :=
  fun _ m => job.settle seed gs bc std inside
    (fun _ a => visible_all gen (job.index a)) av _ ((bc.mem _ _).mpr m)

end
end IU11121.Spectra.FreshRows
