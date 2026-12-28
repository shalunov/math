import IU11121RowsBoundarySeed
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

/-- A schedule is allowed to begin at the very stage supplying its input.
Only the first-order response below the original prefix is used. -/
structure TapeCycle (book : ScaleBook D₀) (K L I h A k τ p s f : V.obj) : Prop where
  trials : TrialSystem V K L I h A
  later : ∀ i, V.mem i I → V.mem k i ∨ k = i
  dom : ∀ i, V.mem i I → Dom V.toSets p i
  ref : Forcing.Refines D₀.order s p
  names : ∃ B, V.Map f J B
  old : ∀ i, ¬ V.mem i I → ∀ a, V.atPair s i a ↔ V.atPair p i a
  move : ∀ i (mi : V.mem i J), V.mem i I →
    ∃ r u w φ, Forcing.Prefix V.toSets f i r ∧ Forcing.Prefix V.toSets p i u ∧
    V.atPair f i (V.ordered (V.app s i) w) ∧ AnswerCode (MoveAnswer TapeMove) φ ∧
    StageMove V φ (book.table.code i mi).carrier (book.table.code i mi).edges
      (D₀.stages i).carrier (D₀.stages i).relation u (V.app p i)
        (V.ordered i (V.ordered (tapeRequest V book.conditions K I L A h p k τ) r)) (V.app s i) w

theorem tape_cycle [Countable V.obj] (book : ScaleBook D₀) (sys : TrialSystem V K L I h A)
    (later : ∀ i, V.mem i I → V.mem k i ∨ k = i) (hp : D₀.order.valid p)
    (dom : ∀ i, V.mem i I → Dom V.toSets p i) (τ : V.obj) :
    ∃ s f, TapeCycle book K L I h A k τ p s f := by
  obtain ⟨φ,code⟩ := move_answer_code tape_syntax
  obtain ⟨s,f,ref,mv,en⟩ := optimal_refinement book code hp dom
    (tapeRequest V book.conditions K I L A h p k τ)
  refine ⟨s,f,sys,later,dom,ref,mv.1,en.old,?_⟩
  intro i mi m
  obtain ⟨r,pr⟩ := prefix_exists V f i
  obtain ⟨u,pu⟩ := prefix_exists V p i
  obtain ⟨w,lab,d⟩ := en.move mv hp mi m pr pu
  exact ⟨r,u,w,φ,pr,pu,lab,code,d⟩

theorem TapeCycle.index (job : TapeCycle book K L I h A k τ p s f) (m : V.mem i I) : V.mem i J :=
  (show Supported V J p from job.ref.2.1.1.1).dom (job.dom _ m)

theorem TapeCycle.initial (job : TapeCycle book K L I h A k τ p s f)
    (pre : Forcing.Prefix V.toSets p k u) :
    Forcing.Prefix V.toSets s k u := by
  have same (i a) (m : V.mem i k) : V.atPair s i a ↔ V.atPair p i a := by
    apply job.old
    intro l
    rcases job.later i l with ki|rfl
    · exact not_self V _ ((job.trials.nested.1 _ l).1 _ ki _ m)
    exact not_self V _ m
  intro t
  rw [pre]
  constructor
  · rintro ⟨e,j,x,m,rfl⟩
    exact ⟨(same _ _ m).mpr e,j,x,m,rfl⟩
  rintro ⟨e,j,x,m,rfl⟩
  exact ⟨(same _ _ m).mp e,j,x,m,rfl⟩

end
end IU11121.Spectra.FreshRows
