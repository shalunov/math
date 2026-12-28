import IU11121RowsEnacted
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

theorem Enacted.move [Countable V.obj] (en : Enacted D₀ I p f s)
    (moves : Moves book φ I p X f) (hp : D₀.order.valid p)
    (mi : V.mem i J) (m : V.mem i I)
    (ph : Forcing.Prefix V.toSets f i h) (pu : Forcing.Prefix V.toSets p i u) :
    ∃ w, V.atPair f i (V.ordered (V.app s i) w) ∧
      StageMove V φ (book.table.code i mi).carrier (book.table.code i mi).edges
        (D₀.stages i).carrier (D₀.stages i).relation u (V.app p i)
          (V.ordered i (V.ordered X h)) (V.app s i) w := by
  obtain ⟨q,w,k,mv⟩ := moves.read hp mi m ph pu
  rw [en.support.eval (en.active _ _ _ m k)]
  exact ⟨w,k,mv⟩

theorem Enacted.limits [Countable V.obj] (en : Enacted D₀ I p f s)
    (moves : Moves book φ I p X f) (hp : D₀.order.valid p) :
    NameBounds D₀ s := by
  have bound (i x) (k : V.atPair s i x) : V.mem x D₀.names ∧
      ∀ j, V.mem j J → V.mem i j → ∀ H B c e a b,
        V.atPair D₀.history j (stageRecord V H B c e a b) → V.mem x B := by
    by_cases m : V.mem i I
    · have mi := en.support.dom ⟨x,k⟩
      obtain ⟨u,pu⟩ := prefix_exists V p i
      obtain ⟨h,ph⟩ := prefix_exists V f i
      obtain ⟨_,_,comp,_⟩ := en.move moves hp mi m ph pu
      rw [← en.support.eval k]
      exact stage_name_limits D₀ mi _ comp
    have kk := (en.old _ m _).mp k
    exact ⟨hp.2 _ _ kk,fun _ mj ij _ _ _ _ _ _ row =>
      (condition_bounds hp).2 _ mj _ _ _ _ _ _ row _ _ ij kk⟩
  exact ⟨fun _ _ k => (bound _ _ k).1,fun _ mj _ _ _ _ _ _ row _ _ ij k =>
    (bound _ _ k).2 _ mj ij _ _ _ _ _ _ row⟩

theorem Enacted.refines [Countable V.obj] (en : Enacted D₀ I p f s)
    (code : AnswerCode (MoveAnswer R₁) φ)
    (moves : Moves book φ I p X f) (hp : D₀.order.valid p) :
    Forcing.Refines D₀.order s p := by
  refine refine_by_actions hp en.support (fun _ d => (en.domain _).mpr d)
    (en.limits moves hp) ?_
  intro i mi u v _ pv uv
  by_cases m : V.mem i I
  · obtain ⟨h,ph⟩ := prefix_exists V f i
    obtain ⟨_,_,mv⟩ := en.move moves hp mi m ph pv
    let P := book.table.code i mi
    have ed (G) (g : Generic (D₀.stages i).forcing G) (gu : u ∈ G) :=
      (mv.read P uv.2.1 code g (g.weaker _ gu _ uv)).1
    obtain ⟨a,b,k⟩ := book.complete i mi
    constructor
    · intro _ G g gu
      obtain ⟨_,c,e⟩ := book.correct i mi a b k G g
      exact (c _).mpr ((e _ _).mp (ed _ g gu)).1
    exact fun _ G g gu => (edge_equiv (extension P g) _ _ _).mpr (ed _ g gu)
  exact same_action hp.1 en.support mi pv uv (en.old _ m)

theorem optimal_refinement [Countable V.obj] (book : ScaleBook D₀)
    (code : AnswerCode (MoveAnswer R₁) φ)
    (hp : D₀.order.valid p) (dom : ∀ i, V.mem i I → Dom V.toSets p i) (X : V.obj) :
    ∃ s f, Forcing.Refines D₀.order s p ∧ Moves book φ I p X f ∧ Enacted D₀ I p f s := by
  obtain ⟨f,mv⟩ := move_history book code hp dom X
  obtain ⟨s,en⟩ := mv.enact hp dom
  exact ⟨s,f,en.refines code mv hp,mv,en⟩

end
end IU11121.Spectra.FreshRows
