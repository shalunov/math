import IU11121RowsNearForecast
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

variable {G₃ D₃ : W.obj}

structure ReadingInput (V : ZFCModel.{0}) (K J L I B C R T Q E A : V.obj) : Prop where
  ord : V.Ordinal L
  support : V.sub I L
  later : V.sub E I
  indices : V.AtMost I V.omega
  bits : V.AtMost J V.omega
  stems : V.AtMost B V.omega
  finite : ∀ x, V.mem x B → FiniteSet V x
  cells : V.AtMost C V.omega
  trace : SmallTrace V I B T
  posts : SmallPosts V I B Q
  trial : ∃ a d, V.Map A E d ∧ ∀ i, V.mem i E → V.Map (V.app A i) V.omega a
  rows : ∀ i, V.mem i E → WalkingRows V K J (V.app A i)

structure ReadingData (V : ZFCModel.{0}) (K J X b L I B C R T Q E A F f h v S U : V.obj) : Prop where
  input : ReadingInput V K J L I B C R T Q E A
  pred : Predicts V X I B C R T A E F f
  post : PostedTable V X b f Q v
  book : DeckBook V X C R T f E h
  tests : WalkTests V K J X b C E A h S U
  sub : ∀ x, V.mem x B → V.sub x U

structure ReadingWindows (V : ZFCModel.{0}) (J H I B C R T E A f h v S U : V.obj) : Prop where
  trace : TraceWindows V J H I B C R T f
  trial : TrialWindows V J H C E A h S U
  post : ∀ n, V.mem n V.omega → OnWindow V J H (fun z => V.mem z (V.app v n))

structure FinalBoard (V : ZFCModel.{0}) (G D L I B C R T E A F z : V.obj) : Prop where
  decode : BoardDecoding V G D L C R T A E z
  det : ∀ i, V.mem i E → ∀ u v, BoardAt V G D i u → BoardAt V G D i v → u = v
  fixed : ∀ i, V.mem i I → ¬V.mem i E → ∀ x, V.mem x B →
    (V.atPair F i x ↔ BoardStem V G D L i x)

theorem ReadingInput.compile (inp : ReadingInput V K J L I B C R T Q E A)
    (std : StandardApp V) (law : Data V J X b c g μ) (F : V.obj) :
    ∃ f h v S U, ReadingData V K J X b L I B C R T Q E A F f h v S U ∧
      Shield V X J b (fun H => ReadingWindows V J H I B C R T E A f h v S U) := by
  obtain ⟨f,v,pred,post⟩ := forecast_table std law inp.bits inp.ord inp.support inp.trace
    inp.finite inp.cells inp.posts inp.rows R F
  obtain ⟨h,book⟩ := deck_book std X C R T f E
  obtain ⟨S,U,tests,sub⟩ := walk_tests std law inp.bits inp.trace inp.finite inp.stems
    inp.cells (ZFCModel.trans (sub_bound inp.later) inp.indices) inp.rows pred book
  have ev := forecast_measurable std law inp.bits inp.trace inp.finite inp.cells inp.rows pred
  have tr := trace_shield std law inp.trace inp.indices inp.stems inp.cells ev R
  have w := TrialWindows.shield std law tests
  have s := shield_map law.alg.1 post.1 (V.refl_bound _)
  exact ⟨f,h,v,S,U,⟨inp,pred,post,book,tests,sub⟩,
    (tr.and (w.and s)).mono (fun _ _ m => ⟨m.1,m.2.1,m.2.2⟩)⟩

end
end IU11121.Spectra.FreshRows
