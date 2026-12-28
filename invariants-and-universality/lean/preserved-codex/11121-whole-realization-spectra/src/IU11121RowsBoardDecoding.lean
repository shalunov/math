import IU11121RowsSampleChange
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

variable {test : V.obj → V.obj → Prop}

def BoardDecoding (V : ZFCModel.{0}) (G D J C R T A I z : V.obj) :=
  ∀ i, V.mem i I → ∃ p F, BoardAt V G D i F ∧
    (∀ x, V.mem x p ↔ V.mem x C ∧ SampledCell V (BoardStem V G D J) R T i x) ∧
    ∀ y, V.mem y F ↔ ReadDigit V p (V.app A i) z y

theorem board_decoding (gen : Generic D₀.order G₀)
    (sc : LayerSchedule D₀ book r X B U f) (re : Records D₀ book r X f g)
    (run : IterationRun D₀ book g)
    (fus : ExactFusion D₀ g s) (gs : s ∈ G₀)
    (clock : CellClock V C R) (req : CellRequirements D₀ book R U)
    (code : AboveFormula φ) (tr : TraceCode V φ J book.conditions book.edges B R U f Y T)
    (ss : V.sub I Y) (dom : ∀ i, V.mem i I → Dom V.toSets s i)
    (pack : TrialIndex V K L I b a A) (sq : V.Product V.omega V.omega K)
    (bc : BaseChange V W ι) (std : StandardApp W) (inside : ContainsFilter V W ι G₀ H₁)
    (mz : W.Map X₃ (ι L) W.two)
    (hits : SimultaneousRuns W H₁ (ι book.conditions) (ι K) (ι A) (ι I) (ι s) X₃) :
    BoardDecoding W H₁ (ι book.conditions) (ι J) (ι C) (ι R) (ι T) (ι A) (ι I) X₃ := by
  intro j mj
  obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp mj
  have active := dom i mi
  have idx := Supported.dom (J:=J) fus.valid.1.1 active
  obtain ⟨fr⟩ := stage_frame book gen idx bc std (visible_all gen idx) inside
  obtain ⟨p,F,hp,bf,eq⟩ := fr.digit gs active pack sq mi mz (hits _ ((bc.mem _ _).mpr mi))
  rw [← bc.app pack.2.2.1 mi] at eq
  refine ⟨p,F,bf,?_,eq⟩
  intro x
  have h := fr.exact_entry (board_rule book gen bc std inside)
    sc re run fus gs clock req code tr (ss _ mi) active hp x
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨x,mx,rfl,t⟩
    exact ⟨(bc.mem _ _).mpr mx,(bc.sampled _).mpr t⟩
  rintro ⟨m,t⟩
  obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp m
  exact ⟨x,mx,rfl,(bc.sampled _).mp t⟩

end
end IU11121.Spectra.FreshRows
