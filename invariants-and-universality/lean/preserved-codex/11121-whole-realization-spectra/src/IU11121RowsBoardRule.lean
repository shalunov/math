import IU11121RowsBoardAt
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

def BoardStem (V : ZFCModel.{0}) (G C J i x : V.obj) :=
  V.mem i J ∧ ∃ F, BoardAt V G C i F ∧ V.sub x F

def SeenIn (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (G : W.obj) (C J i x : V.obj) :=
  BoardStem W G (ι C) (ι J) (ι i) (ι x)

theorem board_rule (book : ScaleBook D₀) (gen : Generic D₀.order G₀)
    (bc : BaseChange V W ι) (std : StandardApp W) (inside : ContainsFilter V W ι G₀ H₁) :
    StemRule D₀ book G₀ (SeenIn V W ι H₁ book.conditions J) := by
  have frames (i) (mi : V.mem i J) :=
    stage_frame book gen mi bc std (visible_all gen mi) inside
  constructor
  · intro p i x gp h
    obtain ⟨fr⟩ := frames i h.choose
    obtain ⟨F,b⟩ := fr.board_at
    exact ⟨(bc.mem _ _).mpr h.choose,F,b,fr.stem b gp h⟩
  rintro i x y ⟨mi,F,h,sx⟩ ⟨_,Y,k,sy⟩ ⟨l,a,b,hx,hy,ne⟩
  obtain ⟨fr⟩ := frames i ((bc.mem _ _).mp mi)
  obtain rfl := fr.det h k
  obtain ⟨_,⟨_,⟨_,mf⟩,_⟩⟩ := h
  exact ne (bc.inject ((map_at mf (sx _ ((bc.edge _ _ _).mpr hx))).symm.trans
    (map_at mf (sy _ ((bc.edge _ _ _).mpr hy)))))

theorem StageFrame.exact_entry (fr : StageFrame book gen mi W ι H₁)
    (rule : StemRule D₀ book G₀ test)
    (sc : LayerSchedule D₀ book r X A U f) (re : Records D₀ book r X f g)
    (run : IterationRun D₀ book g)
    (fus : ExactFusion D₀ g s) (gs : s ∈ G₀)
    (clock : CellClock V C R) (req : CellRequirements D₀ book R U)
    (code : AboveFormula φ) (tr : TraceCode V φ J book.conditions book.edges A R U f K T)
    (mk : V.mem i K) (di : Dom V.toSets s i)
    (v : StageValue W H₁ (ι book.conditions) (ι i) (ι (V.app s i)) Y₃)
    (z : W.obj) : W.mem z Y₃ ↔
      ∃ x, V.mem x C ∧ ι x = z ∧ SampledCell V test R T i x := by
  obtain rfl := fr.read.mp v
  refine (fr.base.members ((prefix_generic gen mi).name (V.app s i)) z).trans ?_
  have e := exact_test gen rule sc re run fus gs clock req code tr mi mk di
  constructor
  · rintro ⟨u,m,rfl⟩
    obtain ⟨x,mx,rfl,t⟩ := (e u).mp m
    exact ⟨x,mx,(fr.ground _).symm,t⟩
  rintro ⟨x,mx,rfl,t⟩
  exact ⟨_,(e _).mpr ⟨x,mx,rfl,t⟩,fr.ground x⟩

end
end IU11121.Spectra.FreshRows
