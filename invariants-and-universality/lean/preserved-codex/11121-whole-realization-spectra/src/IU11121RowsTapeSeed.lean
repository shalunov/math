import IU11121RowsSettled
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

def TapeSeed (V : ZFCModel.{0}) (L I h S : V.obj) :=
  ∃ Z b c g μ, Data V L Z b c g μ ∧ ProductClosed V Z c S ∧
    IU11121.Positive V.toSets b μ S ∧ ∀ i, V.mem i I → SectionsBounded V L Z c μ (V.app h i) S

structure AvailableTape (V : ZFCModel.{0}) (G C K L I h A k τ S : V.obj) : Prop where
  value : StageValue V G C k τ S
  unique : ∀ T, StageValue V G C k τ T → T = S
  sub : ∀ z, V.mem z S → V.Map z L V.two
  start : ∃ z, InClosure V L S z
  ready : ∀ i, V.mem i I → CanPlan V K L (V.app h i) (V.app A i) S

theorem TapeSeed.later (seed : TapeSeed V L I h S) (sys : TrialSystem V K L I h A)
    (std : StandardApp V) (std' : StandardApp W) (bc : BaseChange V W ι) :
    (∀ z, W.mem z (ι S) → W.Map z (ι L) W.two) ∧ (∃ z, InClosure W (ι L) (ι S) z) ∧
    ∀ i, W.mem i (ι I) → CanPlan W (ι K) (ι L) (W.app (ι h) i) (W.app (ι A) i) (ι S) := by
  obtain ⟨Z,b,c,g,μ,P,cl,pos,bd⟩ := seed
  have sub (z) (mz : W.mem z (ι S)) : W.Map z (ι L) W.two := by
    obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp mz
    rw [← bc.two]
    exact bc.map ((P.alg.1 _).mp (P.sub pos.1 _ mx))
  refine ⟨sub,?_,?_⟩
  · obtain ⟨x,mx⟩ := inhabited_of_ne (show S ≠ V.empty from fun m => pos.2 (m.symm ▸ P.empty))
    have m := (bc.mem _ _).mpr mx
    exact ⟨_,sub _ m,fun _ _ => ⟨_,m,fun _ _ => rfl⟩⟩
  intro i mi
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mi
  obtain ⟨_,mh⟩ := sys.masks
  obtain ⟨_,ma⟩ := sys.views
  rw [bc.app mh mj,bc.app ma mj]
  exact later_plan std std' bc P sys.bits cl pos.1 (sys.row _ mj) (bd _ mj)

variable [Countable V.obj] {gen : Generic D₀.order G₀}

def StageSeed (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mk : V.mem k J)
    (L I h τ : V.obj) :=
  TapeSeed (Before book gen mk) (earlier book gen mk L) (earlier book gen mk I)
    (earlier book gen mk h) ((prefix_generic gen mk).name τ)

theorem StageFrame.available {mk : V.mem k J}
    (fr : StageFrame book gen mk W ι H₁) (sys : TrialSystem V K L I h A)
    (seed : StageSeed book gen mk L I h τ) :
    AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ)
      (fr.lift ((prefix_generic gen mk).name τ)) := by
  have bc : BaseChange V (Before book gen mk) (earlier book gen mk) := ground_change _ _
  have res := TapeSeed.later seed (sys.lift bc) (normalized _ _) fr.standard fr.base
  simp only [fr.ground] at res
  exact ⟨fr.read.mpr rfl,fun _ m => (fr.read.mp m).symm,res.1,res.2.1,res.2.2⟩

end
end IU11121.Spectra.FreshRows
