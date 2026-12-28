import IU11121RowsClockUpdate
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

def ScheduleRule (V : ZFCModel.{0}) (φ ψ : Formula) : GroundStep V :=
  fun z n f y => ∃ p F h a S B D,
    y = stageRecord V p F h a S B ∧ V.atPair (z 8) n D ∧
    V.atPair (z 5) p (z 6) ∧ V.sub F S ∧ V.sub S (z 7) ∧
    (∀ i, V.mem i S ↔ Dom V.toSets p i) ∧ (V.Map a S (z 9) ∧ V.InjOn a S) ∧
    V.Map h F (z 9) ∧ FiniteSet V F ∧ V.sub B D ∧ FiniteSet V B ∧ EdgeCover V (z 5) p B ∧
    Queued V f n F ∧ (n = z 10 → F = z 10) ∧
    ∀ l p' F' h' a' S' B', V.atPair f l (stageRecord V p' F' h' a' S' B') →
      V.atPair (z 5) p p' ∧ (n = V.succ l → Ages V F' h' F h ∧
        ∀ i, V.mem i F → Marked V φ ψ (z 0) (z 1) (z 2) (z 3) (z 4) h p' p i)

theorem dAges (V : ZFCModel.{0}) (F₀ h₀ F h : Nat) :
    V.D (fun z => Ages V (z F₀) (z h₀) (z F) (z h)) := by
  unfold Ages
  repeat' first | apply D.sub | apply D.every | apply D.neg | apply D.imp | apply D.both |
    apply D.atPair | apply D.atom | apply liftatPair | apply tEmpty | apply tSucc | apply tIndex

theorem scheduleStepD (V : ZFCModel.{0}) (φ ψ : Formula) :
    StepCode V (ScheduleRule V φ ψ) := by
  intro ι i f y
  unfold ScheduleRule EdgeCover Queued Dom FiniteSet
  repeat' first | apply markedD | apply recordD | apply recordPairD | apply dAges |
    apply D.injection | apply D.graph | apply D.sub | apply D.equi | apply D.atPair |
    apply D.succEq | apply D.atom | apply D.every | apply D.some | apply D.both |
    apply D.imp | apply D.iff | apply lifteq | apply liftatom | apply tOmega | apply tIndex

def scheduleEnv (d : MeasuredIteration V Z J) (book : ScaleBook d) (p X : V.obj) :=
  push Z (push book.conditions (push book.edges (push book.carriers (push book.scales
    (push d.presentation.edges (push p (push J (push X (push V.omega (V.env V.empty))))))))))

def Scheduled (d : MeasuredIteration V Z J) (book : ScaleBook d) (r X n f y : V.obj) :=
  ∃ p F h a S B D, y = stageRecord V p F h a S B ∧ V.atPair X n D ∧
    Forcing.Refines d.order p r ∧ V.sub F S ∧ V.sub S J ∧
    ListedSupport V p S a ∧ V.Map h F V.omega ∧ FiniteSet V F ∧
    V.sub B D ∧ FiniteSet V B ∧ PredenseBelow d.order p B ∧
    Queued V f n F ∧ (n = V.empty → F = V.empty) ∧
    ∀ l p' F' h' a' S' B', V.atPair f l (stageRecord V p' F' h' a' S' B') →
      Forcing.Refines d.order p p' ∧ (n = V.succ l → Ages V F' h' F h ∧
        ∀ i, V.mem i F → MadeMove d book h p' p i)

end
end IU11121.Spectra.FreshRows
