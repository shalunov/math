import IU11121RowsProbeTrace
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

def Signal (V : ZFCModel.{0}) (θ : Formula) (J C E A R U f i l y : V.obj) :=
  ∃ n p F h a S B q F' h' a' S' B' H x T, n = V.succ l ∧
    V.atPair f l (stageRecord V p F h a S B) ∧
    V.atPair f n (stageRecord V q F' h' a' S' B') ∧ V.mem i F' ∧ QueryAt V R n x ∧
    AsksFor V U p n i H ∧ CellPanel V θ J C E A F' H p q i x T ∧ V.mem y T

theorem signalD (V : ZFCModel.{0}) (θ : Formula) (J C E A R U f i l y : Nat) :
    V.D (fun z => Signal V θ (z J) (z C) (z E) (z A) (z R) (z U) (z f) (z i) (z l) (z y)) := by
  unfold Signal AsksFor QueryAt
  repeat' first | apply panelD | apply recordPairD | apply D.succEq | apply D.orderedEq |
    apply D.atom | apply D.atPair | apply D.both | apply D.some

def TraceCode (V : ZFCModel.{0}) (θ : Formula) (J C E A R U f K T : V.obj) :=
  ∀ z, V.mem z T ↔ ∃ i l y t, z = V.ordered i t ∧ t = V.ordered l y ∧
    V.mem i K ∧ Signal V θ J C E A R U f i l y

theorem traceCodeD (V : ZFCModel.{0}) (θ : Formula) (J C E A R U f K T : Nat) :
    V.D (fun z => TraceCode V θ (z J) (z C) (z E) (z A) (z R) (z U) (z f) (z K) (z T)) := by
  unfold TraceCode
  repeat' first | apply signalD | apply D.orderedEq | apply D.atom | apply D.both |
    apply D.iff | apply D.every | apply D.some

theorem TraceCode.at (h : TraceCode V φ J C E A R U f K T) :
    V.atPair T i (V.ordered l y) ↔ V.mem i K ∧ Signal V φ J C E A R U f i l y := by
  constructor
  · intro m
    obtain ⟨i',l',y',t,e,rfl,j,k⟩ := (h _).mp m
    obtain ⟨rfl,b⟩ := ordered_inj (M:=V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) b
    exact ⟨j,k⟩
  exact fun ⟨j,k⟩ => (h _).mpr ⟨_,_,_,_,rfl,rfl,j,k⟩

end
end IU11121.Spectra.FreshRows
