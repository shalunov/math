import IU11121RowsPatterns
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

def ShowCode (V : ZFCModel.{0}) (φ : Formula) (J C E p f : V.obj) :=
  ∀ i x, V.atPair f i x → StemSyntax V φ J C E p i x

def ReadCodeFor (V : ZFCModel.{0}) (φ : Formula) (J C E e p L Y : V.obj) :=
  ∀ r, V.atPair e r p → ∃ t f w, V.atPair e t r ∧ V.mem f L ∧
    V.atPair Y f w ∧ ShowCode V φ J C E t f ∧ V.atPair e t w

theorem showD (V : ZFCModel.{0}) (φ : Formula) (J C E p f : Nat) :
    V.D (fun z => ShowCode V φ (z J) (z C) (z E) (z p) (z f)) := by
  unfold ShowCode
  repeat' first | apply stemSyntaxD | apply D.atPair | apply D.imp | apply D.every

theorem readForD (V : ZFCModel.{0}) (φ : Formula) (J C E e p L Y : Nat) :
    V.D (fun z => ReadCodeFor V φ (z J) (z C) (z E) (z e) (z p) (z L) (z Y)) := by
  unfold ReadCodeFor
  repeat' first | apply showD | apply D.atPair | apply D.atom | apply D.imp |
    apply D.both | apply D.every | apply D.some

theorem patternsD (V : ZFCModel.{0}) (A F D L Y : Nat) :
    V.D (fun z => Patterns V (z A) (z F) (z D) (z L) (z Y)) := by
  unfold Patterns FiniteSet Opposed StemClash
  repeat' first | apply ZFCModel.D.graph | apply ZFCModel.D.atPair |
    apply ZFCModel.D.equi | apply ZFCModel.D.atom | apply ZFCModel.D.equal |
    apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.every | apply ZFCModel.D.some |
    apply ZFCModel.D.both | apply liftatom | apply tIndex | apply tOmega

theorem shows_iff [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ)
    (hp : D₀.order.valid p) :
    ShowCode V φ J book.conditions book.edges p f ↔ Shows D₀ book p f :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => stem_iff book code hp

theorem pattern_read_iff [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ) :
    ReadCodeFor V φ J book.conditions book.edges D₀.presentation.edges p L Y ↔
      PatternRead D₀ book p L Y := by
  unfold ReadCodeFor PatternRead
  simp only [D₀.presentation.edge]
  refine forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr_right fun l => ?_
  rw [shows_iff book code l.1]

end
end IU11121.Spectra.FreshRows
