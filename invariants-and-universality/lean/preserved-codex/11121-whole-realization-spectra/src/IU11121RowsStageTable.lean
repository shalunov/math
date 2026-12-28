import IU11121RowsStableForcing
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


variable {st : V.obj → Forcing.Stage V.toSets}
  {J₀ C₀ E₀ A₀ R₀ B₀ : V.obj}

structure StageTable (V : ZFCModel.{0}) (st : V.obj → Forcing.Stage V.toSets)
    (J₀ C₀ E₀ A₀ R₀ : V.obj) where
  code : ∀ i, V.mem i J₀ → Presentation (V := V) (st i).forcing
  conditions : ∀ i hi t, V.atPair C₀ i t ↔ t = (code i hi).carrier
  edges : ∀ i hi t, V.atPair E₀ i t ↔ t = (code i hi).edges
  carrier : ∀ i, V.mem i J₀ → ∀ t, V.atPair A₀ i t ↔ t = (st i).carrier
  relation : ∀ i, V.mem i J₀ → ∀ t, V.atPair R₀ i t ↔ t = (st i).relation

def smallSegment (V : ZFCModel.{0}) (st : V.obj → Forcing.Stage V.toSets)
    (J₀ B₀ : V.obj) : Forcing.Order V.toSets where
  valid p := Forcing.Condition st J₀ p ∧ ∀ i a, V.atPair p i a → V.mem a B₀
  below := Forcing.Extension st J₀
  refl p h := (segment st J₀ V.laws).refl p h.1
  trans h k l := (segment st J₀ V.laws).trans h.1 k.1 l.1

def inSegment (V : ZFCModel.{0}) (J₀ C₀ E₀ A₀ B₀ ω₀ p : V.obj) : Prop :=
  (∃ s, V.sub s J₀ ∧ V.AtMost s ω₀ ∧ V.Map p s B₀) ∧
  ∀ i, V.mem i J₀ → ∃ u c e a, Forcing.Prefix V.toSets p i u ∧
    V.atPair C₀ i c ∧ V.atPair E₀ i e ∧ V.atPair A₀ i a ∧ V.mem u c ∧
    ∀ n, V.atPair p i n → stageAccept V e u n a

def extendsSegment (V : ZFCModel.{0}) (J₀ E₀ R₀ p q : V.obj) : Prop :=
  (∀ i, Dom V.toSets q i → Dom V.toSets p i) ∧
  ∀ i, V.mem i J₀ → ∀ u v, Forcing.Prefix V.toSets p i u → Forcing.Prefix V.toSets q i v →
    ∃ e r, V.atPair E₀ i e ∧ V.atPair R₀ i r ∧ V.atPair e u v ∧
      ∀ a b, V.atPair p i a → V.atPair q i b → stageBelow V e u a b r

theorem dInSegment (V : ZFCModel.{0}) (j c e a b o p : ℕ) :
    V.D (fun z => inSegment V (z j) (z c) (z e) (z a) (z b) (z o) (z p)) := by
  unfold inSegment Forcing.Prefix
  repeat' first | apply dAccept | apply D.atom | apply D.atPair | apply D.orderedEq | apply D.graph | apply D.atMost | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

theorem dExtendsSegment (V : ZFCModel.{0}) (j e r p q : ℕ) :
    V.D (fun z => extendsSegment V (z j) (z e) (z r) (z p) (z q)) := by
  unfold extendsSegment Forcing.Prefix Dom
  repeat' first | apply dBelow | apply D.atom | apply D.atPair | apply D.orderedEq | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

end
end IU11121.Spectra.FreshRows
