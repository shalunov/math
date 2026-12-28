import RiseInterlock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

def RootPart (V : ZFCModel.{0}) (A β Y : V.obj) :=
  ∀ x, V.mem x Y ↔ V.mem x A ∧ V.mem x β

def Admitted (V : ZFCModel.{0}) (P f U : V.obj) :=
  ∀ i, V.mem i U ↔ ∃ p, V.atPair f i p ∧ V.mem p P

def RowPart (V : ZFCModel.{0}) (b : Bool) (Y f U : V.obj) :=
  ∀ z, V.mem z U ↔ ∃ a i p, z = V.ordered a i ∧ V.mem a Y ∧ V.atPair f i p ∧
    (if b then early V p a else support V p a)

def BitPart (V : ZFCModel.{0}) (θ : Formula) (b : Bool) (P L Γ o Y f U : V.obj) :=
  ∀ z, V.mem z U ↔ ∃ a i j k p t x, Quad V z a i j k ∧ V.mem a Y ∧ V.mem k o ∧
    V.atPair f i p ∧ V.atPair f j t ∧ V.atPair p a x ∧
    (if b then Yes V θ Γ a x k t else No V θ P L Γ a x k t)

def Profile (V : ZFCModel.{0}) (θ : Formula) (P L Γ o A f β n Z : V.obj) :=
  ∃ Y U D E X R S l r, Quad V Z n Y U l ∧ l = V.ordered r X ∧
    r = V.ordered D E ∧ X = V.ordered R S ∧ RootPart V A β Y ∧ Admitted V P f U ∧
    RowPart V true Y f D ∧ RowPart V false Y f E ∧ BitPart V θ true P L Γ o Y f R ∧
    BitPart V θ false P L Γ o Y f S

theorem dProfile (V : ZFCModel.{0}) (θ : Formula) (P L Γ o A f β n Z : Nat) :
    V.D (fun s => Profile V θ (s P) (s L) (s Γ) (s o) (s A) (s f) (s β) (s n) (s Z)) := by
  obtain ⟨_,h⟩ := (show Uniform (fun M s =>
      Profile M θ (s P) (s L) (s Γ) (s o) (s A) (s f) (s β) (s n) (s Z)) by
    unfold Profile RootPart Admitted RowPart BitPart Quad early support
    repeat first | apply yesF | apply noF | apply SyntaxAll.entryF | apply memF | apply pairF
                 | apply toF | apply SyntaxAll.cond | apply con | apply allF | apply exF)
  exact ⟨_,h V⟩

end IU13B2.Dyadic.InternalTree.Rise
