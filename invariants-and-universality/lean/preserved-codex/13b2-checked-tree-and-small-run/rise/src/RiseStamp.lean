import RiseCard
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

def Stamp (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o U β Z p A f n : V.obj) :=
  V.sub A H ∧ V.AtMost A o ∧ V.mem o A ∧ Closed V H F A ∧ V.Map f o A ∧
  (∀ x, V.mem x A → ∃ i, V.atPair f i x) ∧ V.mem n o ∧ V.atPair f n p ∧
  V.mem p U ∧ Profile V θ P L Γ o A f β n Z

def Appears (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o U Ω β Z δ : V.obj) :=
  ∃ p A f n, Stamp V θ P L Γ H F o U β Z p A f n ∧
    ∀ i, V.mem i A → V.mem i Ω → V.mem i δ

def Earliest (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o U Ω β Z δ : V.obj) :=
  Appears V θ P L Γ H F o U Ω β Z δ ∧
    ∀ b, V.mem b δ → ¬ Appears V θ P L Γ H F o U Ω β Z b

def Stops (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o U Ω β b : V.obj) :=
  ∀ Z δ, V.mem δ Ω → Earliest V θ P L Γ H F o U Ω β Z δ → V.mem δ b

theorem dStamp (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o U β Z p A f n : Nat) :
    V.D (fun s => Stamp V θ (s P) (s L) (s Γ) (s H) (s F) (s o) (s U) (s β)
      (s Z) (s p) (s A) (s f) (s n)) := by
  have m (i j k : Nat) : V.D (fun s => V.Map (s i) (s j) (s k)) := by
    obtain ⟨_,h⟩ := graph_mapF i j k
    exact ⟨_,h V⟩
  unfold Stamp Closed Fragment.Step
  repeat first | apply dProfile | apply dWithKey | apply m | apply ZFCModel.D.atMost | apply ZFCModel.D.sub
               | apply ZFCModel.D.atPair | apply ZFCModel.D.atom | apply ZFCModel.D.both
               | apply ZFCModel.D.imp | apply ZFCModel.D.every | apply ZFCModel.D.some

theorem dEarliest (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o U Ω β Z δ : Nat) :
    V.D (fun s => Earliest V θ (s P) (s L) (s Γ) (s H) (s F) (s o) (s U) (s Ω)
      (s β) (s Z) (s δ)) := by
  unfold Earliest Appears
  repeat first | apply dStamp | apply ZFCModel.D.atom | apply ZFCModel.D.both
               | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.every | apply ZFCModel.D.some

theorem earliest_unique (l : V.mem a V.omegaTwo) (k : V.mem b V.omegaTwo)
    (i : Earliest V θ₀ P L Γ H F o U V.omegaTwo β Z a)
    (j : Earliest V θ₀ P L Γ H F o U V.omegaTwo β Z b) : a = b := by
  rcases V.laws.omegaTwo_spec.1.1.2.2 _ _ l k with t|t|t
  · exact t
  · exact (j.2 _ t i.1).elim
  exact (i.2 _ t j.1).elim

end IU13B2.Dyadic.InternalTree.Rise
