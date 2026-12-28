import RisePriorStream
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

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def COpen (V : ZFCModel.{0}) (B : V.obj) :=
  V.sub B (C V) ∧ ∀ x, V.mem x B → ∃ k, V.mem k V.omega ∧
    ∀ y, V.mem y (C V) → MatchesWord V x y k → V.mem y B

def SequenceOf (V : ZFCModel.{0}) (F S : V.obj) :=
  V.Map F V.omega (V.power (C V)) ∧ ∀ n, V.mem n V.omega → V.mem (V.app F n) S

def UnionOf (V : ZFCModel.{0}) (F U : V.obj) :=
  ∀ x, V.mem x U ↔ ∃ n, V.mem n V.omega ∧ V.mem x (V.app F n)

def SigmaC (V : ZFCModel.{0}) (S : V.obj) :=
  V.sub S (V.power (C V)) ∧ (∀ B, COpen V B → V.mem B S) ∧
  (∀ A B, V.mem A S → (∀ x, V.mem x B ↔ V.mem x (C V) ∧ ¬ V.mem x A) → V.mem B S) ∧
  (∀ A B F, V.mem A S → V.mem B S → (∀ x, V.mem x F ↔ V.mem x A ∧ V.mem x B) → V.mem F S) ∧
  ∀ F U, SequenceOf V F S → UnionOf V F U → V.mem U S

def BorelC (V : ZFCModel.{0}) (B : V.obj) :=
  V.sub B (C V) ∧ ∀ S, SigmaC V S → V.mem B S

def TraceOf (V : ZFCModel.{0}) (A f B : V.obj) :=
  ∀ x, V.mem x B ↔ V.mem x (C V) ∧ V.atPair A x (V.app f x)

def ContinuousTests (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ f, ContinuousBits V f → ∀ B, TraceOf V A f B → BorelC V B

theorem union_of (m : V.Map F V.omega (V.power (C V))) : ∃ U, UnionOf V F U := by
  obtain ⟨U,d⟩ := V.cut (C V) (push V.omega (V.env F))
    (fun s => ∃ n B, V.mem n (s 1) ∧ V.atPair (s 2) n B ∧ V.mem (s 0) B) (by int16410)
  refine ⟨U,?_⟩
  intro x
  constructor
  · intro i
    obtain ⟨_,n,_,h,p,g⟩ := (d _).mp i
    exact ⟨n,h,(map_at m p).symm ▸ g⟩
  rintro ⟨n,h,t⟩
  exact (d _).mpr ⟨(V.laws.power_spec _ _).mp (m.2 _ h).1 _ t,n,_,h,(m.2 _ h).2,t⟩

theorem borel_union (m : V.Map F V.omega (V.power (C V)))
    (h : ∀ n, V.mem n V.omega → BorelC V (V.app F n)) (l : UnionOf V F U) :
    BorelC V U := by
  refine ⟨?_,fun _ a => a.2.2.2.2 _ _ ⟨m,fun _ t => (h _ t).2 _ a⟩ l⟩
  intro x k
  obtain ⟨_,t,b⟩ := (l _).mp k
  exact (h _ t).1 _ b

end IU13B2.Dyadic.InternalTree.Rise
