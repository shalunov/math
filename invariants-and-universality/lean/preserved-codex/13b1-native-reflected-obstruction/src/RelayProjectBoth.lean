import RelayProjectQuartet
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def sigmaTwoPair (V : ZFCModel.{0}) (π : V.obj) (P : V.obj → V.obj → Prop) :=
  ∃ B, BorelC V B ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (P x y ↔ ∃ u, V.mem u (C V) ∧ ∀ v, V.mem v (C V) →
      ∀ t, quartet V π x y u v t → V.mem t B)

def deltaTwoPair (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ π, Grid V π →
    sigmaTwoPair V π (fun x y => V.atPair A x y) ∧
    sigmaTwoPair V π (fun x y => ¬V.atPair A x y)

theorem fourMatrix.project {P : V.obj → V.obj → Prop} (h : fourMatrix V P)
    (j : Grid V π) : sigmaTwoPair V π P := by
  obtain ⟨W,e,a⟩ := h
  obtain ⟨f,g,b,c,p,q,r,s,w⟩ := quartet.charts j
  obtain ⟨B,k,l⟩ := e _ _ _ _ p q r s
  have test (x y u v t) (m : V.mem x (C V)) (n : V.mem y (C V))
      (o : V.mem u (C V)) (z : V.mem v (C V)) (d : quartet V π x y u v t) :
      V.mem t B ↔ W x y u v := by
    obtain ⟨d₁,d₂,d₃,d₄⟩ := w _ _ _ _ _ m n o z d
    rw [l _ d.1]
    dsimp only
    rw [d₁,d₂,d₃,d₄]
  refine ⟨B,k,?_⟩
  intro x y m n
  rw [a _ _ m n]
  constructor
  · rintro ⟨u,o,z⟩
    exact ⟨u,o,fun v l t d => (test _ _ _ _ _ m n o l d).mpr (z v l)⟩
  rintro ⟨u,o,z⟩
  refine ⟨u,o,?_⟩
  intro v d
  obtain ⟨t,c⟩ := quartet.total j x y u v
  exact (test _ _ _ _ _ m n o d c).mp (z v d t c)

theorem mountedSigns.matrices (h : mountedSigns V A) (β : Prop) :
    fourMatrix V (fun x y => V.atPair A x y ↔ β) := by
  obtain ⟨π,z,a,b,c,d,m,n,g,i,j,k,l,r,t,u,o,p,w,q,e⟩ := h
  have s := (tagParameters.restore u A π z a b c d n (registered V π z) β).mpr
    fun x y h₁ h₂ => e x y h₁ h₂ β
  exact s.matrix g (tagParameters.real i j k l r t u o p q w)

theorem mountedSigns.both_signs (h : mountedSigns V A) : deltaTwoPair V A := by
  intro π d₁
  constructor
  · apply fourMatrix.project _ d₁
    exact (h.matrices True).change (fun _ _ _ _ => by tauto)
  apply fourMatrix.project _ d₁
  exact (h.matrices False).change (fun _ _ _ _ => by tauto)

end IU13B2.Dyadic.InternalTree.Loom
