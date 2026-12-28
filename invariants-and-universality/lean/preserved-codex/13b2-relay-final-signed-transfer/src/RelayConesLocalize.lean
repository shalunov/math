import RelayConesInternalOmega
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

open IU11121.Hull

def combineLaws : List Formula → Formula
  | [] => .imp .bot .bot
  | θ :: q => both θ (combineLaws q)

theorem combineLaws.iff (V : ZFCModel.{0}) (H : V.obj) (s : Nat → V.obj) (l : List Formula) :
    Sat V H s (combineLaws l) ↔ ∀ θ ∈ l, Sat V H s θ := by
  induction l with
  | nil => simp [combineLaws,Sat]
  | cons p l ih => simp [combineLaws,inside_both,ih]

theorem scope_true (V : ZFCModel.{0}) (φ : Formula) (j : Nat) (r : Nat → Nat)
    (t s : Nat → V.obj) (a : ∀ i, t (r i) = s i) :
    (scopeBy j r φ).holds V.mem t ↔ Sat V (t j) s φ := by
  induction φ generalizing j r t s with
  | eq _ _ | mem _ _ => simp only [scopeBy,Sat,Formula.holds,a]
  | bot => exact Iff.rfl
  | imp p q h k => exact imp_congr (h _ _ _ _ a) (k _ _ _ _ a)
  | all p h =>
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply h (j+1) (push 0 (fun i => r i + 1)) (push x t) (push x s)
    rintro (_|i)
    · rfl
    exact a i

def innerTrue (l : List Formula) : Formula :=
  ex (both (.mem 3 0) (both (.mem 1 0) (both
    (.all (.imp (.mem 0 1) (subset 0 1)))
    (both (.all (.imp (subset 0 2) (.mem 0 1)))
      (scopeBy 0 (push 1 (fun _ => 2)) (combineLaws l))))))

def localLaw (l : List Formula) : Formula :=
  .all (.all (.all (.imp omegaCode (innerTrue l))))

def basePoint (V : ZFCModel.{0}) := push V.omega (V.env V.empty)

theorem localLaw.full (V : ZFCModel.{0}) (l : List Formula)
    (h : ∀ x, ∃ H, V.mem x H ∧ V.mem V.omega H ∧ V.isTrans H ∧ V.mem (C V) H ∧
      ∀ θ ∈ l, Sat V H (basePoint V) θ)
    (s : Nat → V.obj) : (localLaw l).holds V.mem s := by
  intro x b o g
  obtain ⟨rfl,rfl⟩ := omegaCode.full V (push o (push b (push x s))) g
  obtain ⟨H,i,m,k,c,v⟩ := h x
  apply (holds_ex V.toSets _ _).mpr
  refine ⟨H,?_⟩
  simp only [holds_both V.toSets]
  refine ⟨i,m,fun _ p _ => k _ p _,fun a t => k _ c a ((V.laws.power_spec _ _).mpr t),?_⟩
  apply (scope_true V _ _ _ _ (basePoint V) ?_).mpr ((combineLaws.iff _ _ _ _).mpr v)
  rintro (_|i) <;> rfl

end IU13B2.Dyadic.InternalTree.Loom
