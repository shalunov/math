import RelaySquareTransfer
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

theorem planeBorel.trace (p : planeBorel V A) (a : ContinuousBits V f) (b : ContinuousBits V g) :
    Event V (fun t => V.atPair A (V.app f t) (V.app g t)) := by
  obtain ⟨_,h,q⟩ := p
  obtain ⟨w,c⟩ := planeChart.exists h a b
  obtain ⟨_,u⟩ := inverse V (C V) w A
  refine ⟨_,q.pull c.1 (fun _ _ r => ⟨r.1,fun i => c.continuous a b r i⟩) u,?_⟩
  intro x m
  rw [(pulls_iff c.1).mp u,and_iff_right m,c.2 _ m]
  rfl

theorem planeBorel.function (p : planeBorel V A) (m : V.Map A (C V) (C V)) : BorelMap V A := by
  obtain ⟨π,d⟩ := grid_exists V
  obtain ⟨_,_,k,a,b⟩ := projection_charts d
  exact single_graph d k a m (p.trace a b)

theorem binaryBT.total (h : binaryBT V) (m : V.Map A (C V) (C V)) (p : coincidence V A) :
    BorelMap V A := by
  obtain ⟨v,t⟩ := p.traces m
  apply planeBorel.function _ m
  apply h _ _ v t
  intro x k
  obtain ⟨a,b,e⟩ := m.1 _ k
  exact ⟨_,_,b,(m.2 _ b).1,e⟩

theorem binaryBT.both (h : binaryBT V) : kernelConclusion V ∧ totalConclusion V :=
  ⟨h.kernels,fun _ m p => h.total m (fun _ t => p _ (continuous_borel t))⟩

def unresolvedGame (V : ZFCModel.{0}) :=
  ∃ A, (∀ z, V.mem z A → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ z = V.ordered x y) ∧
    vertical V A ∧ closedTests V A ∧ ¬planeBorel V A ∧ deltaTwoPair V A ∧
    (∀ π, Grid V π → ∀ u v β, ¬ hardPair V π A u v β) ∧ undeterminedComparison V A

def graphConclusions (V : ZFCModel.{0}) :=
  closedBT V ∧ binaryBT V ∧ kernelConclusion V ∧ totalConclusion V

theorem square_alternative
    (r : ∀ A, closedTests V A → vertical V A → deltaTwoPair V A ∧
       (∀ π, Grid V π → ∀ u v β, ¬ hardPair V π A u v β) ∧
       ((∀ z, V.mem z A → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ z = V.ordered x y) →
         planeBorel V A ∨ undeterminedComparison V A)) :
    graphConclusions V ∨ unresolvedGame V := by
  by_cases h : closedBT V
  · exact .inl ⟨h,h.binary,h.binary.both⟩
  unfold closedBT at h
  push Not at h
  obtain ⟨A,p,e,t,n⟩ := h
  obtain ⟨i,b,q⟩ := r _ t e
  exact .inr ⟨A,p,e,t,n,i,b,(q p).resolve_left n⟩

theorem unresolvedGame.not_determined (h : unresolvedGame V) : ¬deltaGames V := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,R,_,_,_,p,q,w⟩ := h
  exact fun d => w (d R p.1 q)

end IU13B2.Dyadic.InternalTree.Loom
