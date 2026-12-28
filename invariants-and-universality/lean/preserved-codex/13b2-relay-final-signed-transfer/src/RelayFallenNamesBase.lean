import RelayFallenNamesGeneric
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

theorem labelSupply.full (t : V.isTrans U) (p : V.mem P U) (l : V.mem L U) (h : OrderOn V P L)
    (r : labelSupply V U P) (w : LocalFilter V P L U (SetOf V B)) :
    ∃ Y, forcingPair V U Y P L B := by
  obtain ⟨Y,g,b⟩ := full_valuation t B
  obtain ⟨N,i,v⟩ := r.filter
  obtain ⟨q,m⟩ := w.inhabited
  refine ⟨Y,t,g,?_,p,l,(b _).mpr ⟨N,i,evaluate_filter t i v w⟩,h,w,b⟩
  intro x y
  obtain ⟨a,n,u⟩ := r.old _ y
  exact (b _).mpr ⟨a,n,evaluate_checked t y n u m (w.inside _ m).2⟩

theorem carry_order (e : Inclusion V E) (o : OrderOn V P L) : OrderOn E (e.j P) (e.j L) := by
  have a (p q) : E.atPair (e.j L) (e.j p) (e.j q) ↔ V.atPair L p q := by
    rw [IU16410.Sets.atPair,←e.ordered]
    exact e.mem _ _
  constructor
  · intro x i
    obtain ⟨p,m,rfl⟩ := (e.members _ _).mp i
    exact (a _ _).mpr (o.refl _ m)
  intro x y z m n l i j
  obtain ⟨p,b,rfl⟩ := (e.members _ _).mp m
  obtain ⟨q,c,rfl⟩ := (e.members _ _).mp n
  obtain ⟨r,d,rfl⟩ := (e.members _ _).mp l
  exact (a _ _).mpr (o.transitive _ _ _ b c d ((a _ _).mp i) ((a _ _).mp j))

theorem carry_sat (e : Inclusion V E) (U : V.obj) (s : Nat → V.obj) (θ : Formula) :
    Sat E (e.j U) (e.j ∘ s) θ ↔ Sat V U s θ := by
  induction θ generalizing s with
  | eq i j => exact ⟨e.inj _ _,congrArg e.j⟩
  | mem i j => exact e.mem _ _
  | bot => exact Iff.rfl
  | imp p q a b => exact imp_congr (a s) (b s)
  | all p a =>
    have k (x) := a (push x s)
    have d (x) : e.j ∘ push x s = push (e.j x) (e.j ∘ s) := by
      funext i; cases i <;> rfl
    simp only [d] at k
    constructor
    · intro g x i
      exact (k _).mp (g _ ((e.mem _ _).mpr i))
    intro g x i
    obtain ⟨y,m,rfl⟩ := (e.members _ _).mp i
    exact (k _).mpr (g _ m)

end IU13B2.Dyadic.InternalTree.Loom
