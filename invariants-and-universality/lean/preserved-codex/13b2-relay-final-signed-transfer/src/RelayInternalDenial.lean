import RelayInternalStages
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

def failsAt (M : Presentation O) (g : Generic O G) (θ : SilverLanguage.Formula (Fin 2))
    (τ : V.obj) := ∀ a, ¬ silverAt (extension M g) θ (g.name τ) a

theorem voted_denial (M : Presentation O) (g : Generic O G)
    (θ : SilverLanguage.Formula (Fin 2)) (h : failsAt M g θ τ) :
    ∃ p ∈ G, ∀ w, ¬ canOffer V (silverReversed θ) M.edges τ p w := by
  let φ := silverReversed θ
  let s := V.env τ
  have a : (Formula.all (.imp φ .bot)).holds (extension M g).mem (g.name ∘ s) := by
    intro x t
    exact h x ((silver_realize (V := extension M g) θ ![1,0] ![g.name τ,x]
      (push x (g.name ∘ s)) (by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl)).mp t)
  obtain ⟨p,i,t⟩ := (satisfaction M g _ s).mp a
  refine ⟨p,i,?_⟩
  rintro w ⟨q,l,z⟩
  rw [Interpret] at t
  obtain ⟨r,u,y⟩ := t w q l
  rw [Interpret] at y
  have e := (M.edge _ _).mp u
  have k : push w s = Arg V w τ τ := by
    funext n
    rcases n with _|(_|_) <;> rfl
  rw [k] at y
  obtain ⟨_,_,v⟩ := y r ((M.edge _ _).mpr (self e.1)) (offer_mono (M := M) z e)
  rw [Interpret] at v
  exact v

theorem denial_vote (M : Presentation O) (g : Generic O G) (θ : SilverLanguage.Formula (Fin 2))
    (h : p ∈ G) (d : ∀ w, ¬ canOffer V (silverReversed θ) M.edges τ p w) :
    failsAt M g θ τ := by
  intro x j
  obtain ⟨w,rfl⟩ := as_name g x
  obtain ⟨q,i,v⟩ := (silver_reversed M g θ τ w).mp j
  obtain ⟨u,_,k,l⟩ := g.directed _ h _ i
  exact d w ⟨_,(M.edge _ _).mpr k,lower_vote M l v⟩

end IU13B2.Dyadic.InternalTree.Loom
