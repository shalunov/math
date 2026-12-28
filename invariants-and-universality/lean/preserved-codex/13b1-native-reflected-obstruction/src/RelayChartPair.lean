import RelayChartJoin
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

theorem pair_real_event (d₁ : Grid V π) (p : BorelMap V f) (q : BorelMap V g) (z : V.obj) :
    Event V (fun t => pairReal V π z (V.app f t) (V.app g t)) := by
  by_cases r : registered V π z
  · obtain ⟨L,K,i,j⟩ := r
    obtain ⟨h,_,_,c⟩ := saved_iff.mp j
    obtain ⟨v,b,w⟩ := join_event d₁ p q
    apply (pull_event b (borel_circuit c K h.2.2.1)).agree
    intro t m
    constructor
    · exact fun a => ⟨L,K,i,j,_,(b.1.2 _ m).1,w _ m,a⟩
    rintro ⟨_,_,_,k,u,_,l,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := same_deck h k.1
    have a : u = V.app v t := V.laws.ext _ _ (fun n => (l n).trans (w _ m n).symm)
    rwa [← a]
  apply (constant_event V False).agree
  intro t _
  exact ⟨False.elim,fun ⟨_,_,_,h,_⟩ => r ⟨_,_,_,h⟩⟩

def fourMatrix (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop) :=
  ∃ W : V.obj → V.obj → V.obj → V.obj → Prop,
    (∀ f g a b, BorelMap V f → BorelMap V g → BorelMap V a → BorelMap V b →
      Event V (fun t => W (V.app f t) (V.app g t) (V.app a t) (V.app b t))) ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) →
      (P x y ↔ ∃ u, V.mem u (C V) ∧ ∀ v, V.mem v (C V) → W x y u v)

theorem realMatrix.freeze {P : (Nat → V.obj) → Prop} {s : Nat → V.obj}
    (j : realMatrix V P) (z : ∀ i, V.mem (s i) (C V)) :
    fourMatrix V (fun x y => P (push x (push y s))) := by
  obtain ⟨W,h,e⟩ := j
  choose K b k using fun i => atReal_constant V (z i)
  refine ⟨fun x y => W (push x (push y s)),?_,fun _ _ _ _ => e _⟩
  intro f g a b₀ p q r t
  have H : ∀ i, BorelMap V (push f (push g K) i)
    | 0 => p
    | 1 => q
    | i+2 => b i
  apply (h _ H a b₀ r t).agree
  intro t m
  have u : valuesAt V (push f (push g K)) t = push (V.app f t) (push (V.app g t) s) := by
    funext i
    match i with
    | 0 | 1 => rfl
    | i+2 => exact k i _ m
  rw [u]

end IU13B2.Dyadic.InternalTree.Loom
