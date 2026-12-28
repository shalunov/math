import RelayGameMatrix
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

def leadPlay (V : ZFCModel.{0}) (s : V.obj) :=
  V.Map s (C V) (C V) ∧ ∀ n, V.mem n V.omega →
    ∀ x y, V.mem x (C V) → V.mem y (C V) → MatchesWord V x y n →
      (V.mem n (V.app s x) ↔ V.mem n (V.app s y))

def replyPlay (V : ZFCModel.{0}) (s : V.obj) :=
  V.Map s (C V) (C V) ∧ ∀ n, V.mem n V.omega →
    ∀ x y, V.mem x (C V) → V.mem y (C V) → MatchesWord V x y (V.succ n) →
      (V.mem n (V.app s x) ↔ V.mem n (V.app s y))

def won (V : ZFCModel.{0}) (R : V.obj) :=
  (∃ s, leadPlay V s ∧ ∀ y, V.mem y (C V) → V.atPair R (V.app s y) y) ∨
    ∃ s, replyPlay V s ∧ ∀ x, V.mem x (C V) → ¬V.atPair R x (V.app s x)

def deltaGames (V : ZFCModel.{0}) :=
  ∀ R, (∀ t, V.mem t R → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y) →
    deltaTwoPair V R → won V R

theorem comparisonGame.code (π A : V.obj) (a : BorelMap V f) (b : BorelMap V g) (β : Prop) :
    ∃ R, V.Rel (C V) (C V) R (comparisonGame V π A f g β) := by
  obtain ⟨R,r⟩ := V.relate (C V) (C V) (push V.omega (push π (push A (push f (V.env g)))))
    (fun s => relationWF V (s 2) (s 3) (s 0) ↔
      ((∃ u v, V.atPair (s 5) (s 1) u ∧ V.atPair (s 6) (s 1) v ∧ V.atPair (s 4) u v) ↔ β))
    (by
      unfold relationWF Bit Address
      int16410
      by_cases h : β
      · have e : (fun _ : Nat → V.obj => β) = (fun s => s 0 = s 0) :=
          funext fun _ => propext (iff_of_true h rfl)
        rw [e]
        int16410
      have e : (fun _ : Nat → V.obj => β) = (fun s => ¬s 0 = s 0) :=
        funext fun _ => propext (iff_of_false h (not_not.mpr rfl))
      rw [e]
      int16410)
  refine ⟨R,r.1,?_⟩
  intro x y m n
  refine (r.2 x y m n).trans (iff_congr Iff.rfl (iff_congr ?_ Iff.rfl))
  change (∃ u v, V.atPair f y u ∧ V.atPair g y v ∧ V.atPair A u v) ↔ V.atPair A (V.app f y) (V.app g y)
  constructor
  · rintro ⟨_,_,p,q,t⟩
    rwa [map_at a.1 p,map_at b.1 q]
  exact fun z => ⟨_,_,(a.1.2 _ n).2,(b.1.2 _ n).2,z⟩

theorem comparisonGame.delta (d : Grid V π) (h : mountedSigns V A)
    (a : BorelMap V f) (b : BorelMap V g)
    (r : V.Rel (C V) (C V) R (comparisonGame V π A f g β)) :
    deltaTwoPair V R := by
  obtain ⟨p,q⟩ := comparisonGame.matrices h d a b β
  intro τ k
  exact ⟨(p.change (fun x y m n => (r.2 x y m n).symm)).project k,
    (q.change (fun x y m n => not_congr (r.2 x y m n).symm)).project k⟩

end IU13B2.Dyadic.InternalTree.Loom
