import RelaySeamPanel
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

def screens (V : ZFCModel.{0}) (Q R p i D t : V.obj) :=
  ∃ y, V.mem y D ∧ V.atPair R y p ∧
    ∃ u, V.mem u Q ∧ Bank13B2.Prefix V y i u ∧ V.atPair R t u

theorem ciScreens (Q R p i D t : Nat) :
    codesIn (fun V _ s => screens V (s Q) (s R) (s p) (s i) (s D) (s t)) :=
  ciBex D (ciAnd (ciEntry (R+1) 0 (p+1)) (ciBex (Q+1)
    (ciAnd (ciPrefix 1 (i+2) 0) (ciEntry (R+2) (t+2) 0))))

theorem ciScreenSet : codesIn (fun V _ s =>
    ¬ Bank13B2.common V (s 1) (s 2) (s 3) (s 0) ∨
    screens V (s 1) (s 2) (s 4) (s 5) (s 6) (s 0)) :=
  ciOr (ciNot (ciCommonBelow 1 2 3 0)) (ciScreens 1 2 4 5 6 0)

theorem ciRichSet : codesIn (fun V _ s => ∃ y, V.mem y (s 1) ∧ V.atPair (s 2) (s 0) y) :=
  ciBex 1 (ciEntry 3 1 0)

noncomputable def screenLaws := basicLaws [ciScreenSet.choose,ciRichSet.choose]

structure Serving (V : ZFCModel.{0}) (U J B R : V.obj) : Prop extends RestrictionBook V U J B R where
  transitive : V.isTrans U
  length : V.mem J U
  carrier : V.mem B U
  order : V.mem R U
  checkRow : admitsCut V U ciScreenSet.choose
  checkLift : admitsCut V U ciRichSet.choose

theorem Serving.earlyIn (h : Serving V U J B R) (k : Cut V B i Q) (m : V.mem i J ∨ i = J) :
    V.mem Q U := by
  obtain ⟨X,_,t,_,l,_⟩ := h.slices _ m
  have d := V.laws.ext Q X (fun r => (k r).trans (l r).symm)
  exact d.symm ▸ t

theorem Serving.screen (h : Serving V U J B R) (k : Cut V B i Q) (m : V.mem i J)
    (d : V.mem D U) (p₀ : V.mem p B) (x₀ : V.mem x Q) :
    ∃ A, V.mem A U ∧ ∀ t, V.mem t A ↔ V.mem t Q ∧
      (¬ Bank13B2.common V Q R x t ∨ screens V Q R p i D t) := by
  have n := h.earlyIn k (.inl m)
  exact from_sep ciScreenSet h.checkRow h.transitive n
    (in_push _ (in_push _ (in_push _ (in_push _ (in_push _
      (fun _ => d) (h.transitive _ h.length _ m))
        (h.transitive _ h.carrier _ p₀)) (h.transitive _ n _ x₀)) h.order) n)

end IU13B2.Dyadic.InternalTree.Loom
