import RelayPressPairs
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

open IU13B1.Reflection

def signedAmong (V : ZFCModel.{0}) (A : V.obj) (l : List Formula)
    (π z a b x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧ among V A l π z x y β)

theorem signedAmong.exact (e : Inclusion V E) (d : Grid V π)
    (l : List Formula) (z a b x y : V.obj) (β : Prop) :
    signedAmong E (e.j (C V)) l (e.j π) (e.j z) (e.j a) (e.j b) (e.j x) (e.j y) β ↔
      possibleDiagram V l π z a b x y β := by
  unfold signedAmong possibleDiagram
  rw [oldPairReal e d,oldPairReal e d,among_exact,among_full]

theorem signedAmong.mono (q : V.sub A B) (t : signedAmong V A l π z a b x y β) :
    signedAmong V B l π z a b x y β := by
  rcases t with v|⟨w,r,D,P,L,F,c,H,i,s,u,v,j,k,h⟩
  · exact .inl v
  exact .inr ⟨w,_,_,_,_,_,_,_,_,_,q _ u,q _ v,q _ j,q _ k,h⟩

theorem signedAmong.full :
    signedAmong V (C V) l π z a b x y β ↔ possibleDiagram V l π z a b x y β := by
  unfold signedAmong possibleDiagram
  rw [among_full]

theorem signedAmong.up (e : Inclusion V E) (d : Grid V π)
    (p : possibleDiagram V l π z a b x y β) :
    possibleDiagram E l (e.j π) (e.j z) (e.j a) (e.j b) (e.j x) (e.j y) β := by
  apply signedAmong.full.mp
  have t := (signedAmong.exact e d _ _ _ _ _ _ _).mpr p
  apply t.mono
  intro x j
  obtain ⟨_,m,rfl⟩ := (e.members _ _).mp j
  exact old_real e m

end IU13B2.Dyadic.InternalTree.Loom
