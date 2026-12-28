import RelayLensSource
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


theorem ciAllValid (o z y : Nat) :
    codesIn (fun V H r => validAll V H (r o) (r z) (r y)) :=
  ciAll (ciImp (ciRealPart (o+1) 0) (ciValidHere (o+1) (z+1) 0 (y+1)))

theorem ciCoupledHere (o z y t : Nat) :
    codesIn (fun V H r => compatibleHere V H (r o) (r z) (r y) (r t)) :=
  ciSome (ciAnd (ciRealPart (o+1) 0) (ciSome (ciAnd (ciValidHere (o+2) (z+2) 1 0)
    (ciAnd (ciCoupling (o+2) 1 0 (y+2)) (ciCoupling (o+2) 1 0 (t+2))))))

theorem ciMeetHere (o z D : Nat) :
    codesIn (fun V H r => denseHere V H (r o) (r z) (r D)) :=
  ciAll (ciImp (ciRealPart (o+1) 0) (ciAnd
    (ciBall (D+1) (ciValidHere (o+2) (z+2) 1 0))
    (ciAll (ciImp (ciValidHere (o+2) (z+2) 1 0)
      (ciBex (D+2) (ciCoupling (o+3) 2 0 1))))))

theorem ciCoverHere (o z D : Nat) :
    codesIn (fun V H r => coverHere V H (r o) (r z) (r D)) :=
  ciAll (ciImp (ciRealPart (o+1) 0) (ciAll (ciImp (ciValidHere (o+2) (z+2) 1 0)
    (ciMem 0 (D+2)))))

theorem ciDrawnOn (H i C D N : Nat) :
    codesIn (fun V _ r => drawnSheet V (r H) (r i) (r C) (r D) (r N)) :=
  ciBall H (ciBall (H+1) (ciIff (ciEntry (N+2) 1 0)
    (ciBex (H+2) (ciLocated (i+3) (C+3) (D+3) 0 2 1))))

end IU13B2.Dyadic.InternalTree.Loom
