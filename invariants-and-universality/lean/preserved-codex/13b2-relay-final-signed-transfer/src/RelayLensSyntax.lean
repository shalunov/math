import RelayLensRelations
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


theorem ciReadPoints (o z i A C R Z k F H B g : Nat) :
    codesIn (fun V W r => readPoints V W (r o) (r z) (r i) (r A) (r C) (r R)
      (r Z) (r k) (r F) (r H) (r B) (r g)) :=
  ciBall C (ciBall (H+1) (ciBall (B+2) (ciImp (ciEntry (g+3) 1 0)
    (ciImp (ciStrand (i+3) (C+3) (F+3) 2 1)
      (ciAnd (ciAllValid (o+3) (z+3) 0)
        (ciAnd (ciBall (o+3) (ciIff (ciStemMark (k+4) 1 0)
          (ciLit (A+4) (C+4) (R+4) (Z+4) (i+4) 0 3 (F+4))))
        (ciBall (C+3) (ciBall (H+4) (ciBall (B+5)
          (ciImp (ciEntry (g+6) 1 0) (ciImp (ciStrand (i+6) (C+6) (F+6) 2 1)
          (ciImp (ciCoupledHere (o+6) (z+6) 3 0)
            (ciCommonBelow (C+6) (R+6) 5 2)))))))))))))

theorem ciReadSheets (o z i C R H B g : Nat) :
    codesIn (fun V W r => readSheets V W (r o) (r z) (r i) (r C) (r R) (r H) (r B) (r g)) :=
  ciAnd (ciBall H (ciImp (ciDenseIn (C+1) (R+1) 0) (ciBex (H+1)
    (ciAnd (ciDrawnOn (H+2) (i+2) (C+2) 1 0)
      (ciBex (B+2) (ciAnd (ciEntry (g+3) 1 0) (ciMeetHere (o+3) (z+3) 0)))))))
    (ciBex H (ciAnd (ciDrawnOn (H+1) (i+1) (C+1) (C+1) 0)
      (ciBex (B+1) (ciAnd (ciEntry (g+2) 1 0) (ciCoverHere (o+2) (z+2) 0)))))

theorem ciReadBench (o z i A C R Z k F H : Nat) :
    codesIn (fun V W r => readBench V W (r o) (r z) (r i) (r A) (r C) (r R)
      (r Z) (r k) (r F) (r H)) :=
  ciSome (ciSome (ciAnd (ciReadRule (H+2) (F+2) 1 0)
    (ciAnd (ciReadPoints (o+2) (z+2) (i+2) (A+2) (C+2) (R+2) (Z+2) (k+2) (F+2) (H+2) 1 0)
      (ciReadSheets (o+2) (z+2) (i+2) (C+2) (R+2) (H+2) 1 0))))

end IU13B2.Dyadic.InternalTree.Loom
