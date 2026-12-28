import RelayStockExist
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


theorem ciLowerPart (P i A : Nat) :
    codesIn (fun V _ r => Cut V (r P) (r i) (r A)) := by
  apply ciChange (ciAnd (ciSub A P) (ciBall P (ciIff (ciMem 0 (A+1)) (ciShortSupport 0 (i+1)))))
  intro V H _ r _
  constructor
  · rintro ⟨h,j⟩ x
    exact ⟨fun k => ⟨h _ k,(j x (h _ k)).mp k⟩,fun k => (j x k.1).mpr k.2⟩
  intro d
  exact ⟨fun x k => ((d x).mp k).1,fun x h => (d x).trans (and_iff_right h)⟩

theorem ciEdgesAt (L A R : Nat) :
    codesIn (fun V _ r => edgeCut V (r L) (r A) (r R)) := by
  apply ciChange (ciAnd (ciSub R L) (ciBall L (ciIff (ciMem 0 (R+1))
    (ciBex (A+1) (ciBex (A+2) (ciOrdered 2 1 0))))))
  intro V H _ r _
  constructor
  · rintro ⟨h,j⟩ x
    constructor
    · intro k
      obtain ⟨p,a,q,b,z⟩ := (j _ (h _ k)).mp k
      exact ⟨h _ k,p,q,a,b,z⟩
    rintro ⟨k,p,q,a,b,z⟩
    exact (j _ k).mpr ⟨p,a,q,b,z⟩
  intro d
  refine ⟨fun x k => ((d x).mp k).1,fun x h => (d x).trans ((and_iff_right h).trans ?_)⟩
  exact ⟨fun ⟨p,q,a,b,z⟩ => ⟨p,a,q,b,z⟩,fun ⟨p,a,q,b,z⟩ => ⟨p,q,a,b,z⟩⟩

def onDeck (V : ZFCModel.{0}) (J B R i j A C L H : V.obj) :=
  V.mem i J ∧ j = V.succ i ∧ Cut V B i A ∧ Cut V B j C ∧ edgeCut V R A L ∧ housing V i C H

theorem ciOnDeck : codesIn (fun V _ r =>
    onDeck V (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8)) :=
  ciAnd (ciMem 3 0) (ciAnd (ciSucc 3 4) (ciAnd (ciLowerPart 1 3 5)
    (ciAnd (ciLowerPart 1 4 6) (ciAnd (ciEdgesAt 2 5 7) (ciHousing 3 6 8)))))

end IU13B2.Dyadic.InternalTree.Loom
