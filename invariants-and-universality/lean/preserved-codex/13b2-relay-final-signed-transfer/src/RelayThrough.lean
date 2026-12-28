import RelaySlotTransfer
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

def throughAt (s : Cross.Stage V P L T D₀ Q₀ R₀ b) (A U f Q R p : V.obj)
    (I G : Set V.obj) :=
  ∃ K, ∃ h : Generic (internalOrder (cut_order s.it.orderOn s.right)) K,
    segment V K Q₀ = segment V G Q₀ ∧
    ∃ J, followsAt V A U f Q R L p I J ∧
      ∃ Z, Visible (checkInclusion (Cross.graph (cut_order s.it.orderOn s.right)) h)
        Z (ownFilter V A f J)

theorem through_joint [Countable V.obj]
    (s : Cross.Stage V P L T D₀ Q₀ R₀ b) (g : Generic (internalOrder s.it.orderOn) G)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock (s.world g)) {t z B : (s.world g).obj}
    (l : liftsAt V A U f Q R L a p I (checkInclusion s.site (s.before g)) B W t z) :
    throughAt s A U f Q R p I G := by
  have : Countable (s.world g).obj := extension_countable s.site (s.before g)
  obtain ⟨F,h,y⟩ := generate (tripleOrder W) l.1
  obtain ⟨_,_,_,d,_⟩ := m.evaluated g W
  have k := along_generic d h
  let M := Cross.graph (cut_order s.it.orderOn s.right)
  obtain ⟨j,e,_,v⟩ := along_visible d h (show
    Visible (checkInclusion M k) (filterObj M k) (alongClosure s g F) from filter_mem M k)
  obtain ⟨u,b⟩ := l.2 F h y
  exact ⟨_,k,along_segment d h,_,u,b _ j _ e _ v⟩

end IU13B2.Dyadic.InternalTree.Loom
