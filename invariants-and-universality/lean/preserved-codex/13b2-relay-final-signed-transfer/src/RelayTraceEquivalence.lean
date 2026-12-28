import RelayTraceCones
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

theorem round_code [Countable V.obj] (r : RoundTrip M M' f g i j)
    (n : tableCode V M.carrier M'.carrier M'.edges f i T)
    (s : tableCode V M'.carrier M.carrier M.edges g j N) :
    coneTransfer V M.carrier M.edges M'.carrier M'.edges T N := by
  have step {I} (b : Generic O' I) : Generic O (projectedHit V T I) ∧
      projectedHit V N (projectedHit V T I) = I := by
    obtain ⟨y,u⟩ := r b
    rw [n.hit b,s.hit y]
    exact ⟨y,u⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z _
    apply coherence_complete M'
    intro I b _ p m q k
    have t := to_meets M (step b).1
    obtain ⟨w,l,a,d⟩ := t.directed _ _ m k
    exact ⟨_,t.inside _ l,a,d⟩
  · intro B z d _
    apply carrier_test_complete M'
    intro I b _
    obtain ⟨p,k,u⟩ := (to_meets M (step b).1).meets _ d
    exact ⟨p,u,k⟩
  · intro p q z B l t u
    apply carrier_test_complete M'
    intro I b h
    exact ⟨q,(step b).1.weaker _ ⟨z,h,l⟩ _ ((M.edge _ _).mp t),(u q).mpr rfl⟩
  intro z B _ l
  apply carrier_test_complete M'
  intro I b h
  have hz : z ∈ projectedHit V N (projectedHit V T I) := by rw [(step b).2]; exact h
  obtain ⟨p,k,u⟩ := hz
  exact ⟨p,k,(l p).mpr ⟨(M.valid _).mpr ((step b).1.valid _ k),u⟩⟩

theorem round_from_code (n : tableCode V M.carrier M'.carrier M'.edges f i T)
    (s : tableCode V M'.carrier M.carrier M.edges g j N)
    (u : coneTransfer V M.carrier M.edges M'.carrier M'.edges T N)
    (v : coneTransfer V M'.carrier M'.edges M.carrier M.edges N T) :
    RoundTrip M M' f g i j := by
  intro I b
  obtain ⟨y,l⟩ := u.generic M M' n b
  rw [n.hit b] at y l
  have a := (v.generic M' M s y).1
  exact ⟨y,(s.hit y).symm.trans (generic_eq M' b a l).symm⟩

theorem two_ways_code [Countable V.obj] (M : Presentation O) (M' : Presentation O') :
    TwoWays M M' f g i j ↔ pairRoute V M.carrier M.edges M'.carrier M'.edges f g i j := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨T,t⟩ := table_exists V M.carrier M'.carrier M'.edges f i
    obtain ⟨N,n⟩ := table_exists V M'.carrier M.carrier M.edges g j
    exact ⟨T,N,t,n,round_code a t n,round_code b n t⟩
  rintro ⟨T,N,t,n,a,b⟩
  exact ⟨round_from_code t n a b,round_from_code n t b a⟩

end IU13B2.Dyadic.InternalTree.Loom
