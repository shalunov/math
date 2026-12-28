import ShuttleMaster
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def candidateOrders (V : ZFCModel.{0}) (P L T D₀ A U f : V.obj) :=
  let J := V.app f V.omegaTwo
  let R := V.app f P
  let B := V.app f L
  V.mem J V.omegaOne ∧ V.mem V.empty J ∧ Count V J ∧ Count V R ∧
  V.isTrans U ∧ V.mem R U ∧ V.mem B U ∧ OrderOn V R B ∧
  (∀ p, V.mem p R → graphCS V p ∧ early V p J ∧
    ∀ a y, V.atPair p a y → allows V (V.app f T) p a y) ∧
  (∀ p q, V.mem p R → V.mem q R → (V.atPair B p q ↔ below V (V.app f D₀) p q)) ∧
  (∀ a Q, V.mem a A → V.mem Q A → Cut V P a Q → Cut V R (V.app f a) (V.app f Q)) ∧
  (∀ p a q, V.mem p A → V.mem a A → Bank13B2.Prefix V p a q →
    Bank13B2.Prefix V (V.app f p) (V.app f a) (V.app f q)) ∧
  (∀ D, V.mem D A → (DenseOn V R B (V.app f D) ↔ DenseOn V P L D)) ∧
  ∀ G, LocalFilter V R B U (ownFilter V A f G) ↔ LocalFilter V P L A (Reading.Trace V A G)

theorem compare_orders (c : Collapse V H A U f forms) (it : Iteration V P L T D₀)
    (h : V.isTrans H) (b : ClosedPrefixes V A) (v : ownDense ∈ forms)
    (w : V.mem V.omegaTwo A) (i : V.mem P A) (n : V.mem T A) (m : V.mem D₀ A)
    (l : V.mem L A) : candidateOrders V P L T D₀ A U f := by
  obtain ⟨j,x,y⟩ := own_height c w
  exact ⟨j,x,y,own_small c i,c.transitive,(c.maps.1.2 _ i).1,(c.maps.1.2 _ l).1,
    own_order c i l it.orderOn,fun _ r => own_valid c it w i n b r,
    fun _ _ u v => own_below c it b m l i u v,fun _ _ a q k => own_cut c it i q a k,
    fun _ _ _ p a t => own_prefix c p a (b _ _ _ p a t) t,
    fun _ d => dense_compare c h v i l d,fun _ => own_local c h v i l⟩

end IU13B2.Dyadic.InternalTree.Loom
