import RelayHeightPairs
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

def heightStep (V : ZFCModel.{0}) (o π L K n i A j B : V.obj) :=
  V.sub B A ∧ (∀ x, V.mem x B → Bit V π x i j) ∧
    ((∀ x, V.mem x B → V.mem n x) ∨ (∀ x, V.mem x B → ¬V.mem n x)) ∧ decidedAt V o L K n B

theorem highAt.move (h : highAt V V.omega V.omegaOne π A i)
    (c : Circuit V V.omega L R f) (s : V.sub A (C V)) (m : V.mem n V.omega) (K : V.obj) :
    ∃ j B, V.mem j V.omega ∧ highAt V V.omega V.omegaOne π B j ∧
      heightStep V V.omega π L K n i A j B := by
  obtain ⟨j,U,a,b,p,k⟩ := h.next
  obtain ⟨Y,d⟩ := V.cut U (V.env n) (fun t => V.mem (t 1) (t 0)) (by int16410)
  obtain ⟨X,w,l,e⟩ := k.decide Y
  obtain ⟨B,u,z,r⟩ := e.decide_lit c (fun _ t => s _ (b _ (w _ t))) m K
  refine ⟨_,_,a,r,fun _ t => b _ (w _ (u _ t)),fun _ t => p _ (w _ (u _ t)),?_,z⟩
  exact l.imp (fun v _ t => ((d _).mp (v _ (u _ t))).2)
    (fun v _ t q => v _ (u _ t) ((d _).mpr ⟨w _ (u _ t),q⟩))

theorem dTwinHeight (V : ZFCModel.{0}) (o π L K n x y : Nat) :
    V.D (fun s => twinStep V (heightStep V (s o) (s π) (s L) (s K)) (s n) (s x) (s y)) := by
  unfold twinStep heightStep decidedAt Lit Settled Downward Dark Bit Address
  int16410

theorem highAt.chain (h : highAt V V.omega V.omegaOne π A i)
    (c : Circuit V V.omega L R f) (s : V.sub A (C V)) (m : V.mem i V.omega) (K : V.obj) :
    ∃ b g, V.Map b V.omega V.omega ∧ V.Map g V.omega (V.power A) ∧ V.app b V.empty = i ∧
      V.app g V.empty = A ∧ ∀ n, V.mem n V.omega →
        highAt V V.omega V.omegaOne π (V.app g n) (V.app b n) ∧
        heightStep V V.omega π L K n (V.app b n) (V.app g n) (V.app b (V.succ n)) (V.app g (V.succ n)) := by
  obtain ⟨Y,y⟩ := V.cartesian V.omega (V.power A)
  obtain ⟨X,x⟩ := V.cut Y (push V.omega (push V.omegaOne (V.env π)))
    (fun s => ∃ i a, s 0 = V.ordered i a ∧ highAt V (s 1) (s 2) (s 3) a i)
    (by unfold highAt reachesHeight Bit Address; int16410)
  change ∀ z, V.mem z X ↔ V.mem z Y ∧ ∃ i a, z = V.ordered i a ∧ highAt V V.omega V.omegaOne π a i at x
  have eq (i a) : V.mem (V.ordered i a) X ↔ V.mem i V.omega ∧ V.sub a A ∧
      highAt V V.omega V.omegaOne π a i := by
    rw [x,show V.mem (V.ordered i a) Y ↔ _ from product_entry y i a,V.laws.power_spec]
    constructor
    · rintro ⟨⟨p,q⟩,_,_,u,w⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
      exact ⟨p,q,w⟩
    exact fun ⟨p,q,r⟩ => ⟨⟨p,q⟩,_,_,rfl,r⟩
  obtain ⟨T,t⟩ := V.cartesian V.omega X
  obtain ⟨_,z⟩ := V.relate T T (push V.omega (push π (push L (V.env K))))
    (fun s => indexedStep V (twinStep V (heightStep V (s 2) (s 3) (s 4) (s 5))) (s 0) (s 1))
    (by
      unfold indexedStep
      repeat first | apply dTwinHeight | apply ZFCModel.D.some | apply ZFCModel.D.orderedEq |
        apply ZFCModel.D.succEq | apply ZFCModel.D.both)
  change V.Rel T T _ (indexedStep V (twinStep V (heightStep V V.omega π L K))) at z
  obtain ⟨b,g,p,q,u,v,l⟩ := pairedWalk y (fun _ w => ((x _).mp w).1) t z (by
    intro n j a r w
    obtain ⟨_,e,d⟩ := (eq _ _).mp w
    obtain ⟨k,B,k₀,b₀,b₁⟩ := d.move c (fun _ j => s _ (e _ j)) r K
    exact ⟨_,_,(eq _ _).mpr ⟨k₀,fun _ j => e _ (b₁.1 _ j),b₀⟩,b₁⟩)
    ((eq i A).mpr ⟨m,refl _,h⟩)
  exact ⟨b,g,p,q,u,v,fun n r => ⟨((eq _ _).mp (l _ r).1).2.2,(l _ r).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
