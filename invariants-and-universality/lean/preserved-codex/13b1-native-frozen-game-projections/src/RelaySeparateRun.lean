import RelaySeparateMove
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

def linkedStep (V : ZFCModel.{0}) (π f g n p q p' q' : V.obj) :=
  tighten V π f n p p' ∧ tighten V π g n q q'

theorem dLinked (V : ZFCModel.{0}) (o π S f g x y : Nat) :
    V.D (fun s => linked V (s o) (s π) (s S) (s f) (s g) (s x) (s y)) := by
  unfold linked pointed endlessAt tangled Bit Address
  int16410

theorem dTwinLinked (V : ZFCModel.{0}) (π f g n x y : Nat) :
    V.D (fun s => twinStep V (linkedStep V (s π) (s f) (s g)) (s n) (s x) (s y)) := by
  unfold twinStep linkedStep tighten Bit Address
  int16410

theorem linked.run (h : linked V V.omega π S f g p q) (s : SigmaC V S)
    (a : V.Product V.omega (V.power (C V)) A) (m : V.mem p A) (l : V.mem q A) :
    ∃ b c, V.Map b V.omega A ∧ V.Map c V.omega A ∧ ∀ n, V.mem n V.omega →
      linked V V.omega π S f g (V.app b n) (V.app c n) ∧
        tighten V π f n (V.app b n) (V.app b (V.succ n)) ∧
        tighten V π g n (V.app c n) (V.app c (V.succ n)) := by
  obtain ⟨Y,y⟩ := V.cartesian A A
  obtain ⟨X,x⟩ := V.cut Y (push V.omega (push π (push S (push f (V.env g)))))
    (fun s => ∃ p q, s 0 = V.ordered p q ∧ linked V (s 1) (s 2) (s 3) (s 4) (s 5) p q)
    (by repeat first | apply dLinked | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.some)
  change ∀ z, V.mem z X ↔ V.mem z Y ∧ ∃ p q, z = V.ordered p q ∧ linked V V.omega π S f g p q at x
  have eq (p q) : V.mem (V.ordered p q) X ↔ V.mem p A ∧ V.mem q A ∧ linked V V.omega π S f g p q := by
    rw [x,show V.mem (V.ordered p q) Y ↔ _ from product_entry y p q]
    constructor
    · rintro ⟨⟨j,k⟩,_,_,u,w⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
      exact ⟨j,k,w⟩
    exact fun ⟨j,k,r⟩ => ⟨⟨j,k⟩,_,_,rfl,r⟩
  obtain ⟨T,t⟩ := V.cartesian V.omega X
  obtain ⟨_,z⟩ := V.relate T T (push π (push f (V.env g)))
    (fun s => indexedStep V (twinStep V (linkedStep V (s 2) (s 3) (s 4))) (s 0) (s 1))
    (by
      unfold indexedStep
      repeat first | apply dTwinLinked | apply ZFCModel.D.some | apply ZFCModel.D.orderedEq |
        apply ZFCModel.D.succEq | apply ZFCModel.D.both)
  change V.Rel T T _ (indexedStep V (twinStep V (linkedStep V π f g))) at z
  obtain ⟨b,c,b₀,c₀,_,_,w⟩ := pairedWalk y (fun _ w => ((x _).mp w).1) t z (by
    intro n p q _ u
    obtain ⟨m,l,h⟩ := (eq _ _).mp u
    obtain ⟨_,_,i,j,k,d⟩ := h.more s a m l n
    exact ⟨_,_,(eq _ _).mpr ⟨i,j,k⟩,d⟩) ((eq p q).mpr ⟨m,l,h⟩)
  exact ⟨b,c,b₀,c₀,fun n i => ⟨((eq _ _).mp (w _ i).1).2.2,(w _ i).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
