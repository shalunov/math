import RelayPatternTransfer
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

variable {r t : GraphReader V}

theorem sameMachine.values (a : sameMachine V J r t) (p : V.mem i V.omega)
    (q : V.mem j V.omega) (s : V.sub F V.omega) :
    Values V V.omega t.labels i j F b ↔ Values V V.omega r.labels i j F b := by
  refine and_congr Iff.rfl (forall_congr' fun n => imp_congr_right fun m => iff_congr Iff.rfl ?_)
  exact exists_congr fun u => and_congr_right fun l => a.labels _ _ _ _ p q m (s _ l)

theorem sameMachine.computes (a : sameMachine V J r t) (m : V.mem i V.omega) (s : V.sub F V.omega) :
    Computes V V.omega V.empty V.one t.grid t.nodes t.wires t.labels x F i ↔
    Computes V V.omega V.empty V.one r.grid r.nodes r.wires r.labels x F i := by
  rw [a.grid]
  refine and_congr (a.nodes _ m) (forall_congr' fun j => imp_congr_right fun l => ?_)
  apply imp_congr (a.wires _ _ m l)
  exact exists_congr fun _ => exists_congr fun _ => and_congr (a.values m l s) Iff.rfl

theorem sameMachine.computed (a : sameMachine V J r t) :
    Computed V V.omega V.empty V.one t.grid t.nodes t.wires t.labels t.order x V.omega F ↔
    Computed V V.omega V.empty V.one r.grid r.nodes r.wires r.labels r.order x V.omega F := by
  have d (L) : Downward V V.omega L V.omega := ⟨fun _ m => m,fun _ _ _ j _ => j⟩
  refine and_congr_right fun s => and_congr (iff_of_true (d _) (d _)) ?_
  exact forall_congr' fun _ => imp_congr_right fun m => iff_congr Iff.rfl (a.computes m s)

theorem sameMachine.board (a : sameMachine V J r t) :
    readerBoard V V.omega V.empty V.one C₀ t x b v w ↔
    readerBoard V V.omega V.empty V.one C₀ r x b v w := by
  unfold readerBoard
  rw [a.computed,a.grid,a.start,a.index,a.dense,a.reply,a.domain,a.edges,a.bits,a.zero]

end IU13B2.Dyadic.InternalTree.Loom
