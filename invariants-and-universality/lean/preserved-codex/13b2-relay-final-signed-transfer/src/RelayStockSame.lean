import RelayStockMount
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


theorem evaluated_across (M N : Presentation O) (g : Generic O G)
    (φ : Formula) (s : Nat → V.obj) (z : finiteSlots s) :
    evaluated M g φ s ↔ evaluated N g φ s := by
  obtain ⟨f,k,_⟩ := finiteSlots.names M z
  obtain ⟨u,b⟩ := generic_label V M.carrier
  obtain ⟨a,y⟩ := labels_total V M.carrier V.omega
  have eq := V.laws.ext M.carrier N.carrier fun x => (M.valid x).trans (N.valid x).symm
  rw [evaluated_iff M g φ k b y]
  unfold allChecked at k
  rw [eq] at k b y
  rw [evaluated_iff N g φ k b y]
  refine exists_congr fun x => and_congr_right fun m => ?_
  exact (IU11121.Extension.interpret_iff M _ _ (g.valid _ m)).trans
    (IU11121.Extension.interpret_iff N _ _ (g.valid _ m)).symm

end IU13B2.Dyadic.InternalTree.Loom
