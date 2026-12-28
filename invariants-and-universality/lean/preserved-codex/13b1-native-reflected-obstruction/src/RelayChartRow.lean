import RelaySceneMatrix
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

theorem chart_row (d₁ : Grid V π) (u : V.mem i V.omega) :
    ∃ f, BorelMap V f ∧ ∀ t, V.mem t (C V) →
      ∀ n, V.mem n (V.app f t) ↔ Bit V π t i n := by
  obtain ⟨_,r⟩ := V.relate (C V) (C V) (push π (V.env i))
    (fun s => ∀ n, V.mem n (s 1) ↔ Bit V (s 2) (s 0) (s 3) n)
    (by unfold Bit Address; int16410)
  change V.Rel (C V) (C V) _ (fun t x => ∀ n, V.mem n x ↔ Bit V π t i n) at r
  have total (t : V.obj) (_ : V.mem t (C V)) :
      ∃ x, V.mem x (C V) ∧ ∀ n, V.mem n x ↔ Bit V π t i n := by
    obtain ⟨x,h⟩ := V.cut V.omega (push π (push t (V.env i)))
      (fun s => Bit V (s 1) (s 2) (s 3) (s 0)) (by unfold Bit Address; int16410)
    refine ⟨x,(V.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1),?_⟩
    intro n
    refine (h n).trans ⟨And.right,fun m => ⟨?_,m⟩⟩
    obtain ⟨_,_,b⟩ := m
    exact (address_fields d₁ b).2.1
  obtain ⟨f,e,h⟩ := select r total
  refine ⟨f,borel_map ⟨e,?_⟩,h⟩
  intro n m
  obtain ⟨k,_,a⟩ := d₁.total u m
  apply (bit_event V k).agree
  intro t b
  rw [h _ b]
  exact ⟨fun l => ⟨k,l,a⟩,fun ⟨_,l,w⟩ => (map_at d₁.choose_spec.2.1 (address_iff.mp a)).symm.trans
    (map_at d₁.choose_spec.2.1 (address_iff.mp w)) ▸ l⟩

end IU13B2.Dyadic.InternalTree.Loom
