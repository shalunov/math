import ShuttleSyntax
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

theorem inside_ordered (h : V.isTrans H) (r : Nat → V.obj) (i j k : Nat)
    (u : V.mem (r i) H) (v : V.mem (r j) H) (w : V.mem (r k) H) :
    Sat V H r (IU11121.Forcing.Syntax.ordered i j k) ↔ r k = V.ordered (r i) (r j) := by
  unfold IU11121.Forcing.Syntax.ordered
  rw [inside_ex]
  constructor
  · rintro ⟨a,a₀,b⟩
    obtain ⟨c,c₀,d⟩ := (inside_ex _ _ _ _).mp b
    rw [inside_both,inside_both,inside_pair h (push c (push a r)) (i+2) (i+2) 1 u u a₀,inside_pair h (push c (push a r)) (i+2) (j+2) 0 u v c₀,
      inside_pair h (push c (push a r)) 1 0 (k+2) a₀ c₀ w] at d
    change a = V.pair (r i) (r i) ∧ c = V.pair (r i) (r j) ∧ r k = V.pair a c at d
    exact d.2.2.trans (congrArg₂ V.pair d.1 d.2.1)
  intro t
  have z := t ▸ w
  have a₀ := h _ z _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have c₀ := h _ z _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  refine ⟨_,a₀,(inside_ex _ _ _ _).mpr ⟨_,c₀,?_⟩⟩
  rw [inside_both,inside_both,inside_pair h (push (V.pair (r i) (r j)) (push (V.singleton (r i)) r)) (i+2) (i+2) 1 u u a₀,inside_pair h (push (V.pair (r i) (r j)) (push (V.singleton (r i)) r)) (i+2) (j+2) 0 u v c₀,
    inside_pair h (push (V.pair (r i) (r j)) (push (V.singleton (r i)) r)) 1 0 (k+2) a₀ c₀ w]
  exact ⟨rfl,rfl,t⟩

theorem inside_entry (h : V.isTrans H) (r : Nat → V.obj) (k i j : Nat)
    (w : V.mem (r k) H) (u : V.mem (r i) H) (v : V.mem (r j) H) :
    Sat V H r (entry k i j) ↔ V.atPair (r k) (r i) (r j) := by
  unfold entry
  rw [inside_ex]
  constructor
  · rintro ⟨x,m,b⟩
    rw [inside_both,inside_ordered h (push x r) (i+1) (j+1) 0 u v m] at b
    change V.mem x (r k) ∧ x = V.ordered (r i) (r j) at b
    exact Eq.mp (congrArg (fun x => V.mem x (r k)) b.2) b.1
  intro b
  refine ⟨_,h _ w _ b,(inside_both _ _ _ _ _).mpr ⟨b,?_⟩⟩
  exact (inside_ordered h (push (V.ordered (r i) (r j)) r) (i+1) (j+1) 0 u v (h _ w _ b)).mpr rfl

end IU13B2.Dyadic.InternalTree.Loom
