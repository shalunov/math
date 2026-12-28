import ShuttleComparison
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

def ownChild : Formula := ex (both (entry 1 2 0) (entry 3 0 4))

theorem inside_child (h : V.isTrans H) (r : Nat → V.obj)
    (t : V.mem (r 0) H) (y : V.mem (r 1) H) (u : V.mem (r 2) H) (p : V.mem (r 3) H) :
    Sat V H r ownChild ↔ ∃ v, V.atPair (r 0) (r 1) v ∧ V.atPair (r 2) v (r 3) := by
  rw [ownChild,inside_ex]
  have eq (v) (m : V.mem v H) :=
    (inside_both V H (push v r) (entry 1 2 0) (entry 3 0 4)).trans
      (and_congr (inside_entry h (push v r) 1 2 0 t y m) (inside_entry h (push v r) 3 0 4 u m p))
  constructor
  · rintro ⟨v,m,k⟩
    exact ⟨_,(eq _ m).mp k⟩
  rintro ⟨v,w,k⟩
  have m := (Fragment.components h (h _ t _ w)).2
  exact ⟨v,m,(eq _ m).mpr ⟨w,k⟩⟩

theorem child_down (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownChild ∈ forms) (t : V.mem T A) (i : V.mem y A) (d : V.mem u A) (m : V.mem p A)
    (z : ∃ v, V.atPair T y v ∧ V.atPair u v p) :
    ∃ v, V.atPair (V.app f T) (V.app f y) v ∧ V.atPair (V.app f u) v (V.app f p) := by
  let r := push T (push y (push u (V.env p)))
  have b : ∀ n, V.mem (r n) A := by
    rintro (_|_|_|n)
    · exact t
    · exact i
    · exact d
    exact m
  have l (n) := (c.maps.1.2 _ (b n)).1
  have j (n) := c.hull.inside _ (b n)
  exact (inside_child c.transitive (fun n => V.app f (r n)) (l 0) (l 1) (l 2) (l 3)).mp
    ((c.elementary a r b).mpr ((inside_child h r (j 0) (j 1) (j 2) (j 3)).mpr z))

end IU13B2.Dyadic.InternalTree.Loom
