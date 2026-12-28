import ShuttleApps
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

def ownLive : Formula := ex (ex (both (.mem 1 2) (both (entry 3 0 1) (entry 4 0 5))))

theorem inside_live (h : V.isTrans H) (r : Nat → V.obj)
    (s : V.mem (r 0) H) (t : V.mem (r 1) H) (w : V.mem (r 2) H) (u : V.mem (r 3) H) :
    Sat V H r ownLive ↔ ∃ y, Read.Live V (r 0) (r 1) y ∧ V.atPair (r 2) y (r 3) := by
  have eq (p y) (m : V.mem p H) (n : V.mem y H) :
      Sat V H (push y (push p r)) (both (.mem 1 2) (both (entry 3 0 1) (entry 4 0 5))) ↔
        V.mem p (r 0) ∧ V.atPair (r 1) y p ∧ V.atPair (r 2) y (r 3) := by
    rw [inside_both,inside_both,inside_entry h _ 3 0 1 t n m,inside_entry h _ 4 0 5 w n u]
    rfl
  rw [ownLive,inside_ex]
  constructor
  · rintro ⟨p,m,d⟩
    rw [inside_ex] at d
    obtain ⟨y,n,k⟩ := d
    obtain ⟨v,l,a⟩ := (eq p y m n).mp k
    exact ⟨y,⟨p,v,l⟩,a⟩
  rintro ⟨y,⟨p,v,l⟩,a⟩
  have m := h _ s _ v
  have n := (Fragment.components h (h _ t _ l)).1
  exact ⟨p,m,(inside_ex _ _ _ _).mpr ⟨y,n,(eq p y m n).mpr ⟨v,l,a⟩⟩⟩

theorem live_down (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownLive ∈ forms) (s : V.mem F A) (t : V.mem x A) (w : V.mem g A) (u : V.mem z A)
    (v : ∃ y, Read.Live V F x y ∧ V.atPair g y z) :
    ∃ y, Read.Live V (V.app f F) (V.app f x) y ∧ V.atPair (V.app f g) y (V.app f z) := by
  let r := push F (push x (push g (V.env z)))
  have b : ∀ n, V.mem (r n) A := by
    rintro (_|_|_|n)
    · exact s
    · exact t
    · exact w
    exact u
  have l (n) := (c.maps.1.2 _ (b n)).1
  have j (n) := c.hull.inside _ (b n)
  exact (inside_live c.transitive (fun n => V.app f (r n)) (l 0) (l 1) (l 2) (l 3)).mp
    ((c.elementary a r b).mpr ((inside_live h r (j 0) (j 1) (j 2) (j 3)).mpr v))

end IU13B2.Dyadic.InternalTree.Loom
