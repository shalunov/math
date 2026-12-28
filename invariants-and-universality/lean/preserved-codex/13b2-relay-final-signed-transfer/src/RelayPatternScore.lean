import RelayPatternLook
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

structure Plate (V : ZFCModel.{0}) where
  r : V.obj
  D : V.obj
  p : V.obj
  l : V.obj
  s : Fin 24 → V.obj

def agreesOn (V : ZFCModel.{0}) (l : List Formula) (W U P L Q R : V.obj)
    (s t : Nat → V.obj) :=
  ∀ u : Fin 5 → V.obj, (∀ i, V.mem (u i) W) → ∀ θ ∈ l,
    Sat V U (entryLine u Q R t) θ ↔ θ.holds V.mem (entryLine u P L s)

theorem InnerHull.resolves (h : InnerHull V forms X A U f)
    (p : V.mem P A) (q : V.mem L A) (s : ∀ i, V.mem (r₀ i) A)
    (t : V.isTrans S) (a : V.sub S A) (m : ∀ θ ∈ l, θ ∈ forms) :
    agreesOn V l S U P L (V.app f P) (V.app f L) r₀ (V.app f ∘ r₀) := by
  intro u b θ i
  have eq : V.app f ∘ u = u :=
    funext fun j => Collapse.identity_below h.c t a (a _ (b j)) (t _ (b j))
  have d := h.sat (m _ i) (entryLine.valid (J := fun x => V.mem x A)
    (fun j => a _ (b j)) p q s)
  change Sat V U (V.app f ∘ entryLine u P L r₀) θ ↔ _ at d
  rw [entryLine.map,eq] at d
  exact d

theorem InnerHull.covers (h : InnerHull V forms X A U f) (t : V.isTrans S) (a : V.sub S A) :
    V.sub S U := by
  intro x k
  have b := (h.c.maps.1.2 _ (a _ k)).1
  rwa [Collapse.identity_below h.c t a (a _ k) (t _ k)] at b

end IU13B2.Dyadic.InternalTree.Loom
