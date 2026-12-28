import RelayLevelOrder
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

variable {O₁ O₂ : IU11121.Forcing.Order V.toSets}
variable {N₁ : Presentation O₁} {N₂ : Presentation O₂}
variable {B' F' : E.obj}

structure Exchange (M : Presentation O) (M' : Presentation O') (T D S K f g i j : V.obj) : Prop where
  left : MovingSide M T D f i
  right : MovingSide M' S K g j
  trans : ∀ x z, V.atPair f x z ↔ V.atPair g z x
  one : ∀ x z y, V.atPair f x z → V.atPair f y z → x = y
  part : ∀ x z, V.mem x i → V.atPair f x z → V.mem z j
  previous : ∀ x z, V.mem x i → V.atPair f x z →
    ∃ O₁ O₂ : IU11121.Forcing.Order V.toSets, ∃ N₁ : Presentation O₁, ∃ N₂ : Presentation O₂,
      Together M M' N₁ N₂ T D S K f g x z

theorem Exchange.weaker (h : Exchange M M' T D S K f g i j)
    (b : Generic O' I) (p) (m : p ∈ recoverAt M M' f i b) :
    O.valid p ∧ ∀ q, Refines O p q → q ∈ recoverAt M M' f i b := by
  obtain ⟨F,y⟩ := traced_exists M M' b h.left.ord h.left.earlyOn f
  refine ⟨(M.valid p).mp (y.inside m),?_⟩
  intro q l
  refine y.weaker (h.right.sound b) h.left.edge ?_ m ((M.valid _).mpr l.2.1) ((M.edge _ _).mpr l)
  intro x z t k
  obtain ⟨_,_,_,_,u⟩ := h.previous _ _ t k
  exact u.coupled h.left.ord t b

theorem Together.loop (h : Together M M' N₁ N₂ T D S K f g x z)
    (o : V.Ordinal i) (d : V.mem x i) (v : V.Ordinal j) (r : V.mem z j)
    (b : Generic O' I) (w : Generic O (recoverAt M M' f i b)) :
    segment V (recoverAt M' M g j w) N₂.carrier = segment V I N₂.carrier := by
  rw [h.swap.slice v r w]
  obtain ⟨_,l,_,_⟩ := RoundTrip.roles (M := N₁) (M' := N₂) (f := f) (g := g) (i := x) (j := z)
    h.same.1 (h.toSide.part b) (h.slice o d b)
  exact l.symm

def twinPair (M : Presentation O) (M' : Presentation O') (f g i j p q : V.obj) :=
  (∀ {I}, ∀ b : Generic O' I, ∀ F, Traced (checkInclusion M' b) M.carrier f i (filterObj M' b)
      F (recoverAt M M' f i b) →
    copiesAt (checkInclusion M' b) M.carrier f p q F (filterObj M' b) (recoverAt M M' f i b)) ∧
  ∀ {G}, ∀ t : Generic O G, ∀ B, Traced (checkInclusion M t) M'.carrier g j (filterObj M t)
      B (recoverAt M' M g j t) →
    copiesAt (checkInclusion M t) M.carrier f p q (filterObj M t) B G

end IU13B2.Dyadic.InternalTree.Loom
