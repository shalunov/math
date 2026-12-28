import RelayOldPermit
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

theorem old_parts [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (h : finalOrLess V i) (c : Cut V P i R) (d : Cut V P a Q)
    (l : V.mem a V.omegaTwo) (r : V.sub a i)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn d)))
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I)
    {X Y : (extension N b).obj} (w : Residual V R a I (checkInclusion N b) X)
    (u : Cut V P x U) (k : V.mem x i) (y : V.sub a x)
    (m : Residual V U a I (checkInclusion N b) Y)
    {Z : Set (extension N b).obj} (t : Generic (internalOrder (w.orderOn (cut_order sys.iter.orderOn c))) Z) :
    Generic (internalOrder (m.orderOn (cut_order sys.iter.orderOn u))) (segment (extension N b) Z Y) ∧
      keepsSlots (extension N b) Z Y ((checkInclusion N b).j x) := by
  obtain ⟨G,g,j,rfl⟩ := old_get sys h c d l r b w t
  obtain ⟨g',s'⟩ := level_part sys.iter h c u k g
  have p : segment V (segment V G U) Q = I :=
    (segment_under (cut_under c u (h.ord.1 _ k)) (cut_under c d r) y G).trans j
  have z := old_segment m (R := R) (G := G) (fun q n => (w.old q).mp (t.valid _ ⟨q,n,rfl⟩))
  refine ⟨?_,old_keeps z s'⟩
  rw [z]
  exact (residual_slice_names sys.iter l d u y N b (Cross.graph _) g' p m).choose

end IU13B2.Dyadic.InternalTree.Loom
