import RelayBenchReverse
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


theorem unique_real_part (t : V.isTrans Y) (r : FirstTrace.Roster V Y X P)
    (b : V.mem K Y) (e : realPart V Y V.omega K) : K = X := by
  apply V.laws.ext
  intro p
  have f := real_part r
  exact ⟨fun i => (f _ (t _ b _ i)).mpr ((e _ (t _ b _ i)).mp i),
    fun i => (e _ (t _ r.space _ i)).mpr ((f _ (t _ r.space _ i)).mp i)⟩

theorem localJoint.raiseValid (m : localJoint V Y W X P Q T L) (a : openShelves V Y π)
    (s : StrongSection V Y H π (jointRequests.map coreCut)) (c : completeInside V Y H)
    (z : validAll V H V.omega V.empty p) : validAll V Y V.omega V.empty p := by
  obtain ⟨r,q,_,b⟩ := m.at_shelf s c
  intro X' i y
  obtain rfl := unique_real_part s.outer.transitive m.1 i y
  exact (local_valid m.1 m.2.1 (m.domain a)).mpr
    ((local_valid r q b).mp (z _ r.space (real_part r)))

theorem localJoint.raiseCover (m : localJoint V Y W X P Q T L) (a : openShelves V Y π)
    (s : StrongSection V Y H π (jointRequests.map coreCut)) (c : completeInside V Y H)
    (z : coverHere V H V.omega V.empty D) : coverHere V Y V.omega V.empty D := by
  obtain ⟨r,q,_,b⟩ := m.at_shelf s c
  intro X' i y x _ l
  obtain rfl := unique_real_part s.outer.transitive m.1 i y
  have v := (local_valid m.1 m.2.1 (m.domain a)).mp l
  exact z _ r.space (real_part r) x (s.inner.transitive _ b.stock _ v) ((local_valid r q b).mpr v)

end IU13B2.Dyadic.InternalTree.Loom
