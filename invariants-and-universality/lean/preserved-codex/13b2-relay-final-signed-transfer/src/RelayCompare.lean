import RelayHull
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

theorem ComparisonHull.full_test [Countable V.obj] {l : List Formula}
    (w : ComparisonHull V P L H A U f forms l) (h : Universe V k χ H)
    (s : Cross.Stage V P L T D₀ Q R a)
    (m : V.mem a A) (d : V.Product U U D) (b : V.Product H Q B)
    (i : V.app f p ∈ ownFilter V A f G) (z : V.mem p A)
    (g : LocalFilter V (V.app f Q) (V.app f L) U (ownFilter V A f G))
    (vis : Visible e G₀ (ownFilter V A f G))
    (u : φ ∈ l) (r : ∀ i, V.mem (r₀ i) A) :
    ∃ q ∈ G, V.mem q A ∧ Refines (internalOrder (cut_order s.it.orderOn s.left)) q p ∧
      (∃ I, Generic (internalOrder s.it.orderOn) I ∧ q ∈ I) ∧
      ∀ I, ∀ g' : Generic (internalOrder s.it.orderOn) I, q ∈ I →
      (Sat (s.world g') ((s.before g').name B) ((s.before g').name ∘ r₀) φ ↔
       Sat E (interpret E G₀ (e.j D)) (localValue e G₀ f ∘ r₀) φ) := by
  obtain ⟨q,j,j₀,v,v'⟩ := (w.at_cut h m s.left s.it.orderOn d b z i g vis u r s.site).2
  have t : V.mem q Q := v.1
  exact ⟨q,j,j₀,v,generate (internalOrder s.it.orderOn) (((s.left _).mp t).1),
    fun _ g' y => v' _ (s.before g') ⟨y,t⟩⟩

theorem ComparisonHull.downward [Countable V.obj] {l : List Formula}
    (w : ComparisonHull V P L H A U f forms l) (h : Universe V k χ H)
    (s : Cross.Stage V P L T D₀ Q R a)
    (m : V.mem a A) (d : V.Product U U D) (b : V.Product H Q B)
    (i : V.app f p ∈ ownFilter V A f G) (z : V.mem p A)
    (g : LocalFilter V (V.app f Q) (V.app f L) U (ownFilter V A f G))
    (vis : Visible e G₀ (ownFilter V A f G))
    (u : φ ∈ l) (r : ∀ i, V.mem (r₀ i) A)
    (hf : ∀ I, ∀ g' : Generic (internalOrder s.it.orderOn) I, p ∈ I →
      Sat (s.world g') ((s.before g').name B) ((s.before g').name ∘ r₀) φ) :
    Sat E (interpret E G₀ (e.j D)) (localValue e G₀ f ∘ r₀) φ := by
  obtain ⟨q,_,_,v,⟨I,g',j⟩,c⟩ := w.full_test h s m d b i z g vis u r
  exact (c _ g' j).mp (hf _ g' (g'.weaker _ j _
    ⟨g'.valid _ j,((s.left _).mp v.2.1).1,v.2.2⟩))

end IU13B2.Dyadic.InternalTree.Loom
