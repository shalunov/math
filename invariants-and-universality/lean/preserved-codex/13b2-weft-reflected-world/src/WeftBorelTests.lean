import WeftTraceTests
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

/-- From any Borel trace in the actual omega-one extension. The code of
the Borel set is not required to be ground. -/
theorem borel_tests [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) (A : V.obj) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ Q₀ R₀, ∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty, (∃ N Y U S, Mounted s N Y U S) ∧
    ∃ r v H, OnOld V Q₀ R₀ G e r v H ∧
      (∀ x, V.mem x (C V) → ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x)) ∧
    ∀ Z, BorelC E Z →
      (∀ x, V.mem x (C V) → (E.mem (e.j x) Z ↔ E.atPair (e.j A) (e.j x) (E.app v (e.j x)))) →
    ∃ X Y K U F i π z, Circuit V X Y U F ∧ V.mem i X ∧ Grid V π ∧
      (∀ x, E.mem x (C E) → (E.mem x Z ↔ pairedTest E (e.j X) (e.j Y) (e.j K) (e.j π) (e.j i) x z)) ∧
      resultingTests sys A Q₀ R₀ X Y K π i G e z := by
  intro E e
  obtain ⟨Q₀,b⟩ := cut_exists V P V.empty
  obtain ⟨R₀,d⟩ := cut_exists V P (V.succ V.empty)
  have m := V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1
  have j₀ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ m
  obtain ⟨s,N',Y,U,S,y⟩ := mount sys j₀ b d
  obtain ⟨r,v,H,c,o⟩ := one_graph sys k s M g
  refine ⟨Q₀,R₀,s,⟨N',Y,U,S,y⟩,r,v,H,c,o,?_⟩
  intro Z z h
  refine from_one sys k M g s y c ⟨z,?_⟩
  intro x x'
  obtain ⟨u,n,l⟩ := o x x'
  exact ⟨u,n,l,(h x x').trans (by rw [←l,e.graph])⟩

end IU13B2.Dyadic.InternalTree.Loom
