import WeftRealTests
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

/-- The shorter iteration is constructed over the given intermediate
world. No witness in its extension is presumed. -/
def localSystem (V : ZFCModel.{0}) (A : V.obj) :=
  ∃ P L T D₀ φ ψ, ∃ sys : System V P L T D₀ φ ψ, GroundResults sys ∧
    (∀ U, V.isTrans U → Count V U → ¬Rise.Ready V P L U) ∧
    ∃ Q, ∃ k : Cut V P V.omegaOne Q,
    let M := Cross.graph (cut_order sys.iter.orderOn k)
    (∃ G, Generic (internalOrder (cut_order sys.iter.orderOn k)) G) ∧
    ∀ {G : Set V.obj}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G,
    let E := extension M g
    let e := checkInclusion M g
    ∃ Q₀ R₀, ∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty, (∃ N Y U S, Mounted s N Y U S) ∧
    ∃ r v H, OnOld V Q₀ R₀ G e r v H ∧
      (∀ x, V.mem x (C V) → ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x)) ∧
    ∀ Z, BorelC E Z →
      (∀ x, V.mem x (C V) → (E.mem (e.j x) Z ↔ E.atPair (e.j A) (e.j x) (E.app v (e.j x)))) →
    ∃ J R, V.mem J V.omegaOne ∧ V.mem V.empty J ∧ Count V J ∧ ∃ l : Cut V P J R,
      let N := Cross.graph (cut_order sys.iter.orderOn l)
      ∃ t p q τ, readsGraph N t Q₀ R₀ p q τ ∧ definedByReader N t A

theorem local_system [Countable V.obj] (c : CH V) (h : vertical V A) : localSystem V A := by
  obtain ⟨P,L,T,D,φ,ψ,sys⟩ := Construction.system V
  obtain ⟨Q,k⟩ := cut_exists V P V.omegaOne
  obtain ⟨G,g,_⟩ := generate (internalOrder (cut_order sys.iter.orderOn k)) (blank_at sys.iter k)
  exact ⟨P,L,T,D,φ,ψ,sys,ground_results sys c,fun _ t b => no_transitive_ready sys t b,
    Q,k,⟨G,g⟩,fun {_} g₀ => real_tests sys k (Cross.graph _) g₀ A h⟩

end IU13B2.Dyadic.InternalTree.Loom
