import RelaySignedCandidate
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

def rejectedBy (M : Presentation O) (Q₀ R₀ B k τ p r x y : V.obj) :=
  Refines O r p ∧ V.mem x (C V) ∧ V.mem y (C V) ∧ realOn M τ r ∧
  (∃ u v, Refines O r u ∧ V.mem u R₀ ∧ V.atPair u V.empty v ∧ rootLabel V Q₀ v x y) ∧
  ∀ I, ∀ g : Generic O I, r ∈ I →
    (testPoint (extension M g) ((checkInclusion M g).j (V.app k x)) (g.name τ) ↔ ¬ V.atPair B x y)

theorem pick_failure [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (v : vertical V B) (a : Circuit V X Y Z F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i k) (w : constraints V D) (b : V.Map k (C V) D)
    (l : Cut V P J Q) (h : V.mem J V.omegaOne) (n : V.mem V.empty J)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn l)))
    (p₀ : V.mem p Q) (rt : realOn M τ p)
    (fail : ¬ readerConclusion sys B Q₀ R₀) :
    ∃ r x y, rejectedBy M Q₀ R₀ B k τ p r x y := by
  obtain ⟨G,g,j⟩ := generate (internalOrder (cut_order sys.iter.orderOn l)) p₀
  have z : ¬ GraphTrace V Q₀ R₀ B k G (checkInclusion M g) (g.name τ) :=
    fun y => fail (read_at sys s m l h n M g v a u d c w b y)
  have bad : ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ rootValue V Q₀ R₀ G x y ∧
      ¬ (V.atPair B x y ↔ testPoint (extension M g) ((checkInclusion M g).j (V.app k x)) (g.name τ)) := by
    by_contra i
    exact z ⟨rt G g j,fun x y m u t => Classical.byContradiction fun q => i ⟨x,y,m,u,t,q⟩⟩
  obtain ⟨x,y,m,u,t,o⟩ := bad
  obtain ⟨_,r,r₁,f⟩ := force_error M g j t _ o
  obtain ⟨_,⟨i,x₁⟩,_,v₀,b₀⟩ := t
  obtain ⟨_,_,e,t₁⟩ := g.directed _ r _ i
  refine ⟨_,_,_,e.trans r₁,m,u,fun _ h y => rt _ h (h.weaker _ y _ (e.trans r₁)),
    ⟨_,_,t₁,x₁,v₀,b₀⟩,?_⟩
  intro I k' j'
  have err := (f k' (k'.weaker _ j' _ e)).2
  exact ⟨fun a y => err (iff_of_true y a),fun n => Classical.byContradiction fun h =>
    err (iff_of_false n h)⟩

end IU13B2.Dyadic.InternalTree.Loom
