import RelayAlignCoordinate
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

theorem Reindex.composite [Countable V.obj]
    {forms' : List Formula} {k' χ' H' D' : V.obj}
    (w : Reindex V P L k χ H A U f D forms)
    (w' : Reindex V P L k' χ' H' A₁ U₀ f₀ D' forms')
    (sys : System V P L T D₀ φ ψ)
    (cmp : ComparisonHull V P L H A U f forms footprint)
    (aux : ComparisonHull V P L H' A₁ U₀ f₀ forms' [ciOffer.choose])
    (int : ∀ θ ∈ asks ciInter, θ ∈ forms')
    (tables : cleanTables V P L A U f p K A₁) (slots : oldSlots V P L A U f A₁)
    (old : V.mem A A₁) (z : V.mem U A₁) (k₀ : V.mem K A₁)
    (j₀ : V.mem (V.app f V.omegaTwo) A₁)
    (j₁ : V.sub (V.app f V.omegaTwo) A₁)
    (cut : Cut V P (V.app f V.omegaTwo) Y)
    (u : boundedRows V A Y K) (g : Generic (internalOrder sys.iter.orderOn) G)
    (d : RowBoard V Y L A₁ (projectedHit V K₁ G)) (m : p ∈ projectedHit V K₁ G)
    (clock : Clock V A₁ A ρ (V.app f V.omegaTwo))
    (inv : ∀ a, V.mem a A → V.mem a V.omegaTwo → V.app ρ (V.app f a) = a)
    (plan : cutRecords V P L A₁ U₀ f₀ ρ V.omega V.empty V.empty (V.app f V.omegaTwo) q K₁)
    (q₀ : q ∈ G)
    (σ : V.obj) (n : namesRows V A f Y K σ) (s : V.mem σ A₁)
    (forward : ∀ I, Generic (internalOrder (cut_order sys.iter.orderOn cut)) I → p ∈ I →
      LocalFilter V P L A (projectedHit V K I))
    (v : Visible (checkInclusion (Cross.graph sys.iter.orderOn) g)
      (g.name τ) (ownFilter V A₁ f₀ (projectedHit V K₁ G))) :
    let e := checkInclusion (Cross.graph sys.iter.orderOn) g
    let J := projectedHit V K (projectedHit V K₁ G)
    LocalFilter V P L A J ∧ J = Reading.Trace V A G ∧
      Visible e (localValue e (g.name τ) f₀ σ) (ownFilter V A f J) := by
  intro e J
  have c := w'.pick.1.c.hull.elements _ old w.pick.1.c.hull.count
  have l := d.project c old k₀ u m (fun _ t => forward _ t)
  have x := w.row_visible w' sys.iter z j₀ cut n s d.localG v
  have y := uncollapse_visible w.pick.1.c x
  have b : InternalTrace e A G := ⟨filterObj _ g,fun _ _ => in_filter _ g _⟩
  exact ⟨l,w.recover sys g l y b (fun _ a i h _ j k r t =>
    w.coordinate_return w' sys cmp aux int tables slots old z k₀ j₀ j₁ cut u g d m clock inv plan q₀
      l a i h j k r t),x⟩

end IU13B2.Dyadic.InternalTree.Loom
