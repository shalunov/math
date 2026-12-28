import ShuttleSeparation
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

def comparisonFailure (V : ZFCModel.{0}) (Q₀ R₀ A U f B k τ N p q q₀ Q L : V.obj)
    {O O' : IU11121.Forcing.Order V.toSets} (M : Presentation O) (M' : Presentation O') :=
  ∀ {G}, ∀ h : Generic O' G, q₀ ∈ G →
    readOnCut V L A U f Q₀ R₀ B k G ∧
    separates V A f Q₀ R₀ B k q₀ M' h ∧
    ∃ I, ∃ g : Generic O I, ∃ j : Inclusion (extension M' h) (extension M g),
      q ∈ I ∧ linkedWitness V Q₀ R₀ A U f B k τ N p _ M Q G (checkInclusion M' h) I g j ∧
        ∀ t, j.j t ≠ g.name τ

theorem failure_at [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (v : vertical V B) (a : Circuit V X Y Z F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i k) (w : constraints V D) (b : V.Map k (C V) D)
    (M : Presentation (internalOrder sys.iter.orderOn)) (t : TraceCondition M Q₀ R₀ B k τ p)
    (j₀ : V.mem J V.omegaOne) (n : V.mem V.empty J) (cut : Cut V P J Q)
    (l : Bank13B2.Prefix V q J q₀)
    (r : Refines (internalOrder sys.iter.orderOn) q p)
    (z : ∀ {G}, Generic (internalOrder (cut_order sys.iter.orderOn cut)) G → q₀ ∈ G →
      readOnCut V L A U f Q₀ R₀ B k G)
    (val : ∀ {I}, ∀ g : Generic (internalOrder sys.iter.orderOn) I, q ∈ I →
      localEvaluation M A U f p τ N g) (fail : ¬ readerConclusion sys B Q₀ R₀) :
    comparisonFailure V Q₀ R₀ A U f B k τ N p q q₀ Q L M
      (Cross.graph (cut_order sys.iter.orderOn cut)) := by
  intro G h e
  let M' := Cross.graph (cut_order sys.iter.orderOn cut)
  have i₀ := z h e
  have err := separated sys s m v a u d c w b cut j₀ n M' h e i₀ fail
  have j := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ j₀
  have sub := cut_inside s.right cut (one_sub (ord_mem V.laws.omegaOne_spec.1.1 j₀) n)
  obtain ⟨I,g,y,o,l₀⟩ := paired_lift sys M cut j sub M' h r.1 l e i₀ (p := p) (τ := τ)
    (fun {_} g x => ⟨val g x,t.2 g (g.weaker _ x _ r)⟩)
  exact ⟨i₀,err,I,g,y,o,l₀,omitted M' h err _ y l₀.2.1 i₀ w b l₀.2.2.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom
