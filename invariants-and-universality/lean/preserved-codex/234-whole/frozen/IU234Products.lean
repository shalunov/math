import IU234Readings
import IU231Criterion

/-! Literal Borel equivalence relations, competitors and coordinatewise reductions. -/
open Set Function Topology Filter
open InvariantsUniversality.ThirdPower InvariantsUniversality.PrimeExtension
open InvariantsUniversality.Resampling
noncomputable section
namespace IU234
universe u v

structure ER where
  X : Type u
  [top : TopologicalSpace X]
  [pol : PolishSpace X]
  [meas : MeasurableSpace X]
  [bor : BorelSpace X]
  rel : X → X → Prop
  eqv : Equivalence rel
  graph : MeasurableSet {p : X × X | rel p.1 p.2}

attribute [instance] ER.top ER.pol ER.meas ER.bor

structure VSpec where
  Y : ℕ → Type u
  [metric : ∀ n, MetricSpace (Y n)]
  [pol : ∀ n, PolishSpace (Y n)]
  [meas : ∀ n, MeasurableSpace (Y n)]
  [bor : ∀ n, BorelSpace (Y n)]

attribute [instance] VSpec.metric VSpec.pol VSpec.meas VSpec.bor

def VSpec.V (D : VSpec) (x y : ∀ n, D.Y n) :=
  Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0)

/-- A Borel reduction into a countable product of V relations. -/
structure VProduct (F : ER.{u}) where
  K : Type u
  [count : Countable K]
  D : K → VSpec.{u}
  q : F.X → ∀ k n, (D k).Y n
  borel : Measurable q
  red : Red F.rel (fun x y => ∀ k, (D k).V (x k) (y k)) q

/-- The additive third-level bound is on each whole graph. -/
structure SigmaProduct (F : ER.{u}) where
  K : Type u
  [count : Countable K]
  D : K → ER.{u}
  rank : ∀ k, PrimeSigma 3 {p : (D k).X × (D k).X | (D k).rel p.1 p.2}
  q : F.X → ∀ k, (D k).X
  borel : Measurable q
  red : Red F.rel (fun x y => ∀ k, (D k).rel (x k) (y k)) q

attribute [instance] VProduct.count SigmaProduct.count

/-- An arbitrary countable family of live Baire observations on the original tapes. -/
def Erases (E : Tape → Tape → Prop) (P : ER.{u} → Type (u+1)) :=
  ∀ (I : Type v) [Countable I] (F : I → ER.{u}), (∀ i, P (F i)) →
    ∀ a : ∀ i, Tape → (F i).X, (∀ i, BaireMap (a i)) → (∀ i, Hom E (F i).rel (a i)) →
      ∀ C ∈ residual Tape, ∃ h, Copy E C h ∧ ∀ i x y, (F i).rel (a i (h x)) (a i (h y))

/-- The actual reduction coordinates are read together, with no assumptions about collisions. -/
theorem weighted_products (w : Weights) : Erases.{u,v} (Ew w) VProduct := by
  intro I _ F P a ha hom C hC
  let read (t : Σ i, (P i).K) : Reading.{u} w :=
    { Y := ((P t.1).D t.2).Y
      met := ((P t.1).D t.2).metric
      read := fun x => (P t.1).q (a t.1 x) t.2
      hom := fun x y he => ((P t.1).red _ _).mp (hom t.1 x y he) t.2 }
  have reg (t : Σ i, (P i).K) : Regular (read t) := by
    rcases t with ⟨i,k⟩
    intro n
    have m : Measurable (fun z => (P i).q z k n) :=
      (measurable_pi_apply n).comp ((measurable_pi_apply k).comp (P i).borel)
    exact ⟨show SecondCountableTopology (((P i).D k).Y n) from inferInstance,
      baire_post (ha i) m⟩
  obtain ⟨h,hc,out⟩ := weighted_common_copy read reg C hC
  exact ⟨h,hc,fun i x y => ((P i).red _ _).mpr fun k => out ⟨i,k⟩ x y⟩

end IU234
