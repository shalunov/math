import IUPrintedDegreeLaws855Fused

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


open InvariantsUniversality.Chapter8.RawRepresentations (QuotientCarrier)
open InvariantsUniversality.Chapter8.DiagonalEvaluation
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)

/-- The monograph's actual quotient of real tapes under mutual oracle
computability. We only use equality on this carrier. -/
abbrev Degree := QuotientCarrier ActualDegrees

theorem same {x y : Cantor} : actualDegree x = actualDegree y ↔ actualTapeDegreeSame x y :=
  actualDegree_eq_iff x y

theorem eq_le {x y : Cantor} (h : actualDegree x = actualDegree y) : ActualTuringLe x y :=
  ((actualDegree_eq_iff _ _).mp h).1

theorem reduce_borel {A : Type} [MeasurableSpace A] {p q : A → Cantor}
    (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | ActualTuringLe (p x) (q x)} := by
  convert compilesTape_measurable p q hp hq using 1
  ext x
  exact (compilesTape_iff_actual_recursiveIn _ _).symm

theorem degree_borel {A : Type} [MeasurableSpace A] {p q : A → Cantor}
    (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | actualDegree (p x) = actualDegree (q x)} := by
  simp_rw [same]
  exact actualTapeDegreeSame_borel.preimage (hp.prodMk hq)

/-- A uniform Borel enumeration containing all tapes below y, with
unrestricted repetitions and irrelevant unsuccessful programs. -/
def candidate (n : ℕ) (y : Cantor) : Cantor :=
  fun i => decide (expressionBank (fun _ => 0) n (tapeNat y) i = 1)

theorem candidate_measurable (n : ℕ) : Measurable (candidate n) := by
  have hm : Measurable tapeNat :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable Bool.toNat).comp (measurable_pi_apply i)
  have he := (expressionBank_borel (fun _ => 0) n).comp hm
  exact measurable_pi_iff.mpr fun i =>
    (measurable_of_countable fun j : ℕ => decide (j = 1)).comp ((measurable_pi_apply i).comp he)

theorem candidate_covers {x y : Cantor} (h : ActualTuringLe x y) :
    ∃ i, candidate i y = x := by
  obtain ⟨c,hc⟩ := (compilesTape_iff_actual_recursiveIn x y).mpr h
  have e := expressionBank_exact (fun _ => 0) (tapeNat y) c (tapeNat x) hc
  refine ⟨exprIndex c,?_⟩
  funext i
  unfold candidate
  rw [e]
  simp only [tapeNat]
  exact (show ∀ b : Bool, decide (b.toNat = 1) = b by decide) (x i)

abbrev pair (x y : Cantor) := physicalInterleaveTape x y
def even (x : Cantor) : Cantor := fun i => x (2*i)
def odd (x : Cantor) : Cantor := fun i => x (2*i+1)

theorem even_pair (x y : Cantor) : even (pair x y) = x := by
  funext i; simp [even,pair,physicalInterleaveTape]

theorem odd_pair (x y : Cantor) : odd (pair x y) = y := by
  funext i
  simp only [odd,pair,physicalInterleaveTape, show (2*i+1)%2 ≠ 0 by omega,
    ite_false,show (2*i+1)/2 = i by omega]

theorem cont_even : Continuous even := continuous_pi fun _ => continuous_apply _
theorem cont_odd : Continuous odd := continuous_pi fun _ => continuous_apply _

theorem cont_pair {A : Type} [TopologicalSpace A] {x y : A → Cantor}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => pair (x z) (y z)) := by
  apply continuous_pi
  intro n
  unfold pair physicalInterleaveTape
  split
  · exact (continuous_apply _).comp hx
  · exact (continuous_apply _).comp hy

theorem pairL (x y : Cantor) : ActualTuringLe x (pair x y) :=
  physicalInterleaveTape_left_reduces x y

theorem pairR (x y : Cantor) : ActualTuringLe y (pair x y) :=
  physicalInterleaveTape_right_reduces x y

theorem pairLE {x y z : Cantor} (hx : ActualTuringLe x z) (hy : ActualTuringLe y z) :
    ActualTuringLe (pair x y) z :=
  physicalInterleaveTape_least hx hy

theorem upper_finite {ι : Type} [Finite ι] (f : ι → Cantor) :
    ∃ c, ∀ i, ActualTuringLe (f i) c := by
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ c : Cantor, ∀ i ∈ s, ActualTuringLe (f i) c by
    obtain ⟨c,hc⟩ := this Finset.univ
    exact ⟨c,fun i => hc i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨pair (f i) c, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact pairL _ _
    exact (hc _ hj).trans (pairR _ _)

theorem continuous_code {f : Cantor → Cantor} (hf : Continuous f) :
    ∃ c, ∀ x, ActualTuringLe (f x) (pair c x) := by
  obtain ⟨c,hc⟩ := prefix_read_single_oracle f (fun _ => univ)
    (fun _ => hasPrefixReads_of_continuousOn _ _ hf.continuousOn)
  exact ⟨c, fun x => hc x ⟨0,mem_univ _⟩⟩

end IUA41
