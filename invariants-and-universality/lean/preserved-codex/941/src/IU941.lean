import IU941CompactProducts
import IU941Orbit
import IU941PCP
import IU941Powers
import IU941Boundary

/-! Theorem 9.4.1, "Marked-roster classification" (mr:classification).
The notation T in the printed statement uses heads. All comparisons here
use HeadT on Base, including both powers. The proofs pass between the
two printed presentations via the existing head/actual-mark reductions.
-/

namespace InvariantsUniversality.MarkedFreeze
open Set MeasureTheory TopologicalSpace
open MarkedRoster (Base HeadT)
open JPCube (Cantor)
open CompactRectangles (Candidate cofinalFamily)
open Compact941 (comparison Retains family)
open EPiToken (EPiDomain epi)
open BorelCategory (sourceOrbit)
open NonarchimedeanTSI (HasOpenSubgroupBasis BiInvariantDist)
open ExhaustionRoster (CLI IsPi03)
open Solecki (PIdeal)

universe u v

/-- The five parts of Theorem 9.4.1 in printed order. -/
theorem printed_9_4_1 :
    -- (i) Analytic compact carriers, spectrum and countable products.
    ((∀ I : BorelNatIdeal,
      PolishSpace Base ∧ Equivalence (IdealHead I) ∧
      MeasurableSet {p : Base × Base | IdealHead I p.1 p.2} ∧
      (∀ V : Set Base, IsOpen V → V.Nonempty →
        ∃ A : Set (Candidate V), AnalyticSet A ∧ cofinalFamily (comparison I) A) ∧
      Retains (IdealHead I)) ∧
    (∀ (K : Type u) [Countable K] [Nonempty K] (J : K → BorelNatIdeal),
      (∃ (I : BorelNatIdeal) (b : Base ≃ₜ (K → Base)),
        ∀ x y, IdealHead I x y ↔ family J (b x) (b y)) ∧
      PolishSpace (K → Base) ∧ Retains (family J) ∧
      ∀ (Z : Type v) [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
        (E : Z → Z → Prop), Retains E →
          Retains (fun x y : Z × (K → Base) => E x.1 y.1 ∧ family J x.2 y.2))) ∧
    -- (ii) Lower bound and the obstruction on every nonmeager Borel restriction.
    (∀ I : BorelNatIdeal, BorelRed HeadT.r (IdealHead I) ∧
      ¬ BorelRed (IdealHead I) (epi (B := Cantor)) ∧
      ∀ A : Set Base, MeasurableSet A → ¬ IsMeagre A →
        ¬ ∃ f : A → EPiDomain Cantor, Measurable f ∧
          ∀ x y, IdealHead I x.val y.val ↔ epi (f x) (f y)) ∧
    -- (iii) Orbit threshold, concrete CLI witness and non-Archimedean TSI exclusion.
    (∀ I : BorelNatIdeal, (PolishOrbitReducible I ↔ PIdeal I) ∧
      (PIdeal I → ∃ M : Submeasure.ExhaustionMass,
        IsTopologicalGroup (CLI M) ∧ PolishSpace (CLI M) ∧ CompleteSpace (CLI M) ∧
        (∀ g x y : CLI M, dist (g*x) (g*y) = dist x y) ∧
        ContinuousSMul (CLI M) Base ∧
        (∀ x y : Base, IdealHead I x y ↔ ∃ g : CLI M, g • x = y) ∧
        IsPi03 {p : Base × Base | IdealHead I p.1 p.2}) ∧
      (∀ (G : Type u) [Group G] [MetricSpace G] [IsTopologicalGroup G]
        [SecondCountableTopology G] [CompleteSpace G] [MeasurableSpace G] [BorelSpace G],
        HasOpenSubgroupBasis G → BiInvariantDist G →
        ∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y],
        Measurable (fun p : G × Y => p.1 • p.2) →
        ¬ BorelRed (IdealHead I) (sourceOrbit G : Setoid Y))) ∧
    -- (iv) Classification, identification of the degrees, and powers.
    ((∀ I : BorelNatIdeal,
      (markedModelClassifiable I ↔ markedPCPStar I) ∧
      (markedPCPStar I ↔ IsFinIdeal I ∨ IsFinPlusFullIdeal I ∨ IsJThreeIdeal I) ∧
      (IsFinIdeal I ∨ IsFinPlusFullIdeal I →
        BorelRed (IdealHead I) HeadT.r ∧ BorelRed HeadT.r (IdealHead I)) ∧
      (IsJThreeIdeal I →
        BorelRed (IdealHead I) (fun a b : ℕ → Base => ∀ i, HeadT (a i) (b i)) ∧
        BorelRed (fun a b : ℕ → Base => ∀ i, HeadT (a i) (b i)) (IdealHead I))) ∧
    (∀ n : ℕ, 0 < n →
      BorelRed (fun a b : Fin n → Base => ∀ i, HeadT (a i) (b i)) HeadT.r ∧
      BorelRed HeadT.r (fun a b : Fin n → Base => ∀ i, HeadT (a i) (b i))) ∧
    BorelRed HeadT.r (fun a b : ℕ → Base => ∀ i, HeadT (a i) (b i)) ∧
    ¬ BorelRed (fun a b : ℕ → Base => ∀ i, HeadT (a i) (b i)) HeadT.r) ∧
    -- (v) The boundary at E₁ × E₃.
    (∀ I : BorelNatIdeal,
      ((BorelRed (IdealHead I) EOneThree ∧ ¬ BorelRed EOneThree (IdealHead I)) ↔
        IsFinIdeal I ∨ IsFinPlusFullIdeal I) ∧
      (PIdeal I → ¬ (IsFinIdeal I ∨ IsFinPlusFullIdeal I) →
        ¬ BorelRed (IdealHead I) EOneThree ∧ ¬ BorelRed EOneThree (IdealHead I)) ∧
      (¬ PIdeal I → BorelRed EOneThree (IdealHead I))) := by
  refine ⟨Compact941.classification_clause_i, ?_, printed_9_4_1_iii,
    ⟨?_, marked_finite_powers, marked_countable_power_strict⟩, marked_product_boundary⟩
  · intro I
    obtain ⟨lower,obstruction⟩ := idealHead_t_and_no_epi_nonmeagre I
    exact ⟨headT_to_idealHead I, fun r => FreshMarked.marked_not_epi (lower.trans r), obstruction⟩
  · intro I
    obtain ⟨models,types⟩ := printed_pcpStar_threshold I
    refine ⟨models,types,?_,?_⟩
    · intro h
      have r := h.elim (idealHead_fin_bireduction I) (idealHead_finPlusFull_bireduction I)
      exact ⟨r.1.trans head_marked_bireduction.2,headT_to_idealHead I⟩
    · intro h
      obtain ⟨f,g⟩ := idealHead_jThree_bireduction I h
      exact ⟨f.trans headPower_markedPower.2,headPower_markedPower.1.trans g⟩

#print axioms printed_9_4_1

end InvariantsUniversality.MarkedFreeze
