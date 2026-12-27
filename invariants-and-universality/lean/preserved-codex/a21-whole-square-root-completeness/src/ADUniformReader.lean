import ADAxisBound

/-! A measurable reversal supplies a single finite code at each accuracy
on almost every orbit. For all later scales and all disjoint families
of observed cycles, this one code predicts the inherited high digits
with a quantitative error bound independent of the phases. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n t : ℕ}

def predicted (C : Code Letter) (δ : ℝ) (h : t+1 ≤ Variable.rank T n)
    (i : Fin (t+1)) (j : Row T n) :=
  readAxis T e δ h i (scan C (twisted T e n j))

def readsAt (x y : Tape Letter) (C : Code Letter) (t : ℕ) (δ a : ℝ) :=
  ∀ n ≥ max 2 (born T (t+1)), ∀ (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1)),
    ∀ {I : Type} (D : Finset I) (z : I → ℤ) (b c : ℕ) (j k : I → Row T n),
    packedReads D z (TraceGauge.angleAt T e n).q b c →
    (∀ u ∈ D, inside C x (z u) (twisted T e n (j u)) ∧ turns y (z u) (twisted T e n (k u))) →
    (((D.filter fun u => predicted T e C δ h i (j u) ≠ high T h i (k u)).card:ℝ) *
      ((TraceGauge.angleAt T e n).q * δ)) ≤ (b+c:ℝ)*a

theorem digit_budget {x y : Tape Letter} {C : Code Letter} {a δ : ℝ}
    (hu : unambiguous T e t δ) (hf : forecasts C x y a) : readsAt T e x y C t δ a := by
  intro n hn h i I D z b c j k hp ht
  let W := D.filter fun u => predicted T e C δ h i (j u) ≠ high T h i (k u)
  have hW : W ⊆ D := Finset.filter_subset _ _
  refine le_trans ?_ (packed_budget hf (packed_mono hp hW))
  have he (u) (hw : u ∈ W) :
      (TraceGauge.angleAt T e n).q * δ ≤ ((wrong C x y (z u) (TraceGauge.angleAt T e n).q).card:ℝ) := by
    obtain ⟨hs,hv⟩ := ht u (hW hw)
    exact le_of_not_ge fun hm => (Finset.mem_filter.mp hw).2
      (row_hit T e hu hn h i (j u) (k u) hs hv hm)
  have hs := Finset.sum_le_sum he
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  exact hs

theorem reversal_digit_budget [MeasurableSpace Letter] [BorelSpace Letter]
    {μ : Measure (Tape Letter)} [IsProbabilityMeasure μ] {R : Tape Letter → Tape Letter}
    (hs : MeasurePreserving step μ μ) (hr : AEMeasurable R μ)
    (he : ∀ᵐ x ∂μ, R (step x) = back (R x)) :
    ∃ δ : ℕ → ℝ, (∀ t, 0 < δ t) ∧
      ∀ᵐ x ∂μ, ∀ a : ℝ, 0 < a → ∃ C : Code Letter,
        ∀ t, readsAt T e x (R x) C t (δ t) a := by
  choose δ hd hu using phase_separation T e
  refine ⟨δ,hd,?_⟩
  filter_upwards [reversal_forecasts hs hr he] with x hx
  intro a ha
  obtain ⟨C,hC⟩ := hx a ha
  exact ⟨C,fun t => digit_budget T e (hu t) hC⟩

end ToralAbC.Nested.Descent.Shift
