module
public import SKRReadBlocks

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def boundBand (t : ℝ) : ↥Band :=
  ⟨max (-1) (min t 1), le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem band_continuous : Continuous boundBand := by unfold boundBand; fun_prop

theorem band_val (t : ℝ) (e : |t| ≤ 1) :
    (boundBand t).val = t := by
  simp only [boundBand,min_eq_left (abs_le.mp e).2,max_eq_right (abs_le.mp e).1]

def decodedSite (l : Fin m → Fin d) (i : Fin n) (z : Fin d → Rail n) :=
  ∏ a, railMean i (z (l a))

def decodeMarked (i : Fin n) (l : Fin m → Fin d) (z : Fin d → Rail n) : MarkedPanel d :=
  (fun j => decodeBlock (z j.1,z j.2),
    boundBand (decodedSite l i z),boundBand ((∑ a : Fin n, decodedSite l a z)/n))

theorem decoded_site_meas (l : Fin m → Fin d) (i : Fin n) :
    Measurable (decodedSite l i) :=
  Finset.measurable_fun_prod _ fun a _ => (rail_mean_meas i).comp (measurable_pi_apply (l a))

theorem decode_marked_meas (i : Fin n) (l : Fin m → Fin d) :
    Measurable (decodeMarked i l) := by
  have q : Measurable (fun z : Fin d → Rail n => fun j : Fin d × Fin d =>
      decodeBlock (z j.1,z j.2)) :=
    measurable_pi_lambda _ fun j => (decode_meas n).comp
      ((measurable_pi_apply j.1).prodMk (measurable_pi_apply j.2))
  have v : Measurable (fun z : Fin d → Rail n => (∑ a : Fin n, decodedSite l a z)/n) :=
    (Finset.measurable_fun_sum _ fun a _ => decoded_site_meas l a).div_const _
  exact q.prodMk ((band_continuous.measurable.comp (decoded_site_meas l i)).prodMk
    (band_continuous.measurable.comp v))

theorem site_decodes (hb : 0 < β) (l : Fin m → Fin d) (i : Fin n) (p : Fin d → History n) :
    decodedSite l i (readMany d (rail β) p) = cloneOriginalSiteMoment β l p i := by
  apply Finset.prod_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [mem_unit_clock] with t h
  exact congrArg (fun x => SK.s x i) (unrollRail_rail hb.le (p (l a)) h)

theorem decode_original (hb : 0 < β) (i : Fin n) (l : Fin m → Fin d) (p : Fin d → History n) :
    decodeMarked i l (readMany d (rail β) p) = originalRead β i l p := by
  refine Prod.ext (funext fun j => decode_exact hb (p j.1) (p j.2))
    (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change (boundBand (decodedSite l i (readMany d (rail β) p))).val = _
    rw [site_decodes hb,band_val _ (clone_original_site_moment_cap β l i p)]
    rfl
  · change (boundBand ((∑ a : Fin n, decodedSite l a (readMany d (rail β) p))/n)).val = _
    simp_rw [site_decodes hb]
    exact band_val _ (clone_empirical_moment_cap (Fin.pos i) β l p)

-- REPORTS
end SK
end
end
#check SK.band_continuous
#print axioms SK.band_continuous
#check SK.band_val
#print axioms SK.band_val
#check SK.decoded_site_meas
#print axioms SK.decoded_site_meas
#check SK.decode_marked_meas
#print axioms SK.decode_marked_meas
#check SK.site_decodes
#print axioms SK.site_decodes
#check SK.decode_original
#print axioms SK.decode_original
