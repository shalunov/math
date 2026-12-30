import FirstJump.Majorants.Approximation
import FirstJump.Majorants.Ball
import FirstJump.Majorants.Cube

/-!
# Closed approximate requirements and their simultaneous solutions

A candidate is a point of the Hilbert cube together with one weak unit ball
element per row. The auxiliary ball coordinates are eliminated by projection.
The public cube records all clopen means, in particular every finite cylinder.
-/
noncomputable section
namespace FirstJump.Majorants
open Set TopologicalSpace MeasureTheory Filter Topology
open scoped unitInterval RealInnerProductSpace

variable {ι X Ω : Type} [TopologicalSpace X] [MetrizableSpace X]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

abbrev Index (ι Ω : Type) [TopologicalSpace Ω] := ι × Clopens Ω

variable (ν : Measure Ω) [IsProbabilityMeasure ν]
  (e : Index ι Ω ↪ ℕ) (cap : ι → ℝ)
  {B : ι → ((X × Cube) × Ω) → ℝ} (D : ∀ i, Approx (B i))

abbrev Candidate (X ι : Type) {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) :=
  (X × Cube) × (ι → Ball ν)

def Stage (n : ℕ) (t : Candidate X ι ν) : Prop :=
  ∀ i, ((∫ w, vector (t.2 i) w ∂ν) ≤ cap i) ∧
    (∀ s : Clopens Ω, (∫ w in (s : Set Ω), vector (t.2 i) w ∂ν) =
       ν.real (s : Set Ω) * (t.1.2 (e (i,s))).val) ∧
    ∀ s : Set Ω, MeasurableSet s →
      ((∫ w in s, (D i).a n (t.1,w) ∂ν) ≤ (∫ w in s, vector (t.2 i) w ∂ν)) ∧
      ((∫ w in s, vector (t.2 i) w ∂ν) ≤ (∫ _ in s, (1:ℝ) ∂ν))

private theorem closed_all {α : Type} {β : Sort _} [TopologicalSpace α] {p : α → β → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

theorem stage_closed (n : ℕ) : IsClosed {t | Stage ν e cap D n t} := by
  unfold Stage
  apply closed_all
  intro i
  have hq : Continuous (fun t : Candidate X ι ν => t.2 i) :=
    (continuous_apply i).comp continuous_snd
  rw [ofPred_and, ofPred_and]
  refine (isClosed_le (vector_cont_integral.comp hq) continuous_const).inter
    (IsClosed.inter ?_ ?_)
  · apply closed_all
    intro s
    refine isClosed_eq ((vector_cont_setIntegral s.isClopen.isOpen.measurableSet).comp hq)
      (continuous_const.mul ?_)
    exact continuous_subtype_val.comp ((continuous_apply _).comp
      (continuous_snd.comp continuous_fst))
  · apply closed_all
    intro s
    apply closed_all
    intro hs
    have hc := (vector_cont_setIntegral hs).comp hq
    rw [ofPred_and]
    exact (isClosed_le (((D i).cont_integral (ν := ν.restrict s) n).comp continuous_fst)
        hc).inter (isClosed_le hc continuous_const)

omit [MetrizableSpace X] in
theorem stage_mono {n m : ℕ} (h : n ≤ m) {t : Candidate X ι ν}
    (ht : Stage ν e cap D m t) : Stage ν e cap D n t := by
  intro i
  obtain ⟨a,b,c⟩ := ht i
  refine ⟨a,b,fun s hs => ⟨?_,(c s hs).2⟩⟩
  exact (integral_mono ((D i).integ n t.1) ((D i).integ m t.1)
    (fun w => (D i).mono h (t.1,w))).trans (c s hs).1

/-- Each required mean is a continuous interval coordinate. We use zero when
the conditioning set has measure zero, and retain the multiplied equation. -/
private def mean (n : ℕ) (z : X × Cube) (j : Index ι Ω) : I :=
  ⟨(∫ w in (j.2 : Set Ω), (D j.1).a n (z,w) ∂ν) / ν.real (j.2 : Set Ω), by
    have hl : 0 ≤ ∫ w in (j.2 : Set Ω), (D j.1).a n (z,w) ∂ν :=
      integral_nonneg fun _ => ((D j.1).unit n _).1
    have hu : (∫ w in (j.2 : Set Ω), (D j.1).a n (z,w) ∂ν) ≤ ν.real (j.2 : Set Ω) := by
      have t := integral_mono ((D j.1).integ (ν := ν.restrict (j.2 : Set Ω)) n z)
        (integrable_const (1:ℝ)) (fun w => ((D j.1).unit n (z,w)).2)
      simpa only [setIntegral_const, smul_eq_mul, mul_one] using t
    refine ⟨div_nonneg hl measureReal_nonneg, ?_⟩
    rcases measureReal_nonneg (μ := ν) (s := (j.2 : Set Ω)) |>.eq_or_lt with h|h
    · simp [← h]
    exact (div_le_one h).mpr hu⟩

omit [MetrizableSpace X] in
private theorem mean_eq (n : ℕ) (z : X × Cube) (j : Index ι Ω) :
    (∫ w in (j.2 : Set Ω), (D j.1).a n (z,w) ∂ν) =
      ν.real (j.2 : Set Ω) * (mean ν D n z j).val := by
  by_cases h : ν.real (j.2 : Set Ω) = 0
  · rw [h, zero_mul]
    exact setIntegral_measure_zero _ ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)
  exact (mul_div_cancel₀ _ h).symm

private theorem mean_cont (n : ℕ) (j : Index ι Ω) :
    Continuous fun z => mean ν D n z j :=
  (((D j.1).cont_integral (ν := ν.restrict (j.2 : Set Ω)) n).div_const _).subtype_mk _

private theorem solve_means (n : ℕ) (b : X) :
    ∃ p : Cube, ∀ j, mean ν D n (b,p) j = p (e j) := by
  classical
  let f : Cube → Cube := fun p => Function.extend e (mean ν D n (b,p)) 0
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    by_cases h : ∃ j, e j = k
    · obtain ⟨j,rfl⟩ := h
      simp only [f, e.injective.extend_apply]
      exact (mean_cont ν D n j).comp (continuous_const.prodMk continuous_id)
    simp only [f, Function.extend_apply' _ _ _ h]
    exact continuous_const
  obtain ⟨p,hp⟩ := cube_fixed f hf
  refine ⟨p,fun j => ?_⟩
  simpa only [f, e.injective.extend_apply] using congrFun hp (e j)

theorem stage_nonempty (hm : ∀ i z, (∫ w, B i (z,w) ∂ν) ≤ cap i) (n : ℕ) (b : X) :
    ∃ t : Candidate X ι ν, t.1.1 = b ∧ Stage ν e cap D n t := by
  obtain ⟨p,hp⟩ := solve_means ν e D n b
  choose q hq using fun i => pack_of_unit (ν := ν)
    ((D i).integ n (b,p) (ν := ν)).aestronglyMeasurable
    (fun w => (D i).unit n ((b,p),w))
  refine ⟨((b,p),q),rfl,fun i => ?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [integral_congr_ae (hq i)]
    exact (integral_mono ((D i).integ _ _) ((D i).limit_integ _)
      (fun _ => (D i).le _ _)).trans (hm i _)
  · intro s
    rw [integral_congr_ae (ae_restrict_of_ae (hq i)), ← hp (i,s)]
    exact mean_eq ν D n (b,p) (i,s)
  · intro s _
    rw [integral_congr_ae (ae_restrict_of_ae (hq i))]
    exact ⟨le_rfl, integral_mono ((D i).integ _ _) (integrable_const _)
      (fun _ => ((D i).unit _ _).2)⟩

end FirstJump.Majorants

