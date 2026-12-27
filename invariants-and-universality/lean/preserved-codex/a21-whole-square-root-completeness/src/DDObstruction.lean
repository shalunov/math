import DDPaths

/-! Bounded low support follows from consecutive locks, not from a
postulated action on the limit. An inverse conjugacy on any stationary
law carried by the native paths therefore gives an infinite branch. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances)
variable {j k : ∀ n, Row T n} {N n t : ℕ}

theorem bounded_locks (hN : ∀ m ≥ N, locked T m t j k) (hn : N ≤ n) :
    ∃ (h : t+1 ≤ Variable.rank T n) (g : Branch.Vector),
      present T N t g ∧ present T n t g ∧ parity g = 1 ∧ responds T h (j (n+1)) (k (n+1)) g := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨h,g,hg,hp,he,_⟩ := hN N le_rfl
    exact ⟨h,g,hg,hg,hp,he⟩
  | succ m hm ih =>
    obtain ⟨h,g,hg,hp,he,hl⟩ := hN (m+1) (by omega)
    obtain ⟨_,f,hF,hf,_,hu⟩ := ih
    have heq := hl f (include_old hf) hu
    subst g
    exact ⟨h,f,hF,hg,hp,he⟩

theorem path_obstruction {x y : Tape Letter} (hx : paths T e x) (hy : paths T e y)
    (hf : ∀ a : ℝ, 0 < a → ∃ C : Code Letter, forecasts C x y a) :
    HasBranch T := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ := hy
  apply (reading_criterion T e).mp
  refine ⟨id,fun n => j (n+1),fun n => k (n+1),tendsto_id,?_⟩
  intro t
  obtain ⟨δ,hd,hu⟩ := phase_separation T e t
  obtain ⟨C,hC⟩ := hf (δ/1152) (by positivity)
  have hl : ∀ᶠ n in atTop, locked T n t j k := by
    filter_upwards [eventually_ge_atTop (max 2 (born T (t+1))),eventual_rank T (t+1),
      short_late T e C,ticks_late T e hd,hj,hk] with n hn h hs ht hx' hy'
    exact lock_at T e hd hu hn h hs hC hx' hy' ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  obtain ⟨ht,g,hF,hg,hp,he⟩ := bounded_locks T hN hm
  exact ⟨ht,(test_transport T e ht _ _ N).mpr
    ⟨(actual_signed T e ht _ _ _ 1).mpr ⟨g,hg,hp,he⟩,
      (quiet_iff T e ht _ _ hg hp he N).mpr hF⟩⟩

theorem reversal_implies_branch [MeasurableSpace Letter] [BorelSpace Letter]
    {μ : Measure (Tape Letter)} [IsProbabilityMeasure μ] {R : Tape Letter → Tape Letter}
    (hs : MeasurePreserving step μ μ) (ht : ∀ᵐ x ∂μ, paths T e x)
    (hr : AEMeasurable R μ) (hm : μ.map R = μ)
    (he : ∀ᵐ x ∂μ, R (step x) = back (R x)) : HasBranch T := by
  have hq : MeasurePreserving (hr.mk R) μ μ :=
    ⟨hr.measurable_mk,(Measure.map_congr hr.ae_eq_mk.symm).trans hm⟩
  have ht' : ∀ᵐ x ∂μ, paths T e (R x) := by
    filter_upwards [hq.quasiMeasurePreserving.ae ht,hr.ae_eq_mk] with x hx heq
    rwa [heq]
  obtain ⟨x,hx,hy,hf⟩ := (ht.and (ht'.and (reversal_forecasts hs hr he))).exists
  exact path_obstruction T e hx hy hf

end ToralAbC.Nested.Descent.Shift.Paired
