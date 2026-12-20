module

public import SKClonePanelPhysicalTilt
public import SKMarkedLaw

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal Topology
namespace SK

theorem r102_actual_marked_is_physical_panel {Γ β : ℝ} {n : ℕ} (K : Kern) (g : Sample n) :
    tiltedPathLaw Γ β K g = clonePanelMarked Γ β 0 K g := rfl

def r102MarkedPhasePairMean {n : ℕ} (Γ β a : ℝ) (K : Kern) (g : Sample n) (s t : ℝ) :=
  ∫ p,Q p s t ∂clonePanelMarked Γ β a K g

theorem r102_marked_phase_window_tail {Γ β a r : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (hr : 0<r) :
    ∃ δ>0,∀ {n : ℕ} (g : Sample n) {l h : ℝ}, 0≤l → l≤h → h≤β → h-l≤δ →
      (clonePanelMarked Γ β a K g).real {p | (n:ℝ)*r<(Jumps (Ioc l h) p:ℝ)} ≤
        Real.exp (1-(n:ℝ)) := by
  let C := 2*(‖K‖+|a|)
  let u := (C+2)/r
  let L := Γ*(Real.exp (u+1)-1)
  let δ := 1/(L+1)
  have hC : 0≤C := by positivity
  have hu : 0≤u := by positivity
  have hL : 0≤L := mul_nonneg hg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith)))
  have hδ : 0<δ := by positivity
  have he : u*r=C+2 := div_mul_cancel₀ _ hr.ne'
  have hδL : δ*(L+1)=1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro n g l h hl hlh hh hlen
  have arc : PhysicalArc β (Ioc l h) (h-l) :=
    direct_arc hl hlh hh measurableSet_Ioc Ioo_subset_Ioc_self Ioc_subset_Icc_self
  refine (original_pin_window_tail_under_domination (energy g) hg hb arc hu
    (B:=(n:ℝ)*r) (clone_panel_marked_domination hg hb a K g)).trans (Real.exp_le_exp.mpr ?_)
  have h1 : Γ*(h-l)*(Real.exp (u+1)-1)≤1 := by
    have hle := mul_le_mul_of_nonneg_right hlen hL
    have e : (h-l)*L=Γ*(h-l)*(Real.exp (u+1)-1) := by dsimp [L];ring
    rw [e] at hle
    linarith only [hle,hδL,hδ.le]
  change 1-u*((n:ℝ)*r)+(n:ℝ)*(C+Γ*(h-l)*(Real.exp (u+1)-1))≤1-(n:ℝ)
  rw [show u*((n:ℝ)*r)=(n:ℝ)*(C+2) by rw [←he];ring]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0:ℝ)≤n)]

private theorem r102_marked_phase_window_event_meas {n : ℕ} (l h B : ℝ) :
    MeasurableSet {p : History n | B<(Jumps (Ioc l h) p:ℝ)} :=
  measurableSet_lt measurable_const ((measurable_of_countable (fun j : ℕ=>(j:ℝ))).comp
    (jumps_meas measurableSet_Ioc))

private theorem r102_marked_phase_tapes_valid {Γ β a : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (g : Sample n) : ∀ᵐ p ∂clonePanelMarked Γ β a K g,valid β 0 p.count p.tape :=
  ae_mono (clone_panel_marked_domination hg hb a K g) <|
    Measure.ae_smul_measure (original_valid_tapes_ae (energy g) Γ β) _

theorem r102_marked_phase_pair_mean_bound {Γ β a : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (g : Sample n) (s t : ℝ) :
    |r102MarkedPhasePairMean Γ β a K g s t|≤1 := by
  have := clone_panel_marked_probability hg hb a K g
  rw [←Real.norm_eq_abs]
  change ‖∫ p,Q p s t ∂clonePanelMarked Γ β a K g‖≤1
  have h := norm_integral_le_of_norm_le_const (μ:=clonePanelMarked Γ β a K g) (f:=fun p=>Q p s t)
    (ae_of_all _ (fun p=>by simpa only [Real.norm_eq_abs] using Q_cap p s t))
  simpa only [probReal_univ,mul_one] using h

private theorem r102_marked_phase_pair_mean_symmetric {Γ β a : ℝ} {n : ℕ}
    (K : Kern) (g : Sample n) (s t : ℝ) :
    r102MarkedPhasePairMean Γ β a K g s t = r102MarkedPhasePairMean Γ β a K g t s := by
  apply integral_congr_ae
  exact ae_of_all _ (fun p=>original_overlap_comm (spinPath p s) (spinPath p t))

/-- At fixed actual bounded mark and correction, any two nearby pin
pairs obey a uniform annealed-ready modulus. The exponent is the
literal true path bound for the original single-sample Gibbs law. -/
theorem r102_marked_phase_actual_two_time_modulus {Γ β a r : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (hr : 0<r) :
    ∃ δ>0,∀ {n : ℕ}, 0<n → ∀ (g : Sample n) {s t u v : ℝ},
      s∈Icc (0:ℝ) β → t∈Icc (0:ℝ) β → u∈Icc (0:ℝ) β → v∈Icc (0:ℝ) β →
        |s-u|≤δ → |t-v|≤δ →
      |r102MarkedPhasePairMean Γ β a K g s t-r102MarkedPhasePairMean Γ β a K g u v| ≤
        4*r+4*Real.exp (1-(n:ℝ)) := by
  obtain ⟨δ,hδ,hwin⟩ := r102_marked_phase_window_tail (a:=a) hg hb K hr
  refine ⟨δ,hδ,?_⟩
  intro n hn g s t u v hs ht hu hv hl hr'
  let μ := clonePanelMarked Γ β a K g
  have hp : IsProbabilityMeasure μ := clone_panel_marked_probability hg hb a K g
  let A := {p : History n | (n:ℝ)*r<(Jumps (Ioc (min s u) (max s u)) p:ℝ)}
  let B := {p : History n | (n:ℝ)*r<(Jumps (Ioc (min t v) (max t v)) p:ℝ)}
  have hA : MeasurableSet A := r102_marked_phase_window_event_meas _ _ _
  have hB : MeasurableSet B := r102_marked_phase_window_event_meas _ _ _
  have hab (x y : ℝ) : max x y-min x y=|x-y| := by rw [max_sub_min_eq_abs,abs_sub_comm]
  have ma : μ.real A≤Real.exp (1-(n:ℝ)) :=
    hwin g (le_min hs.1 hu.1) (le_trans (min_le_left _ _) (le_max_left _ _))
      (max_le hs.2 hu.2) ((hab _ _).symm ▸ hl)
  have mb : μ.real B≤Real.exp (1-(n:ℝ)) :=
    hwin g (le_min ht.1 hv.1) (le_trans (min_le_left _ _) (le_max_left _ _))
      (max_le ht.2 hv.2) ((hab _ _).symm ▸ hr')
  have ab : μ.real (A∪B)≤μ.real A+μ.real B := by
    rw [Measure.real,Measure.real,Measure.real,← ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by finiteness) (measure_union_le _ _)
  have he : ∀ᵐ p ∂μ, |Q p s t-Q p u v|≤4*r+(A∪B).indicator (fun _=>2) p := by
    filter_upwards [r102_marked_phase_tapes_valid hg hb K g] with p hp
    by_cases ha : p∈A∪B
    · rw [indicator_of_mem ha]
      have e := (abs_sub (Q p s t) (Q p u v)).trans (add_le_add (Q_cap p s t) (Q_cap p u v))
      linarith
    · rw [indicator_of_notMem ha,add_zero]
      have ja : (Jumps (Ioc (min s u) (max s u)) p:ℝ)≤(n:ℝ)*r :=
        le_of_not_gt (fun hp=>ha (Or.inl hp))
      have jb : (Jumps (Ioc (min t v) (max t v)) p:ℝ)≤(n:ℝ)*r :=
        le_of_not_gt (fun hp=>ha (Or.inr hp))
      have e := original_pin_pair_le
        (show s∈Icc (min s u) (max s u) from ⟨min_le_left _ _,le_max_left _ _⟩)
        (show u∈Icc (min s u) (max s u) from ⟨min_le_right _ _,le_max_right _ _⟩)
        (show t∈Icc (min t v) (max t v) from ⟨min_le_left _ _,le_max_left _ _⟩)
        (show v∈Icc (min t v) (max t v) from ⟨min_le_right _ _,le_max_right _ _⟩)
        p p hp hp
      have j (jumps : ℝ) (hj : jumps≤(n:ℝ)*r) : 2*jumps/n≤2*r := by
        apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
        linarith only [mul_le_mul_of_nonneg_left hj (by norm_num:(0:ℝ)≤2)]
      exact e.trans ((add_le_add (j _ ja) (j _ jb)).trans_eq (by ring))
  have hi (x y : ℝ) : Integrable (fun p:History n=>Q p x y) μ :=
    Integrable.of_bound (Q_meas n x y).aestronglyMeasurable 1
      (ae_of_all _ (fun p=>by rw [Real.norm_eq_abs]; exact Q_cap p x y))
  have hcon : Integrable (fun p:History n=>4*r+(A∪B).indicator (fun _=>2) p) μ :=
    (integrable_const _).add ((integrable_const _).indicator (hA.union hB))
  have ix : (∫ p,4*r+(A∪B).indicator (fun _=>2) p ∂μ)=4*r+2*μ.real (A∪B) := by
    rw [integral_add (f:=fun _=>4*r) (g:=(A∪B).indicator (fun _=>2))
      (integrable_const _) ((integrable_const _).indicator (hA.union hB)),
      integral_const,probReal_univ,one_smul,integral_indicator_const _ (hA.union hB),
      smul_eq_mul,mul_comm (μ.real (A∪B))]
  change |(∫ p,Q p s t ∂μ)-(∫ p,Q p u v ∂μ)|≤_
  rw [← integral_sub (hi _ _) (hi _ _),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hcon (he.mono (fun p h=>by rwa [Real.norm_eq_abs]))).trans ?_
  rw [ix]
  linarith only [ab,ma,mb]

#print axioms SK.r102_actual_marked_is_physical_panel
#print axioms SK.r102_marked_phase_window_tail
#print axioms SK.r102_marked_phase_actual_two_time_modulus
end SK

