module

public import FrozenWarmSup
public import Pass5Ceiling
public import Paper3.Ties

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper Paper3.Lap

def sourceSign (w : Paper3.Loop) (t : ℝ) : ℝ := Paper3.Thermo.pm (Paper3.value w t)

theorem sourceSign_meas (t : ℝ) : Measurable (fun w=>sourceSign w t) :=
  (((measurable_of_countable Paper3.Thermo.pm).comp Paper3.measurable_value).comp (f := fun w : Paper3.Loop => (w, t))
    (measurable_id.prodMk measurable_const))

theorem balance_difference (L : ℝ) (w : Paper3.Loop) :
    balance L w = occ (Icc 0 L) true w - occ (Icc 0 L) false w := by
  unfold balance occ
  have hi (b : Bool) : Integrable (fun t=>if Paper3.value w t=b then (1:ℝ) else 0) (clockMeasure L) := by
    apply integrable_bit_general
    · exact Measurable.ite (measurableSet_eq_fun
        (Paper3.measurable_value.comp (f := fun t : ℝ => (w, t)) (measurable_const.prodMk measurable_id)) measurable_const)
          measurable_const measurable_const
    · intro t; split <;> norm_num
  change (∫ t, Paper3.Thermo.pm (Paper3.value w t) ∂clockMeasure L) =
    (∫ t, (if Paper3.value w t=true then (1:ℝ) else 0) ∂clockMeasure L) -
    (∫ t, (if Paper3.value w t=false then (1:ℝ) else 0) ∂clockMeasure L)
  rw [← integral_sub (hi true) (hi false)]
  congr 1
  funext t
  cases Paper3.value w t <;> norm_num [Paper3.Thermo.pm]

theorem majority_sign_agrees (L : ℝ) (w : Paper3.Loop) (h : balance L w ≠ 0) (t : ℝ) :
    alignedSign L w t=sourceSign (shape L w) t := by
  have hd := balance_difference L w
  rcases (ne_iff_lt_or_gt.mp h) with hn|hp
  · have hle : ¬ occ (Icc 0 L) false w ≤ occ (Icc 0 L) true w := by linarith
    have hs : orient L w = false := by simp [orient,h,not_lt.mpr hn.le]
    rw [shape,if_neg (by simp [hs])]
    unfold sourceSign
    rw [flip_value]
    unfold alignedSign mbit minoritySign
    rw [if_neg hle]
    cases Paper3.value w t <;> norm_num [Paper3.Thermo.pm]
  · have hle : occ (Icc 0 L) false w ≤ occ (Icc 0 L) true w := by linarith
    have hs : orient L w = true := by simp [orient,h,hp]
    rw [shape,if_pos hs]
    unfold sourceSign alignedSign mbit minoritySign
    rw [if_pos hle]
    cases Paper3.value w t <;> norm_num [Paper3.Thermo.pm]

theorem shape_idem (L : ℝ) (w : Paper3.Loop) : shape L (shape L w)=shape L w := by
  change (if orient L (shape L w)=true then shape L w else Paper3.Cut.reflect (shape L w)) = _
  rw [if_pos (shape_positive L w).1]

theorem shape_fixed_ae (L Γ : ℝ) : ∀ᵐ w ∂shapeProb L Γ, shape L w=w := by
  have hp : ∀ᵐ w ∂shapeLaw L Γ, shape L w=w := by
    unfold shapeLaw
    exact (MeasureTheory.ae_map_iff (p:=fun w=>shape L w=w) (shape_meas L).aemeasurable
      (measurableSet_eq_fun (shape_meas L) measurable_id)).mpr (Eventually.of_forall (shape_idem L))
  exact Measure.ae_smul_measure hp _

theorem shape_score_pullback {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    {h : Paper3.Loop → ℝ} (hd : Density (shapeProb L Γ) h) :
    ∃ f : LoopDensity L Γ,
      (∫ w,moving w ∂changeLaw (shapeProb L Γ) h)=actProb f.law ∧
      (∀ z : ℝ×ℝ, corr (changeLaw (shapeProb L Γ) h) z = corr f.law z) ∧
      (∀ t, (∫ w,sourceSign w t ∂changeLaw (shapeProb L Γ) h) =
             ∫ w,alignedSign L w t ∂f.law) ∧
      logEntropy (Paper3.bare L Γ) f.val =
        entropy (shapeProb L Γ) h - Real.log ((shapeLaw L Γ).real univ) := by
  obtain ⟨f,hx,he⟩ := pass5_density_pullback hL.le hΓ hd
  refine ⟨f,?_,?_,?_,he⟩
  · simpa [actProb,pass5_moving] using (hx moving moving_B.meas (pass5_moving_shape L))
  · intro z
    exact hx _ (Paper3.Thermo.pair_meas.comp (f := fun w : Paper3.Loop => (w, z)) (measurable_id.prodMk measurable_const))
      (fun w=>pair_shape L w z)
  · intro t
    let G (w : Paper3.Loop) := sourceSign (shape L w) t
    have hG : Measurable G := (sourceSign_meas t).comp (shape_meas L)
    have hI : ∀ w,G (shape L w)=G w := by intro w; simp [G,shape_idem]
    have hs : ∀ᵐ w ∂changeLaw (shapeProb L Γ) h, shape L w=w :=
      (withDensity_absolutelyContinuous _ _).ae_le (shape_fixed_ae L Γ)
    have ht : ∀ᵐ w ∂f.law, balance L w ≠ 0 :=
      (withDensity_absolutelyContinuous _ _).ae_le (MeasureTheory.ae_iff.mpr
        (by simpa only [not_not] using tie_null hL Γ))
    exact (integral_congr_ae (hs.mono (fun w hw=>by simp [G,hw]))).trans
      ((hx G hG hI).trans (integral_congr_ae (ht.mono (fun w hw=>
         (majority_sign_agrees L w hw t).symm))))

def sourceR (L : ℝ) (p : ℕ) (ν : Measure Paper3.Loop) :=
  ∫ t, (∫ w,sourceSign w t ∂ν)^p ∂clockMeasure L

theorem warmFrac_eq {L : ℝ} (p : ℕ) (θ : ℝ) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] :
    warmFrac L p θ ν =
      energyP p L ν-(1-θ)*(∫ t, singlePower ν (alignedSign L) p t ∂clockMeasure L)^2/4 := by
  unfold warmFrac actualFractional
  rw [add_zero]
  have hpair (w : Paper3.Loop) (z : ℝ×ℝ) :
      alignedSign L w z.1*alignedSign L w z.2 = Paper3.Thermo.pair w z := by
    rw [aligned_pair]
    unfold Paper3.Thermo.pair Paper3.Thermo.pm disbit
    cases Paper3.value w z.1 <;> cases Paper3.value w z.2 <;> norm_num
  simp_rw [pairPower,hpair]
  rfl

theorem shape_scores_exact {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (p : ℕ) (θ : ℝ)
    {h : Paper3.Loop → ℝ} (hd : Density (shapeProb L Γ) h) :
    ∃ f : LoopDensity L Γ, let ν := changeLaw (shapeProb L Γ) h
      (∫ w,moving w ∂ν)=actProb f.law ∧
      energyP p L ν = energyP p L f.law ∧
      energyP p L ν-(1-θ)*(sourceR L p ν)^2/4-
        (entropy (shapeProb L Γ) h - Real.log ((shapeLaw L Γ).real univ)) =
      θ*L^2/4+frozenScore L Γ p θ f.law f.val := by
  obtain ⟨f,ha,hC,hS,he⟩ := shape_score_pullback hL hΓ hd
  refine ⟨f,ha,?_,?_⟩
  · unfold energyP
    simp_rw [hC]
  · unfold frozenScore
    have he' : energyP p L (changeLaw (shapeProb L Γ) h) = energyP p L f.law := by
      unfold energyP; simp_rw [hC]
    rw [he',warmFrac_eq,he]
    unfold sourceR singlePower
    simp_rw [hS]
    ring

theorem frozenValues_bddAbove {L Γ θ d e : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hθ : θ≤1)
    (hd : d≤1/2) (p : ℕ) : BddAbove (frozenValues L Γ p θ d e) := by
  refine ⟨L^2/4-θ*L^2/4+Real.log (Real.cosh (L*Γ)),?_⟩
  rintro v ⟨f,hact,hD,rfl⟩
  have h := active_entropy_bound hL.le hΓ (T:=0) le_rfl (Eventually.of_forall f.nonneg)
    f.int f.norm f.ent_int
  simp only [neg_zero,Real.exp_zero,mul_one,zero_mul,add_zero] at h
  have h' : 1+(Real.cosh (L*Γ)-1)=Real.cosh (L*Γ) := by ring
  rw [h'] at h
  have he : energyP p L f.law ≤ L^2/4 := by
    have hw := warmDefect_nonneg hL p f.law (hact.trans hd)
    rw [warmDefect_physical hL p f.law (hact.trans hd)] at hw
    unfold energyP corr
    linarith
  unfold frozenScore
  rw [warmFrac_eq]
  have hh : 0≤(1-θ)*(∫ t, singlePower f.law (alignedSign L) p t ∂clockMeasure L)^2/4 := by positivity
  linarith

/-- The exact normalized shape density score used in the finite-grid proof
    is bounded by the original physical-bare variational supremum. -/
theorem shape_value_le_physical {L Γ θ d e : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hθ : θ≤1) (hd' : d≤1/2) (p : ℕ)
    {h : Paper3.Loop → ℝ} (hd : Density (shapeProb L Γ) h)
    (ha : (∫ w,moving w ∂changeLaw (shapeProb L Γ) h)≤d)
    (hE : L^2-4*energyP p L (changeLaw (shapeProb L Γ) h)≤L^2*e) :
    energyP p L (changeLaw (shapeProb L Γ) h)-(1-θ)*(sourceR L p (changeLaw (shapeProb L Γ) h))^2/4-
      (entropy (shapeProb L Γ) h - Real.log ((shapeLaw L Γ).real univ)) ≤
      θ*L^2/4+sSup (frozenValues L Γ p θ d e) := by
  obtain ⟨f,ha',hA,hS⟩ := shape_scores_exact hL hΓ p θ hd
  rw [ha'] at ha
  have hdef : warmDefect L p f.law≤L^2*e := by
    rw [warmDefect_physical hL p f.law (ha.trans hd')]
    rw [hA] at hE
    unfold energyP corr at hE
    linarith
  have hh := le_csSup (frozenValues_bddAbove (e:=e) hL hΓ hθ hd' p) ⟨f,ha,hdef,rfl⟩
  exact hS.trans_le (add_le_add (le_refl _) hh)

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.shape_value_le_physical
