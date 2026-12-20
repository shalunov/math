module

public import SKR102MidpointOscillatorAction

@[expose] public section


noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Micro WardSpectral
open scoped ENNReal Topology RealInnerProductSpace
namespace SK

private def midSignal {n : ℕ} (β : ℝ) (m : ℕ) (x : ℝ→Cube n) (i : Fin n) (s : ℝ) :=
  SK.s (x (β*r102HalfMid m s)) i

private def reflectedSignal {n : ℕ} (β : ℝ) (m : ℕ) (p : History n) (i : Fin n) (s : ℝ) :=
  midSignal β m (fun t=>spinPath p (β-t)) i s

private def actualSignal {n : ℕ} (β : ℝ) (p : History n) (i : Fin n) (s : ℝ) :=
  spin p i (β*s)

private theorem actualSignal_m {n : ℕ} (β : ℝ) (p : History n) (i : Fin n) :
    Measurable (actualSignal β p i) :=
  (spin_joint n i).comp (measurable_const.prodMk (measurable_const.mul measurable_id))

private theorem midSignal_units {n : ℕ} (β : ℝ) (m : ℕ) (x : ℝ→Cube n) (i : Fin n) (s : ℝ) :
    |midSignal β m x i s|≤1 := by unfold midSignal SK.s; split <;> simp

private def halfCalendarForm (β u w : ℝ) (f g : ℝ→ℝ) :=
  r102HalfForm (r102SameHalfOsc β u w) f f + r102HalfForm (r102CrossHalfOsc β u w) f g +
    r102HalfForm (r102CrossHalfOsc β u w) g f + r102HalfForm (r102SameHalfOsc β u w) g g

private def midpointAction {n : ℕ} (β u w : ℝ) (m : ℕ) (p : History n) :=
  ∑ i,halfCalendarForm β u w (midSignal β m (spinPath p) i) (reflectedSignal β m p i)

private theorem actual_probe_as_half_calendar {n : ℕ} (hn : 0<n) {β u w : ℝ}
    (hb : 0<β) (hu : 0<u) (hw : 0<w) (p : History n) :
    r102PhysicalProbeAction β u w p =
      ∑ i,halfCalendarForm β u w (actualSignal β p i) ((actualSignal β p i)∘r102ReflectClock) := by
  have bN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have val (z : ℝ×ℝ) :
      (n:ℝ)*(((β^2/2)*r102ProbeBath β u w (β*z.1-β*z.2))*crossQ β p p z) =
        ∑ i,r102SameHalfOsc β u w z*actualSignal β p i z.1*actualSignal β p i z.2 := by
    unfold r102SameHalfOsc actualSignal crossQ overlap spin
    rw [mul_sub,← mul_assoc,mul_comm (n:ℝ),mul_assoc,mul_div_cancel₀ _ bN,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold r102PhysicalProbeAction
  rw [← MeasureTheory.integral_const_mul]
  simp_rw [val]
  obtain ⟨⟨mD,bD⟩,_⟩ := r102_osc_half_bounds hb hu hw
  have int_i (i : Fin n) :
      Integrable (fun z=>r102SameHalfOsc β u w z*actualSignal β p i z.1*actualSignal β p i z.2) clock2 := by
    apply (integrable_const u).mono' (((mD.mul ((actualSignal_m β p i).comp measurable_fst)).mul
      ((actualSignal_m β p i).comp measurable_snd))).aestronglyMeasurable
    exact Eventually.of_forall fun z=>by
      change ‖r102SameHalfOsc β u w z*actualSignal β p i z.1*actualSignal β p i z.2‖≤u
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (abs_spin ..).le).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (abs_spin ..).le).trans (bD _))
  rw [integral_finsetSum _ (fun i _=>int_i i)]
  apply Finset.sum_congr rfl
  intro i _
  exact r102_single_site_full_half_split hb hu hw (actualSignal_m β p i) (fun _=>(abs_spin ..).le)

private theorem midpointAction_ae_limit {n : ℕ} (hn : 0<n) {β u w : ℝ}
    (hb : 0<β) (hu : 0<u) (hw : 0<w) (p : History n) :
    Tendsto (fun m=>midpointAction β u w m p) atTop (𝓝 (r102PhysicalProbeAction β u w p)) := by
  rw [actual_probe_as_half_calendar hn hb hu hw]
  unfold midpointAction halfCalendarForm
  refine tendsto_finsetSum _ fun i _=>?_
  obtain ⟨⟨mD,bD⟩,⟨mW,bW⟩⟩ := r102_osc_half_bounds hb hu hw
  let f := fun m=>midSignal β m (spinPath p) i
  let g := fun m=>reflectedSignal β m p i
  have mf (m : ℕ) : Measurable (f m) := r102_halfMid_feature_meas β m (spinPath p) i
  have mg (m : ℕ) : Measurable (g m) := r102_halfMid_feature_meas β m (fun t=>spinPath p (β-t)) i
  have bf (m : ℕ) (s : ℝ) : |f m s|≤1 := midSignal_units β m (spinPath p) i s
  have bg (m : ℕ) (s : ℝ) : |g m s|≤1 := midSignal_units β m (fun t=>spinPath p (β-t)) i s
  have hf : ∀ᵐ s ∂r102HalfClock,Tendsto (fun m=>f m s) atTop (𝓝 (actualSignal β p i s)) := by
    filter_upwards [r102_halfMid_actual_path_aelimit hb p] with s hs
    apply tendsto_const_nhds.congr'
    exact hs.1.mono fun m e=>congrArg (fun x=>SK.s x i) e.symm
  have hg : ∀ᵐ s ∂r102HalfClock,Tendsto (fun m=>g m s) atTop (𝓝 ((actualSignal β p i∘r102ReflectClock) s)) := by
    filter_upwards [r102_halfMid_actual_path_aelimit hb p] with s hs
    apply tendsto_const_nhds.congr'
    have E : β*(1-s)=β-β*s := by ring
    exact hs.2.mono fun m e=>by
      change SK.s (spinPath p (β*r102ReflectClock s)) i=SK.s (spinPath p (β-β*r102HalfMid m s)) i
      simpa only [r102ReflectClock,E] using congrArg (fun x=>SK.s x i) e.symm
  exact (((r102_halfForm_limit mD bD mf mf bf bf hf hf).add
    (r102_halfForm_limit mW bW mf mg bf bg hf hg)).add
    (r102_halfForm_limit mW bW mg mf bg bf hg hf)).add
    (r102_halfForm_limit mD bD mg mg bg bg hg hg)

private theorem midpointAction_bound {n : ℕ} {β u w : ℝ} (hb : 0<β) (hu : 0<u) (hw : 0<w)
    (m : ℕ) (p : History n) : |midpointAction β u w m p|≤(n:ℝ)*(4*u) := by
  obtain ⟨⟨mD,bD⟩,⟨mW,bW⟩⟩ := r102_osc_half_bounds hb hu hw
  unfold midpointAction
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs : (∑ _ : Fin n,4*u)=(n:ℝ)*(4*u) := by simp [nsmul_eq_mul]
  rw [← hs]
  apply Finset.sum_le_sum
  intro i _
  let f := midSignal β m (spinPath p) i
  let g := reflectedSignal β m p i
  have mf : Measurable f := r102_halfMid_feature_meas β m (spinPath p) i
  have mg : Measurable g := r102_halfMid_feature_meas β m (fun t=>spinPath p (β-t)) i
  have bf (s : ℝ) : |f s|≤1 := midSignal_units β m (spinPath p) i s
  have bg (s : ℝ) : |g s|≤1 := midSignal_units β m (fun t=>spinPath p (β-t)) i s
  have h1 := r102_halfForm_bound hu.le mD bD mf mf bf bf
  have h2 := r102_halfForm_bound hu.le mW bW mf mg bf bg
  have h3 := r102_halfForm_bound hu.le mW bW mg mf bg bf
  have h4 := r102_halfForm_bound hu.le mD bD mg mg bg bg
  change |halfCalendarForm β u w f g|≤_
  unfold halfCalendarForm
  exact (abs_add_le _ _).trans (by
    linarith only [h1,h2,h3,h4,abs_add_le (r102HalfForm (r102SameHalfOsc β u w) f f+
      r102HalfForm (r102CrossHalfOsc β u w) f g) (r102HalfForm (r102CrossHalfOsc β u w) g f),
      abs_add_le (r102HalfForm (r102SameHalfOsc β u w) f f) (r102HalfForm (r102CrossHalfOsc β u w) f g)])

private theorem midpointAction_meas {n : ℕ} {β u w : ℝ} (hb : 0<β) (hu : 0<u) (hw : 0<w)
    (m : ℕ) : Measurable (midpointAction (n:=n) β u w m) := by
  obtain ⟨⟨mD,_⟩,⟨mW,_⟩⟩ := r102_osc_half_bounds hb hu hw
  have midM : Measurable (r102HalfMid m) :=
    ((((r102_round_meas m).comp (measurable_const.mul measurable_id)).sub measurable_const).div_const _)
  have ms (i : Fin n) : Measurable (fun z : History n×ℝ=>midSignal β m (spinPath z.1) i z.2) :=
    (spin_joint n i).comp (measurable_fst.prodMk
      (measurable_const.mul (midM.comp measurable_snd)))
  have mr (i : Fin n) : Measurable (fun z : History n×ℝ=>reflectedSignal β m z.1 i z.2) :=
    (spin_joint n i).comp (measurable_fst.prodMk
      (measurable_const.sub (measurable_const.mul (midM.comp measurable_snd))))
  have pair {f g : History n→ℝ→ℝ} {L : (ℝ×ℝ)→ℝ} (mL : Measurable L)
      (mf : Measurable (Function.uncurry f)) (mg : Measurable (Function.uncurry g)) :
      Measurable (fun p=>r102HalfForm L (f p) (g p)) := by
    unfold r102HalfForm
    exact ((((mL.comp measurable_snd).mul (mf.comp (measurable_fst.prodMk measurable_snd.fst))).mul
      (mg.comp (measurable_fst.prodMk measurable_snd.snd))).stronglyMeasurable.integral_prod_right).measurable
  unfold midpointAction halfCalendarForm
  apply Finset.measurable_fun_sum
  intro i _
  let f := fun p : History n=>midSignal β m (spinPath p) i
  let g := fun p : History n=>reflectedSignal β m p i
  have hmF : Measurable (Function.uncurry f) := ms i
  have hmG : Measurable (Function.uncurry g) := mr i
  exact (((pair mD hmF hmF).add (pair mW hmF hmG)).add
    (pair mW hmG hmF)).add (pair mD hmG hmG)

private def halfSelf {n : ℕ} (β u w : ℝ) (m : ℕ) (x : ℝ→Cube n) :=
  ∑ i,r102HalfForm (r102SameHalfOsc β u w) (midSignal β m x i) (midSignal β m x i)

private def halfFeature {n : ℕ} (β u w : ℝ) (m : ℕ) (j : Fin n ⊕ Fin n) (x : ℝ→Cube n) :=
  match j with
  | .inl i => Real.sqrt (2*(u/(1+Real.exp (-β*w))))*r102HalfMinus β w (midSignal β m x i)
  | .inr i => Real.sqrt (2*(u/(1+Real.exp (-β*w)))*Real.exp (-β*w))*r102HalfPlus β w (midSignal β m x i)

private theorem mid_dep_AE {n : ℕ} {β : ℝ} {m : ℕ} {x y : ℝ→Cube n}
    (h : ∀ t∈r102HalfMidPins β m,x t=y t) (i : Fin n) :
    midSignal β m x i =ᵐ[r102HalfClock] midSignal β m y i := by
  filter_upwards [r102_halfMem] with s hs
  obtain ⟨j,hj⟩ := r102_halfMid_eq_pin m hs
  have hP : β*r102HalfMidPin m j∈r102HalfMidPins β m :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  simp only [midSignal,hj,h _ hP]

private theorem halfSelf_dep {n : ℕ} (β u w : ℝ) (m : ℕ) :
    DependsAt (r102HalfMidPins β m) (halfSelf (n:=n) β u w m) := by
  intro x y eq
  unfold halfSelf
  apply Finset.sum_congr rfl
  intro i _
  unfold r102HalfForm
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mid_dep_AE eq i),
    Measure.quasiMeasurePreserving_snd.ae (mid_dep_AE eq i)] with a e f
  rw [e,f]

private theorem halfFeature_dep {n : ℕ} (β u w : ℝ) (m : ℕ) (j : Fin n⊕Fin n) :
    DependsAt (r102HalfMidPins β m) (halfFeature β u w m j) := by
  intro x y e
  cases j with
  | inl i =>
    have h : r102HalfMinus β w (midSignal β m x i)=r102HalfMinus β w (midSignal β m y i) :=
      integral_congr_ae ((mid_dep_AE e i).mono fun s eq=>congrArg (Real.exp (-β*s*w) * ·) eq)
    exact congrArg (Real.sqrt (2*(u/(1+Real.exp (-β*w)))) * ·) h
  | inr i =>
    have h : r102HalfPlus β w (midSignal β m x i)=r102HalfPlus β w (midSignal β m y i) :=
      integral_congr_ae ((mid_dep_AE e i).mono fun s eq=>congrArg (Real.exp (β*s*w) * ·) eq)
    exact congrArg (Real.sqrt (2*(u/(1+Real.exp (-β*w)))*Real.exp (-β*w)) * ·) h

private theorem midpointAction_finite_split {n : ℕ} {β u w : ℝ}
    (hb : 0<β) (hu : 0<u) (hw : 0<w) (m : ℕ) (p : History n) :
    midpointAction β u w m p = halfSelf β u w m (spinPath p)+
      halfSelf β u w m (fun t=>spinPath p (β-t))+
      ∑ j : Fin n⊕Fin n,reflectedPair β (halfFeature β u w m j) p := by
  unfold midpointAction halfCalendarForm halfSelf
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let f := midSignal β m (spinPath p) i
  let g := reflectedSignal β m p i
  have mf : Measurable f := r102_halfMid_feature_meas β m (spinPath p) i
  have mg : Measurable g := r102_halfMid_feature_meas β m (fun t=>spinPath p (β-t)) i
  have bf (s : ℝ) : |f s|≤1 := midSignal_units β m (spinPath p) i s
  have bg (s : ℝ) : |g s|≤1 := midSignal_units β m (fun t=>spinPath p (β-t)) i s
  have c₁ := r102_crossHalf_factor hb hu hw mf mg bf bg
  have c₂ := r102_crossHalf_factor hb hu hw mg mf bg bf
  change r102HalfForm _ f f+r102HalfForm _ f g+r102HalfForm _ g f+r102HalfForm _ g g =
    r102HalfForm _ f f+r102HalfForm _ g g+
      (reflectedPair β (halfFeature β u w m (Sum.inl i : Fin n⊕Fin n)) p+
        reflectedPair β (halfFeature β u w m (Sum.inr i : Fin n⊕Fin n)) p)
  let c := u/(1+Real.exp (-β*w))
  have hc : 0≤c := div_nonneg hu.le (by positivity)
  have hc₂ : 0≤2*c := mul_nonneg (by norm_num) hc
  have rank (a b z : ℝ) (ha : 0≤a) : (Real.sqrt a*b)*(Real.sqrt a*z)=a*(b*z) := by
    calc
      _ = (Real.sqrt a*Real.sqrt a)*(b*z) := by ring
      _ = _ := by rw [Real.mul_self_sqrt ha]
  have e₁ : reflectedPair β (halfFeature β u w m (Sum.inl i : Fin n⊕Fin n)) p =
      (2*c)*(r102HalfMinus β w f*r102HalfMinus β w g) :=
    rank (2*c) _ _ hc₂
  have e₂ : reflectedPair β (halfFeature β u w m (Sum.inr i : Fin n⊕Fin n)) p =
      (2*c*Real.exp (-β*w))*(r102HalfPlus β w f*r102HalfPlus β w g) :=
    rank (2*c*Real.exp (-β*w)) _ _ (mul_nonneg hc₂ (Real.exp_pos _).le)
  rw [c₁,c₂,e₁,e₂]
  unfold c
  ring

/-- Original finite, one-copy, calibrated positive-oscillator reflection
square for every bounded first-half cylinder (every finite disorder
sample). The fixed-n paired midpoint converges on the actual tapes. -/
theorem r102_actual_positive_oscillator_half_square {n : ℕ} (hn : 0<n) {Γ β u w : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) (g : Sample n)
    {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2)) {F : (ℝ→Cube n)→ℝ}
    (hF : DependsAt S F) :
    0≤∫ p,reflectedPair β F p ∂tiltedPathLaw Γ β (u • probeMark hb w) g := by
  classical
  let ν := gibbsLoops (energy g) Γ β
  have : IsProbabilityMeasure ν := gibbs_probability (energy g) hg hb.le
  let W := fun m (p : History n)=>Real.exp (midpointAction β u w m p)
  have tW (m : ℕ) : Tame (W m) :=
    ⟨(midpointAction_meas (n:=n) hb hu hw m).exp,Real.exp ((n:ℝ)*(4*u)),fun p=>by
      change |Real.exp (midpointAction β u w m p)|≤_
      rw [abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
      exact (le_abs_self _).trans (midpointAction_bound hb hu hw m p)⟩
  have sqW (m : ℕ) : CylinderHalfPositive β ν S (W m) := by
    intro T hT
    let U := S∪r102HalfMidPins β m
    have hU : ∀ t∈U,t∈Icc 0 (β/2) := by
      intro t ht
      rcases Finset.mem_union.mp ht with a|b
      · exact hs t a
      · exact r102_halfMidPins_in_half hb m t b
    let f := halfSelf (n:=n) β u w m
    let G := halfFeature (n:=n) β u w m
    have hG (j : Fin n⊕Fin n) : DependsAt U (G j) := fun x y e=>
      halfFeature_dep β u w m j x y (fun t ht=>e t (Finset.mem_union_right _ ht))
    have hQ : DependsAt U (fun x=>Real.exp (f x)*T x) := fun x y e=>by
      change Real.exp (f x)*T x=Real.exp (f y)*T y
      have fxy : f x=f y := halfSelf_dep β u w m x y (fun t ht=>e t (Finset.mem_union_right _ ht))
      rw [fxy,hT x y (fun t ht=>e t (Finset.mem_union_left _ ht))]
    have cross := (r102_half_positive_finite_rank (tame_const (1:ℝ))
      (r102_original_base_half_positive hg hb g hU) Finset.univ G hG).2 _ hQ
    refine cross.trans_eq ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun p=>by
      change (1*Real.exp (∑ j,reflectedPair β (G j) p))*
        reflectedPair β (fun x=>Real.exp (f x)*T x) p = W m p*reflectedPair β T p
      rw [one_mul,show W m p=Real.exp (midpointAction β u w m p) from rfl,midpointAction_finite_split hb hu hw]
      simp only [reflectedPair,Real.exp_add,f,G]
      ring
  have bW (m : ℕ) (p : History n) : |W m p|≤Real.exp ((n:ℝ)*(4*u)) := by
    change |Real.exp (midpointAction β u w m p)|≤_
    rw [abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact (le_abs_self _).trans (midpointAction_bound hb hu hw m p)
  have lim : ∀ᵐ p ∂ν,Tendsto (fun m=>W m p) atTop (𝓝 (Real.exp (localMark β (u • probeMark hb w) p))) :=
    Eventually.of_forall fun p=>by
      rw [← r102_actual_positive_probe_action hb hu hw]
      exact Real.continuous_exp.continuousAt.tendsto.comp (midpointAction_ae_limit hn hb hu hw p)
  exact r102_original_marked_reflection_of_calendar_limit hg hb (u • probeMark hb w) g hF W tW sqW bW lim

#print axioms SK.r102_actual_positive_oscillator_half_square
end SK
