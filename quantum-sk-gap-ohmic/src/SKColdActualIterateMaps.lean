module
public import SKColdFreeTelegraph
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- The literal path closing event on the centered physical period. -/
def physicalLoopEvent (β : ℝ) : Set PathP :=
  {y | bitP y (-β/2)=bitP y (β/2)}

theorem physicalLoopEvent_meas (β : ℝ) : MeasurableSet (physicalLoopEvent β) :=
  measurableSet_eq_fun (bitMeas (-β/2)) (bitMeas (β/2))

def physicalLoopPrior (μ : Measure PathP) (β : ℝ) : Measure PathP :=
  (μ (physicalLoopEvent β))⁻¹ • μ.restrict (physicalLoopEvent β)

theorem physicalLoopEvent_ne_zero {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) :
    μ (physicalLoopEvent β)≠0 := by
  have ht : 0<β/2 := half_pos hβ
  have hsub : pinnedP (β/2) false false ⊆ physicalLoopEvent β := by
    intro y hy
    have heq : -(β/2) = -β/2 := by ring
    have h₁ : bitP y (-(β/2))=false := hy.1
    have h₂ : bitP y (β/2)=false := hy.2
    change bitP y (-β/2)=bitP y (β/2)
    rw [←heq,h₁,h₂]
  intro hs
  have hz : μ (pinnedP (β/2) false false)=0 :=
    le_antisymm ((measure_mono hsub).trans_eq hs) zero_le
  exact (pinPositive prior hΓ ht false false).ne' (by rw [measureReal_def,hz,ENNReal.toReal_zero])

theorem physicalLoopPrior_probability {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) :
    IsProbabilityMeasure (physicalLoopPrior μ β) := by
  constructor
  rw [physicalLoopPrior,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel (physicalLoopEvent_ne_zero prior hΓ hβ) (measure_ne_top μ _)]

/-- The two point response is bounded directly by normalization, independently
of ferromagnetic positivity. This allows the fixed-depth clipped DCT to use
just boundedness, not extra positivity assumptions about lower-iteration
intermediate kernels. -/
theorem freePairResponse_abs_le_one {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T s t : ℝ) {K : ℝ → ℝ} {B : ℝ}
    (hK : Measurable K) (hB : ∀ u, |K u|≤B) :
    |freeResponse μ T K (fun y => signP y s*signP y t)|≤1 := by
  have hZ := freeWeight_pos (μ:=μ) hK hB T
  unfold freeResponse ratioP
  rw [abs_div,abs_of_pos hZ]
  apply (div_le_one hZ).mpr
  rw [←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (freeWeight_int hK hB T)
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,mul_one,mul_one]
    unfold freeWeight
    rw [abs_of_nonneg (Real.exp_pos _).le]


theorem freePairResponse_meas {μ : Measure PathP} [IsProbabilityMeasure μ] (T s : ℝ) {K : ℝ → ℝ}
    (hK : Measurable K) :
    Measurable (fun t : ℝ => freeResponse μ T K (fun y => signP y s*signP y t)) := by
  have hW := Real.measurable_exp.comp (freeAction_meas hK T)
  have h1 : Measurable (fun p : ℝ×PathP => signP p.2 p.1) :=
    (signJointP proofGridP).comp (measurable_snd.prodMk measurable_fst)
  have h2 : Measurable (fun p : ℝ×PathP => freeWeight T K p.2 *
      (signP p.2 s*signP p.2 p.1)) :=
    (hW.comp measurable_snd).mul (((signCoordP s).comp measurable_snd).mul h1)
  have hu : StronglyMeasurable (Function.uncurry
      (fun t : ℝ => fun y : PathP => freeWeight T K y*(signP y s*signP y t))) :=
    h2.stronglyMeasurable
  exact (hu.integral_prod_right (ν:=μ)).measurable.div_const _

def centeredPhysicalLag (β s : ℝ) : ℝ :=
  s-β*(⌊s/β+1/2⌋:ℤ)

theorem centeredPhysicalLag_meas (β : ℝ) : Measurable (centeredPhysicalLag β) := by
  unfold centeredPhysicalLag
  exact measurable_id.sub ((Measurable.of_discrete.comp
    (Int.measurable_floor.comp ((measurable_id.div_const β).add_const (1/2:ℝ)))).const_mul β)

theorem centeredPhysicalLag_eq {β s : ℝ} (hβ : 0<β) (hs : |s|<β/2) :
    centeredPhysicalLag β s=s := by
  have hLo : -(β/2)<s := (abs_lt.mp hs).1
  have hHi : s<β/2 := (abs_lt.mp hs).2
  have hl : -(1/2:ℝ)<s/β := (lt_div_iff₀ hβ).mpr (by linarith)
  have hr : s/β<1/2 := (div_lt_iff₀ hβ).mpr (by linarith)
  have hf : ⌊s/β+1/2⌋=0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  unfold centeredPhysicalLag
  rw [hf,Int.cast_zero,mul_zero,sub_zero]

/-- Input kernels of the physical zero-field iteration, with the elementary
covariance bound and actual joint-path measurability built in. -/
abbrev ColdIterBath := {K : ℝ → ℝ // Measurable K ∧ ∀ t, |K t|≤1}

def iterZeroBath : ColdIterBath := ⟨fun _ => 0,measurable_const,by simp⟩

def physicalCircleUpdate {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (K : ColdIterBath) : ColdIterBath := by
  let _ : IsProbabilityMeasure (physicalLoopPrior μ β) := physicalLoopPrior_probability prior hΓ hβ
  refine ⟨fun s => freeResponse (physicalLoopPrior μ β) (β/2) K.val
      (fun y => signP y 0*signP y (centeredPhysicalLag β s)),?_⟩
  exact ⟨(freePairResponse_meas (β/2) 0 K.property.1).comp (centeredPhysicalLag_meas β),
    fun s => freePairResponse_abs_le_one (β/2) 0 (centeredPhysicalLag β s)
      K.property.1 K.property.2⟩

def physicalCircleIter {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) : ℕ → ColdIterBath
  | 0 => iterZeroBath
  | j+1 => physicalCircleUpdate prior hΓ hβ (physicalCircleIter prior hΓ hβ j)

/-- Terms outside windows containing both marks are represented by -1,
the actual trivial covariance lower bound. Thus the countable supremum
is exactly the cofinal physical free-window exhaustion and remains
measurable without requesting an invalid small-window crop. -/
def containedFreeWindowResponse (μ : Measure PathP) (K : ColdIterBath)
    (T : ℕ) (t : ℝ) : ℝ :=
  if |t|<(T:ℝ) then freeResponse μ (T:ℝ) K.val (fun y => signP y 0*signP y t) else -1

theorem containedFreeWindowResponse_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    (K : ColdIterBath) (T : ℕ) :
    Measurable (containedFreeWindowResponse μ K T) :=
  Measurable.ite (measurableSet_lt (by fun_prop : Measurable (fun t : ℝ => |t|)) measurable_const)
    (freePairResponse_meas (T:ℝ) 0 K.property.1) measurable_const

theorem containedFreeWindowResponse_abs {μ : Measure PathP} [IsProbabilityMeasure μ]
    (K : ColdIterBath) (T : ℕ) (t : ℝ) : |containedFreeWindowResponse μ K T t|≤1 := by
  unfold containedFreeWindowResponse
  split
  · exact freePairResponse_abs_le_one _ _ _ K.property.1 K.property.2
  · norm_num

def physicalFreeLineUpdate (μ : Measure PathP) [IsProbabilityMeasure μ]
    (K : ColdIterBath) : ColdIterBath := by
  let F := containedFreeWindowResponse μ K
  have hF (T : ℕ) (t : ℝ) : |F T t|≤1 := containedFreeWindowResponse_abs K T t
  refine ⟨fun t => ⨆ T : ℕ,F T t, Measurable.iSup (containedFreeWindowResponse_meas K),?_⟩
  intro t
  rw [abs_le]
  have hu : BddAbove (range fun T : ℕ => F T t) := by
    refine ⟨1,?_⟩
    intro x hx
    obtain ⟨T,hT⟩ := hx
    rw [←hT]
    exact (abs_le.mp (hF T t)).2
  exact ⟨(abs_le.mp (hF 0 t)).1.trans (le_ciSup hu 0), ciSup_le fun T => (abs_le.mp (hF T t)).2⟩

def physicalFreeLineIter (μ : Measure PathP) [IsProbabilityMeasure μ] : ℕ → ColdIterBath
  | 0 => iterZeroBath
  | j+1 => physicalFreeLineUpdate μ (physicalFreeLineIter μ j)

end SKCold
end

#print axioms SKCold.physicalLoopPrior_probability
#print axioms SKCold.physicalCircleIter
#print axioms SKCold.physicalFreeLineIter
