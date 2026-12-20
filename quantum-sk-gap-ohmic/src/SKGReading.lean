module
public import SKGaussian15
public import Mathlib.Probability.StrongLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section SKGLaw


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

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
theorem g_lln (s : Measurable f) (w : Integrable f μ) :
    ∀ᵐ z ∂iidStream μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (z i))/n)
      atTop (𝓝 (∫ p, f p ∂μ)) := by
  let X := fun (i : ℕ) (z : ℕ → P) => f (z i)
  have u (i : ℕ) : MeasurePreserving (fun z : ℕ → P => z i) (iidStream μ) μ :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ => μ) i⟩
  have t (i) : Measurable (X i) := s.comp (measurable_pi_apply _)
  have v (i) : (iidStream μ).map (X i) = μ.map f := by
    exact (Measure.map_map s (u i).measurable).symm.trans (congrArg (Measure.map f) (u i).map_eq)
  have h : iIndepFun X (iidStream μ) :=
    iIndepFun_infinitePi (X:=fun _ : ℕ => f) (P:=fun _ => μ) (fun i => s)
  have j : Integrable (X 0) (iidStream μ) := ((u 0).integrable_comp w.aestronglyMeasurable).mpr w
  have r := strong_law_ae_real X j (fun _ _ a => h.indepFun a)
    (fun i => ⟨(t _).aemeasurable,(t _).aemeasurable,(v i).trans (v 0).symm⟩)
  rwa [← sampled_integral (u 0) s]

omit [MeasurableSpace P] in
theorem g_draw_bound (u : ∀ p, |f p| ≤ g p) (v : ∀ p, 0 < g p)
    (L : ℕ) (z : Fin L → P) : |drawRatio f g z| ≤ 1 := by
  by_cases l : L = 0
  · subst L
    simp [drawRatio,drawMeanOf]
  have : NeZero L := ⟨l⟩
  rw [drawRatio,abs_div,abs_of_pos (draw_positive v z),div_le_one (draw_positive v z)]
  exact draw_dom u z

theorem g_draw_meas (m : Measurable f) (n : Measurable g) (L : ℕ) :
    Measurable (drawRatio (l:=L) f g) := by
  unfold drawRatio drawMeanOf
  fun_prop

theorem g_draw_limit (m : Measurable f) (n : Measurable g) (i : Integrable f μ)
    (j : Integrable g μ) (u : ∀ p, |f p| ≤ g p) (v : ∀ p, 0 < g p)
    (z : 0 < ∫ p, g p ∂μ) :
    Tendsto (fun L => ∫ y, drawRatio f g y ∂iidPaths μ L)
      atTop (𝓝 ((∫ p, f p ∂μ)/(∫ p, g p ∂μ))) := by
  have t (L : ℕ) : MeasurePreserving (fun y : ℕ → P => fun k : Fin L => y k)
      (iidStream μ) (iidPaths μ L) :=
    ⟨measurable_pi_lambda _ fun _ => measurable_pi_apply _, head_projection _ L⟩
  simp_rw [← fun L => sampled_integral (t L) (g_draw_meas m n L)]
  let c := (∫ p, f p ∂μ)/(∫ p, g p ∂μ)
  have l : c = ∫ _ : ℕ → P, c ∂iidStream μ := by simp
  change Tendsto _ _ (𝓝 c)
  conv_rhs => rw [l]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun L => ((g_draw_meas m n L).comp (t L).measurable).aestronglyMeasurable) (integrable_const _)
    (fun L => .of_forall fun _ => by rw [Real.norm_eq_abs];exact g_draw_bound u v _ _) ?_
  filter_upwards [g_lln m i,g_lln n j] with y a b
  apply (a.div b z.ne').congr
  intro L
  simp only [Pi.div_apply]
  rw [drawRatio,drawMeanOf,drawMeanOf,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
end SKGLaw

section SKGRead


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 230000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
def gRead (U t : Fin L → ℝ) := drawRatio
  (fun i => Real.exp (t i) * U i) (fun i => Real.exp (t i)) (id : Fin L → Fin L)

theorem g_read_cap {U : Fin L → ℝ} (b : ∀ i, |U i| ≤ 1) (t : Fin L → ℝ) : |gRead U t| ≤ 1 :=
  g_draw_bound (f:=fun i => Real.exp (t i)*U i) (g:=fun i => Real.exp (t i))
    (fun i => by rw [abs_mul,abs_of_pos (Real.exp_pos _)]; exact mul_le_of_le_one_right (Real.exp_pos _).le (b i))
    (fun _ => Real.exp_pos _) L id

theorem g_read_cont [NeZero L] : Continuous (Function.uncurry (gRead (L:=L))) := by
  unfold Function.uncurry gRead drawRatio drawMeanOf
  refine Continuous.div (by fun_prop) (by fun_prop) (fun z => ?_)
  exact (draw_positive (f:=fun i => Real.exp (z.2 i)) (fun _ => Real.exp_pos _) id).ne'

theorem g_read_meas (L : ℕ) : Measurable (Function.uncurry (gRead (L:=L))) := by
  unfold Function.uncurry gRead drawRatio drawMeanOf
  fun_prop

theorem g_score {I : Type} [Fintype I] (A : I → Fin L → ℝ) (g : I → ℝ) (p : Fin L) :
    gScore (selfHalf A) A 1 (renorm 1) g p = ∑ i, g i*A i p := by
  rw [gScore,selfHalf]
  simp only [Pi.one_apply,renorm,one_pow,one_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem g_read_raw [NeZero L] {I : Type} [Fintype I] (A : I → Fin L → ℝ)
    {U : Fin L → ℝ} (b : ∀ p, |U p| ≤ 1) :
    gramReading (rawGram A,U) = ∫ g, gRead U (fun p => ∑ i, g i*A i p) ∂white I := by
  let e := Fintype.equivFin I
  let B := fun i => A (e.symm i)
  have w : rawGram A = rawGram B := by
    funext p
    unfold rawGram rowDot B
    exact (e.symm.sum_comp (fun i => A i p.1 * A i p.2)).symm
  have k : MeasurePreserving (fun g : I → ℝ => g ∘ e.symm) (white I) (white (Fin (Fintype.card I))) := by
    refine ⟨measurable_pi_lambda _ fun _ => measurable_pi_apply _,?_⟩
    unfold white
    rw [← Measure.infinitePi_eq_pi,← Measure.infinitePi_eq_pi]
    exact @Measure.map_infinitePi_infinitePi_of_inj I (Fin (Fintype.card I)) (fun _ => ℝ) _
      (fun _ => gaussianReal 0 1) _ _ e.symm.injective
  have o : Measurable (fun g : Fin (Fintype.card I) → ℝ => gRead U (fun p => ∑ i, g i*B i p)) := by
    unfold gRead drawRatio drawMeanOf; fun_prop
  rw [w,gram_reading_exact B b,responseAverage]
  simp only [gAvg,g_score,expoE,expoZ,flat_integral]
  refine (sampled_integral k o).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with g
  apply congrArg (gRead U)
  funext p
  exact e.symm.sum_comp (fun i => g i * A i p)

def gLoad (A : Fin n → Fin L → ℝ) (s : Fin L → ℝ) : Fin n ⊕ Fin L → Fin L → ℝ :=
  Sum.elim A (fun j i => if j = i then s i else 0)

theorem g_load_gram (A : Fin n → Fin L → ℝ) (s : Fin L → ℝ) (i j : Fin L) :
    rawGram (gLoad A s) (i,j) = (∑ k, A k i*A k j) + if i=j then s i^2 else 0 := by
  unfold rawGram rowDot gLoad
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,Finset.sum_ite_eq']
  by_cases h : i = j <;> simp [h,sq]

theorem g_load_sum (A : Fin n → Fin L → ℝ) (s : Fin L → ℝ) (g : Fin n ⊕ Fin L → ℝ)
    (i : Fin L) :
    ∑ k, g k*gLoad A s k i = (∑ k, A k i*g (.inl k))+s i*g (.inr i) := by
  rw [Fintype.sum_sum_type]
  simp [gLoad,mul_comm]

def gSignal (A : Fin n → Fin L → ℝ) (s : Fin L → ℝ) (u : GStream × (Fin L → ℝ)) :=
  fun p => (∑ k, A k p*u.1 k.val) + s p*u.2 p

theorem g_load_read [NeZero L] (A : Fin n → Fin L → ℝ) (s : Fin L → ℝ)
    {U : Fin L → ℝ} (b : ∀ p, |U p| ≤ 1) :
    gramReading (rawGram (gLoad A s),U) =
      ∫ g, gRead U (gSignal A s g) ∂gNoise.prod (white (Fin L)) := by
  let f := fun x : (Fin n → ℝ) × (Fin L → ℝ) =>
    gRead U (fun p => (∑ k, A k p*x.1 k)+s p*x.2 p)
  have m : Measurable f := by
    unfold f gRead drawRatio drawMeanOf
    fun_prop
  have h : MeasurePreserving (fun g : GStream => fun i : Fin n => g i) gNoise (white (Fin n)) :=
    ⟨measurable_pi_lambda _ fun _ => measurable_pi_apply _,head_projection _ n⟩
  rw [g_read_raw _ b]
  refine Eq.trans ?_ ((sampled_integral (white_pair (Fin n) (Fin L)) m).trans
    (sampled_integral (h.prod (MeasurePreserving.id _)) m).symm)
  apply integral_congr_ae
  filter_upwards with g
  exact congrArg (gRead U) (funext (g_load_sum A s g))
end SKGRead

section SKGBatch


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
abbrev GRow (d : ℕ) := (Fin d → GramPoint) × (Fin d → History 1)
abbrev GTable (L d : ℕ) := Fin L → GRow d

def gVector (β : ℝ) (x : GRow d) : Kern :=
  ∑ i, (β*timeMean β 0 (x.2 i)) • (x.1 i).1

def gRowVariance (hb : 0 < β) (x : GRow d) :=
  ∑ i, β^2 * inner ℝ ((x.1 i).2 - gramRadius (x.1 i) • probeMark hb 0) (Qblock β (x.2 i))

def gDev (hb : 0 < β) (x : GRow d) := Real.sqrt (gRowVariance hb x)
def gTotal (β : ℝ) (Y : GramPoint → ℝ) (x : GRow d) :=
  ∑ i, Y (x.1 i)*timeMean β 0 (x.2 i)

def gMark (hb : 0 < β) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (x : GRow d) :=
  F (gramPanel hb x.1) * cloneOriginalSiteMoment β l x.2 0

def gGram (hb : 0 < β) (x : GTable L d) : CovPanel L := fun p =>
  inner ℝ (gVector β (x p.1)) (gVector β (x p.2)) +
    if p.1=p.2 then (gDev hb (x p.1))^2 else 0

def gMatrix (v : ℕ → Kern) (β : ℝ) (n : ℕ) (x : GTable L d) (k : Fin n) (p : Fin L) :=
  inner ℝ (v k) (gVector β (x p))

theorem g_gram_limit (hb : 0 < β) (e : GFrame v) (u : StrictMono N) (x : GTable L d) :
    Tendsto (fun n => rawGram (gLoad (gMatrix v β (N n) x) (gDev hb ∘ x))) atTop
      (𝓝 (gGram hb x)) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨i,j⟩
  simp only [g_load_gram,gMatrix,Function.comp_apply,gGram]
  have h := (e (gVector β (x i)) (gVector β (x j))).tendsto_sum_nat.comp u.tendsto_atTop
  simp_rw [Function.comp_def,← Fin.sum_univ_eq_sum_range] at h
  exact h.add_const _

theorem g_signal_identity (v : ℕ → Kern) (β : ℝ) (x : GRow d) (n : ℕ) (g : GStream) :
    (∑ k : Fin n, inner ℝ (v k) (gVector β x)*g k) =
      gTotal β (gEval v β n g) x := by
  simp only [gTotal,gEval,gPart,gVector,gCoeff,inner_sum,real_inner_smul_right,
    Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem g_signal_limit (hb : 0 < β) (x : GTable L d)
    (w : ∀ i j, gConverges v β N ((x i).1 j)) :
    ∀ᵐ z ∂gNoise.prod (white (Fin L)),
      Tendsto (fun n => gSignal (gMatrix v β (N n) x) (gDev hb ∘ x) z) atTop
        (𝓝 (fun i => gTotal β (gField v β N z.1) (x i) + gDev hb (x i)*z.2 i)) := by
  have f : ∀ᵐ g ∂gNoise, ∀ i j, Tendsto (fun n => gEval v β (N n) g ((x i).1 j)) atTop
      (𝓝 (gField v β N g ((x i).1 j))) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => w i j
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae f] with z a
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [gSignal,gMatrix,Function.comp_apply,g_signal_identity,gTotal]
  exact (tendsto_finsetSum _ (fun j _ => (a i j).mul_const _)).add_const _

theorem g_dom {H : ℕ → P → ℝ} {h : P → ℝ}
    (m : ∀ n, Measurable (H n)) (b : ∀ n x, |H n x| ≤ 1)
    (e : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (h x))) :
    Tendsto (fun n => ∫ x, H n x ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (m n).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun x => by rw [Real.norm_eq_abs];exact b n x) e

theorem g_avg_limit [NeZero L] {H : ℕ → P → Fin L → ℝ} {h : P → Fin L → ℝ}
    (m : ∀ n, Measurable (H n))
    (e : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (h x)))
    {U : Fin L → ℝ} (b : ∀ i, |U i| ≤ 1) :
    Tendsto (fun n => ∫ x, gRead U (H n x) ∂μ) atTop (𝓝 (∫ x, gRead U (h x) ∂μ)) := by
  have c : Continuous (gRead U) := g_read_cont.comp (continuous_const.prodMk continuous_id)
  apply g_dom (fun n => c.measurable.comp (m n)) (fun _ _ => g_read_cap b _)
  filter_upwards [e] with x w
  exact (c.tendsto _).comp w

theorem g_signal_meas (A : Fin n → Fin L → ℝ) (s : Fin L → ℝ) : Measurable (gSignal A s) := by
  unfold gSignal
  fun_prop

theorem g_read_limit [NeZero L] (hb : 0 < β) (e : GFrame v) (u : StrictMono N)
    (x : GTable L d) (w : ∀ i j, gConverges v β N ((x i).1 j))
    {U : Fin L → ℝ} (b : ∀ i, |U i| ≤ 1) :
    gramReading (gGram hb x,U) =
      ∫ z, gRead U (fun i => gTotal β (gField v β N z.1) (x i)+gDev hb (x i)*z.2 i)
        ∂gNoise.prod (white (Fin L)) := by
  have h := (gram_continuous (l:=L)).tendsto (gGram hb x,U)
  have z := h.comp ((g_gram_limit hb e u x).prodMk_nhds (tendsto_const_nhds (x:=U)))
  simp only [Function.comp_def,g_load_read _ _ b] at z
  have k := g_avg_limit (fun n => g_signal_meas (gMatrix v β (N n) x) (gDev hb ∘ x))
    (g_signal_limit hb x w) b
  exact tendsto_nhds_unique z k
end SKGBatch

section SKGFeed


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 300000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
def gArray (hb : 0 < β) (x : GTable L d) :=
  gramPanel hb (flattenRows (fun i => (x i).1))
def gData (hb : 0 < β) (l : Fin m → Fin d) (x : GTable L d) :=
  feedData (L:=L) β l (0,gArray hb x) (flattenRows (fun i => (x i).2))

theorem g_array_entry (hb : 0 < β) (x : GTable L d) (i j : Fin L) (a b : Fin d) :
    gArray hb x (finProdFinEquiv (i,a),finProdFinEquiv (j,b)) =
    inner ℝ ((x i).1 a).1 ((x j).1 b).1 • probeMark hb 0 +
    if i=j ∧ a=b then ((x i).1 a).2 - gramRadius ((x i).1 a) • probeMark hb 0 else 0 := by
  simp only [gArray,gramPanel,flat_eval,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    rw [real_inner_self_eq_norm_sq,gramRadius,add_sub_cancel]
  next => rw [add_zero]

theorem g_var_pos (hb : 0 < β) (x : GRow d) (u : ∀ i, admissiblePoint hb (x.1 i)) :
    0 ≤ gRowVariance hb x :=
  Finset.sum_nonneg fun i _ => remainder_variance hb (u i).2.2 _

theorem g_cov (hb : 0 < β) (l : Fin m → Fin d) (x : GTable L d)
    (u : ∀ i a, admissiblePoint hb ((x i).1 a)) :
    dataGram β (gData hb l x) = gGram hb x := by
  funext t
  obtain ⟨i,j⟩ := t
  simp only [dataGram,gData,feedData,flat_eval,g_array_entry,sub_zero,mul_one,inner_add_left,
    real_inner_smul_left,static_unit,mul_add,Finset.sum_add_distrib,gGram]
  congr 1
  · simp only [gVector,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · by_cases h : i=j
    · subst j
      rw [if_pos rfl,gDev,Real.sq_sqrt (g_var_pos hb _ (u i))]
      unfold gRowVariance
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp [Qblock]
      · intro b _ t; simp [Ne.symm t]
      · simp
    · simp [h]

theorem g_test_mark (hb : 0 < β) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (x : GTable L d) (i : Fin L) :
    finiteSiteTest F (dataPanel (gData hb l x) i) = gMark hb l F (x i) := by
  have e (a : MarkedPanel d) : finiteSiteTest F a = F a.1 * a.2.1.val := rfl
  have b := abs_le.mp (clone_original_site_moment_cap β l (0:Fin 1) (x i).2)
  simp only [e,dataPanel,gData,feedData,sub_zero,one_smul,zero_smul,add_zero,gArray,
    gramPanel,flat_eval,Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and,boundBand,
    min_eq_left b.2,max_eq_right b.1,gMark]
  rfl

theorem g_mark_cap (hb : 0 < β) (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ}
    (b : ∀ B, |F B| ≤ 1) (x : GRow d) : |gMark hb l F x| ≤ 1 := by
  rw [gMark,abs_mul]
  exact mul_le_one₀ (b _) (abs_nonneg _) (clone_original_site_moment_cap ..)

def gFeed (hb : 0 < β) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (x : GTable L d) :=
  feedResponse (L:=L) β l F ((0,gArray hb x),flattenRows fun i => (x i).2)

theorem g_feed_eval [NeZero L] (hb : 0 < β) (e : GFrame v) (u : StrictMono N)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1)
    (x : GTable L d) (s : ∀ i j, admissiblePoint hb ((x i).1 j))
    (w : ∀ i j, gConverges v β N ((x i).1 j)) :
    gFeed hb l F x =
      ∫ z, gRead (fun i => gMark hb l F (x i))
        (fun i => gTotal β (gField v β N z.1) (x i)+gDev hb (x i)*z.2 i)
        ∂gNoise.prod (white (Fin L)) := by
  change dataResponse β (finiteSiteTest F) (gData hb l x) = _
  simp only [dataResponse,g_cov hb l x s,g_test_mark]
  exact g_read_limit hb e u x w fun i => g_mark_cap hb l b (x i)

theorem g_feed_tame [NeZero L] (hb : 0 < β) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    Tame (gFeed (L:=L) hb l F) := by
  let r : GTable L d → PanelScale L d × SpinDraw L d := fun x =>
    ((0,gArray hb x),flattenRows fun i => (x i).2)
  have a : Measurable r := by
    unfold r gArray flattenRows
    exact (measurable_const.prodMk ((j_gram_cont hb).measurable.comp (by fun_prop))).prodMk (by fun_prop)
  exact pair_tame (r:=r) (f:=feedResponse (L:=L) β l F) (feed_tame β l F) a
end SKGFeed

-- REPORTS
end SK
end
end
#check SK.g_lln
#print axioms SK.g_lln
#check SK.g_draw_bound
#print axioms SK.g_draw_bound
#check SK.g_draw_meas
#print axioms SK.g_draw_meas
#check SK.g_draw_limit
#print axioms SK.g_draw_limit
#check SK.g_read_cap
#print axioms SK.g_read_cap
#check SK.g_read_cont
#print axioms SK.g_read_cont
#check SK.g_read_meas
#print axioms SK.g_read_meas
#check SK.g_score
#print axioms SK.g_score
#check SK.g_read_raw
#print axioms SK.g_read_raw
#check SK.g_load_gram
#print axioms SK.g_load_gram
#check SK.g_load_sum
#print axioms SK.g_load_sum
#check SK.g_load_read
#print axioms SK.g_load_read
#check SK.g_gram_limit
#print axioms SK.g_gram_limit
#check SK.g_signal_identity
#print axioms SK.g_signal_identity
#check SK.g_signal_limit
#print axioms SK.g_signal_limit
#check SK.g_dom
#print axioms SK.g_dom
#check SK.g_avg_limit
#print axioms SK.g_avg_limit
#check SK.g_signal_meas
#print axioms SK.g_signal_meas
#check SK.g_read_limit
#print axioms SK.g_read_limit
#check SK.g_array_entry
#print axioms SK.g_array_entry
#check SK.g_var_pos
#print axioms SK.g_var_pos
#check SK.g_cov
#print axioms SK.g_cov
#check SK.g_test_mark
#print axioms SK.g_test_mark
#check SK.g_mark_cap
#print axioms SK.g_mark_cap
#check SK.g_feed_eval
#print axioms SK.g_feed_eval
#check SK.g_feed_tame
#print axioms SK.g_feed_tame
