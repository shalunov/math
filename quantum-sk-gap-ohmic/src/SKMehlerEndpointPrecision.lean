module

public import SKMehlerCycleGaussian
public import SKPeriodicGaussianCompleteSquare
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


noncomputable section
open MeasureTheory Finset Set

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

def edgePrecision (Ω t : ℝ) (i j : J) (x y : J→ℝ) : ℝ :=
  (Ω/Real.sinh (Ω*t))*(Real.cosh (Ω*t)*(x i*y i+x j*y j)-x i*y j-x j*y i)

/-- Exact original Gaussian endpoint precision: adjacent duplications when
there are one or two calendar sites are retained, not removed by a generic
cycle assumption. -/
def calendarPrecision (Ω : ℝ) (t : J→ℝ) (next : J→J) :
    (J→ℝ) →ₗ[ℝ] (J→ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => ∑ i, edgePrecision Ω (t i) i (next i) x y
      map_add' y z := by
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold edgePrecision
        simp only [Pi.add_apply]
        ring
      map_smul' a y := by
        change (∑ i, edgePrecision Ω (t i) i (next i) x (a • y)) =
          a*(∑ i,edgePrecision Ω (t i) i (next i) x y)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold edgePrecision
        simp only [Pi.smul_apply,smul_eq_mul]
        ring }
  map_add' x y := by
    ext z
    change (∑ i,edgePrecision Ω (t i) i (next i) (x+y) z) =
      (∑ i,edgePrecision Ω (t i) i (next i) x z)+(∑ i,edgePrecision Ω (t i) i (next i) y z)
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold edgePrecision
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    ext z
    change (∑ i,edgePrecision Ω (t i) i (next i) (a • x) z) =
      a*(∑ i,edgePrecision Ω (t i) i (next i) x z)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold edgePrecision
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem calendarPrecision_symm (Ω : ℝ) (t : J→ℝ) (next : J→J) (x y : J→ℝ) :
    calendarPrecision Ω t next x y=calendarPrecision Ω t next y x := by
  change (∑ i, edgePrecision Ω (t i) i (next i) x y) = ∑ i, edgePrecision Ω (t i) i (next i) y x
  apply Finset.sum_congr rfl
  intro i _
  unfold edgePrecision
  ring

omit [Fintype J] in
private theorem edge_exponent_same (Ω t : ℝ) (i j : J) (x : J→ℝ) :
    exponent Ω t (x i) (x j) = -(edgePrecision Ω t i j x x)/2 := by
  unfold exponent edgePrecision
  ring

theorem calendarPrecision_positive {Ω : ℝ} (hΩ : 0<Ω) (t : J→ℝ) (ht : ∀j,0<t j)
    (next : J→J) {x : J→ℝ} (hx : x≠0) : 0<calendarPrecision Ω t next x x := by
  obtain ⟨i,hi⟩ : ∃ i, x i≠0 := by
    by_contra! h
    exact hx (funext h)
  have hlo (j : J) :
      diagRate Ω (t j)*((x j)^2+(x (next j))^2) ≤ edgePrecision Ω (t j) j (next j) x x := by
    have h := mehler_two_detail_gaussian hΩ (ht j) (x j) (x (next j))
    rw [edge_exponent_same] at h
    linarith only [h]
  have hn (j : J) : 0≤edgePrecision Ω (t j) j (next j) x x :=
    (mul_nonneg (diagRate_pos hΩ (ht j)).le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hlo j)
  have hp : 0<edgePrecision Ω (t i) i (next i) x x := by
    apply lt_of_lt_of_le _ (hlo i)
    exact mul_pos (diagRate_pos hΩ (ht i)) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _))
  change 0<∑ j,edgePrecision Ω (t j) j (next j) x x
  exact Finset.sum_pos' (fun j _ => hn j) ⟨i,Finset.mem_univ _,hp⟩

def calendarEndpointSource (Ω : ℝ) (t f : J→ℝ) (next : J→J) (x : J→ℝ) : ℝ :=
  ∑ i, f i * integratedBridgeMean Ω (t i) (x i) (x (next i))

def calendarPinnedVariance (Ω : ℝ) (t f : J→ℝ) : ℝ :=
  ∑ i, (f i)^2 * integratedBridgeVariance Ω (t i)/2

/-- Identical driven closed word as a genuine finite positive-definite
quadratic Gaussian density with its true endpoint loads and pinned bridge
variance. No artificial stochastic or source kernel is substituted. -/
theorem physical_cycle_exact_density {Ω : ℝ} (hΩ : 0<Ω) (t f : J→ℝ) (ht : ∀j,0<t j)
    (next : J→J) (x : J→ℝ) :
    (∏ j,drivenKernel Ω (t j) (f j) (x j) (x (next j))) =
      (∏ j, normalizer Ω (t j)) *
        Real.exp (-(calendarPrecision Ω t next x x)/2+
          calendarEndpointSource Ω t f next x+calendarPinnedVariance Ω t f) := by
  simp_rw [drivenKernel_source hΩ (ht _),kernel,Finset.prod_mul_distrib,←Real.exp_sum]
  rw [mul_assoc,←Real.exp_add]
  congr 2
  unfold calendarEndpointSource calendarPinnedVariance
  simp_rw [edge_exponent_same]
  rw [Finset.sum_add_distrib]
  change (∑ j,-(edgePrecision Ω (t j) j (next j) x x)/2) +
    ((∑ j, f j*integratedBridgeMean Ω (t j) (x j) (x (next j))) +
    (∑ j,(f j)^2*integratedBridgeVariance Ω (t j) / 2)) = _
  change _ =
    -((∑ j, edgePrecision Ω (t j) j (next j) x x))/2+
      (∑ j,f j*integratedBridgeMean Ω (t j) (x j) (x (next j)))+
      (∑ j,f j^2*integratedBridgeVariance Ω (t j)/2)
  rw [←Finset.sum_neg_distrib,Finset.sum_div]
  ring

def calendarEndpointSourceLinear (Ω : ℝ) (t f : J→ℝ) (next : J→J) :
    Module.Dual ℝ (J→ℝ) where
  toFun := calendarEndpointSource Ω t f next
  map_add' x y := by
    unfold calendarEndpointSource integratedBridgeMean
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    change calendarEndpointSource Ω t f next (a•x) = a*calendarEndpointSource Ω t f next x
    unfold calendarEndpointSource integratedBridgeMean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

/-- Every exact physical finite endpoint load has a unique displacement,
derived from strict positivity of the genuine Mehler precision. -/
theorem periodic_endpoint_center_exists {Ω : ℝ} (hΩ : 0<Ω) (t f : J→ℝ) (ht : ∀j,0<t j)
    (next : J→J) :
    ∃! z : J→ℝ, ∀ x, calendarPrecision Ω t next z x=calendarEndpointSource Ω t f next x := by
  let A := calendarPrecision Ω t next
  let S := calendarEndpointSourceLinear Ω t f next
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hn
    have hp := calendarPrecision_positive hΩ t ht next hn
    have hz := congrArg (fun g : Module.Dual ℝ (J→ℝ) => g x) (LinearMap.mem_ker.mp hx)
    change calendarPrecision Ω t next x x=0 at hz
    rw [hz] at hp
    exact (lt_irrefl _ hp)
  have hd : Module.finrank ℝ (J→ℝ)=Module.finrank ℝ (Module.Dual ℝ (J→ℝ)) :=
    (Subspace.dual_finrank_eq (K:=ℝ) (V:=J→ℝ)).symm
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi S
  refine ⟨z,fun x => congrArg (fun g : Module.Dual ℝ (J→ℝ) => g x) hz,?_⟩
  intro y hy
  apply hi
  rw [hz]
  ext x
  exact hy x

/-- Exact driven physical endpoint calendar law, with arbitrary signed
observables. The closed product is the unforced closed product translated
by the genuine positive-definite precision solution. The only density
factor is exact pinned variance plus the endpoint square. -/
theorem physical_cycle_signed_tilt {Ω : ℝ} (hΩ : 0<Ω) (t f : J→ℝ) (ht : ∀j,0<t j)
    (next : J→J) (z : J→ℝ)
    (hz : ∀ x,calendarPrecision Ω t next z x=calendarEndpointSource Ω t f next x)
    (F : (J→ℝ)→ℝ) :
    (∫ x, F x * ∏ j,drivenKernel Ω (t j) (f j) (x j) (x (next j))) =
      Real.exp (calendarPinnedVariance Ω t f+calendarPrecision Ω t next z z/2) *
        ∫ x,F (x+z)*∏ j,kernel Ω (t j) (x j) (x (next j)) := by
  let A := calendarPrecision Ω t next
  let N := ∏ j, normalizer Ω (t j)
  let V := calendarPinnedVariance Ω t f
  have hfree (x : J→ℝ) :
      (∏ j,kernel Ω (t j) (x j) (x (next j)))=N*Real.exp (-(A x x)/2) := by
    have hh := physical_cycle_exact_density hΩ t (fun _ => 0) ht next x
    unfold calendarEndpointSource calendarPinnedVariance drivenKernel at hh
    simpa only [zero_mul,zero_pow two_ne_zero,mul_zero,zero_div,Real.exp_zero,
      one_mul,Finset.sum_const_zero,add_zero,center,sub_zero] using hh
  have hf (x : J→ℝ) :
      (∏ j,drivenKernel Ω (t j) (f j) (x j) (x (next j))) =
        (N*Real.exp V)*Real.exp (-(A x x)/2+A z x) := by
    rw [physical_cycle_exact_density hΩ t f ht next,←hz,Real.exp_add]
    change N*(Real.exp (-(A x x)/2+A z x)*Real.exp V) = _
    ring
  simp_rw [hf,hfree]
  have hfactor (c : ℝ) (G H : (J→ℝ)→ℝ) :
      (∫ x,G x*(c*H x))=c*(∫ x,G x*H x) := by
    simp_rw [mul_left_comm _ c,integral_const_mul]
  rw [hfactor,hfactor,gaussian_endpoint_tilt_translate A (calendarPrecision_symm Ω t next) z F,
    Real.exp_add]
  ring

#print axioms calendarPrecision_positive
#print axioms physical_cycle_exact_density

#print axioms periodic_endpoint_center_exists
#print axioms physical_cycle_signed_tilt
end SK.PhysicalRenewal.Mehl
