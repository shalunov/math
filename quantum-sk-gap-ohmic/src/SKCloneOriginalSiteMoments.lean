module
public import SKClonePanelSmoothing
public import SKUnitJoint
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ} {R ι : Type*} [Fintype ι]

def cloneOriginalSiteMoment (β : ℝ) (r : ι→R) (p : R→History n) (j : Fin n) :=
  ∏ a, timeMean β j (p (r a))

def cloneOriginalSitePins (β : ℝ) (r : ι→R) (p : R→History n) (t : ι→ℝ) (j : Fin n) :=
  ∏ a, spin (p (r a)) j (β*t a)

def cloneOriginalEmpiricalPins (β : ℝ) (r : ι→R) (p : R→History n) (t : ι→ℝ) :=
  (∑ j,cloneOriginalSitePins β r p t j)/n

theorem clone_original_site_mixed_powers {d : ℕ} (β : ℝ) (m : Fin d→ℕ)
    (r : Fin d→R) (p : R→History n) (j : Fin n) :
    cloneOriginalSiteMoment β (fun a : Σ l,Fin (m l) => r a.1) p j =
      ∏ a,timeMean β j (p (r a)) ^ m a := by
  unfold cloneOriginalSiteMoment
  rw [Fintype.prod_sigma]
  simp

/-- The actual R102 same-site product of temporal means is a
    literal normalized joint pin moment, with no independent site
    resampling. Independence here is of the integration variables,
    not of the original histories, nor of repeated replica labels. -/
theorem clone_original_site_moments_exact (β : ℝ) (r : ι→R) (p : R→History n) (j : Fin n) :
    (∫ t : ι→ℝ, cloneOriginalSitePins β r p t j ∂Measure.pi (fun _ : ι=>clock)) =
      cloneOriginalSiteMoment β r p j := by
  unfold cloneOriginalSitePins cloneOriginalSiteMoment timeMean
  exact integral_fintype_prod_eq_prod (E:=fun _ : ι=>ℝ) (μ:=fun _ : ι=>clock)
    (fun a t=>spin (p (r a)) j (β*t))

/-- Both the empirical statistic over actual sites and the
    restored one-site statistic can be evaluated on the same
    original pinned tape array, with the exact volume factor. -/
theorem clone_original_empirical_moments_exact (β : ℝ) (r : ι→R) (p : R→History n) :
    (∫ t : ι→ℝ, cloneOriginalEmpiricalPins β r p t ∂Measure.pi (fun _ : ι=>clock)) =
      (∑ j,cloneOriginalSiteMoment β r p j)/n := by
  unfold cloneOriginalEmpiricalPins
  rw [integral_div]
  have hi (j : Fin n) : Integrable (fun t=>cloneOriginalSitePins β r p t j) (Measure.pi (fun _ : ι=>clock)) := by
    apply (integrable_const (1:ℝ)).mono'
    · apply (Finset.measurable_fun_prod _ ?_).aestronglyMeasurable
      intro a _
      have m : Measurable (fun t : ι→ℝ=>(p (r a),β*t a)) :=
        measurable_const.prodMk (measurable_const.mul (measurable_pi_apply a))
      exact (spin_joint n j).comp m
    · refine Eventually.of_forall fun t=>?_ 
      rw [Real.norm_eq_abs,cloneOriginalSitePins,Finset.abs_prod]
      simp only [abs_spin,Finset.prod_const_one,le_refl]
  rw [integral_finsetSum _ (fun j _=>hi j)]
  simp_rw [clone_original_site_moments_exact]

theorem clone_single_spin_sign_distance (x y : Cube n) (i : Fin n) :
    |SK.s x i-SK.s y i|=1-SK.s x i*SK.s y i := by
  cases hx : x i <;> cases hy : y i <;> norm_num [SK.s,hx,hy]

theorem clone_site_row_pin_shift {β a b t u : ℝ} (hn : 0<n)
    (ht : t∈Icc a b) (hu : u∈Icc a b)
    (p : History n) (hp : valid β 0 p.count p.tape) :
    (∑ j,|spin p j t-spin p j u|)/n ≤ 2*(Jumps (Ioc a b) p:ℝ)/n := by
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  let x := spinPath p t
  let y := spinPath p u
  have hx : overlap x x=1 := by
    have h (j : Fin n) : SK.s x j*SK.s x j=1 := by cases h : x j <;> norm_num [SK.s,h]
    simp only [overlap,h,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_one]
    exact div_self hn'
  have hxy : (∑ j,|SK.s x j-SK.s y j|)/n = 1-overlap y x := by
    simp_rw [clone_single_spin_sign_distance]
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
      mul_one,sub_div,div_self hn',original_overlap_comm y x]
    rfl
  change (∑ j,|SK.s x j-SK.s y j|)/n≤_
  rw [hxy,← hx]
  exact (le_abs_self _).trans (original_pin_one_coordinate_le ht hu p hp x)

/-- Finite same-site clone product displacement. This is stronger
    than controlling products of empirical two-replica overlaps:
    the common site index stays inside every product. -/
theorem clone_empirical_site_joint_pin_shift (r : ι→R) {β : ℝ} (hn : 0<n)
    (p : R→History n) (hp : ∀ a,valid β 0 (p (r a)).count (p (r a)).tape)
    (a b t u : ι→ℝ) (ht : ∀ i,t i∈Icc (a i) (b i)) (hu : ∀ i,u i∈Icc (a i) (b i)) :
    |cloneOriginalEmpiricalPins 1 r p t-cloneOriginalEmpiricalPins 1 r p u|≤
      ∑ i,2*(Jumps (Ioc (a i) (b i)) (p (r i)):ℝ)/n := by
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  let F (v : ι→ℝ) (j : Fin n) := cloneOriginalSitePins 1 r p v j
  change |((∑ j,F t j)/n)-((∑ j,F u j)/n)|≤_
  rw [← sub_div,abs_div,abs_of_pos hn',← Finset.sum_sub_distrib]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn'.le).trans ?_
  have hsub (j : Fin n) : |F t j-F u j|≤∑ i,|spin (p (r i)) j (t i)-spin (p (r i)) j (u i)| := by
    have h := clone_mixed_powers_modulus (fun i=>spin (p (r i)) j (t i))
      (fun i=>spin (p (r i)) j (u i)) (fun _=>1)
      (fun i=>by rw [abs_spin]) (fun i=>by rw [abs_spin])
    simpa only [F,cloneOriginalSitePins,one_mul,pow_one,Nat.cast_one] using h
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _=>hsub j) hn'.le).trans ?_
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_le_sum fun i _=>clone_site_row_pin_shift hn (ht i) (hu i) (p (r i)) (hp i)

end SK
end
end
#print axioms SK.clone_original_site_mixed_powers
#print axioms SK.clone_original_site_moments_exact
#print axioms SK.clone_original_empirical_moments_exact
#print axioms SK.clone_empirical_site_joint_pin_shift
