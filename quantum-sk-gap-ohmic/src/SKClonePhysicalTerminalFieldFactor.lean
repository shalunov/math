module
public import SKCloneActualTerminalTest
public import SKCloneTrueSiteFactor
public import SKOriginalMarkedSite

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators RealInnerProductSpace
namespace SK

variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β : ℝ}

def cloneRailTimeMean (p : Rail 1) : ℝ := ∫ t, s (unrollRail p t) (0:Fin 1) ∂clock

theorem clone_rail_time_mean_meas : Measurable cloneRailTimeMean := by
  have h : Measurable (Function.uncurry (fun (p : Rail 1) (t : ℝ)=>s (unrollRail p t) (0:Fin 1))) :=
    (measurable_of_finite (fun z : Cube 1=>s z 0)).comp (unrollRail_joint 1)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem clone_rail_time_mean_actual (hβ : 0≤β) (p : History n) (i : Fin n) :
    cloneRailTimeMean (ProjectedOverlap.siteHistory β n p i) = timeMean β i p := by
  unfold cloneRailTimeMean timeMean
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  change s (unrollRail (ProjectedOverlap.siteRails (rail β p) i) t) 0 = spin p i (β*t)
  have e := ProjectedOverlap.unroll_site (rail β p) i t
  have f := congrArg (fun (z : Cube n)=>z i) (unrollRail_rail hβ p ⟨ht.1.le,ht.2⟩)
  simp only [s,spin,e,f]

theorem clone_rail_time_mean_one_actual (hβ : 0≤β) (p : History 1) :
    cloneRailTimeMean (rail β p) = timeMean β (0:Fin 1) p := by
  have eq : ProjectedOverlap.siteHistory β 1 p (0:Fin 1) = rail β p := by
    funext t j
    obtain rfl : j=(0:Fin 1) := Subsingleton.elim _ _
    rfl
  rw [← eq,clone_rail_time_mean_actual hβ]

def clonePhysicalTerminalMonomial (β : ℝ) (r : W→R) (p : R→History 1) : ℝ :=
  ∏ a,timeMean β (0:Fin 1) (p (r a))

def clonePhysicalTerminalRailAction (K : Kern) (θ : ℝ) (r : W→R) (y : R→ℝ)
    (p : R→Rail 1) : ℝ :=
  (∑ a,(y a*cloneRailTimeMean (p a)+railMark K (p a))) +
    θ*(∏ j,cloneRailTimeMean (p (r j)))

theorem clone_physical_terminal_rail_action_meas (K : Kern) (θ : ℝ) (r : W→R) (y : R→ℝ) :
    Measurable (clonePhysicalTerminalRailAction K θ r y) := by
  unfold clonePhysicalTerminalRailAction
  refine (Finset.measurable_fun_sum _ fun a _=>
    ((measurable_const.mul clone_rail_time_mean_meas).add (railMark_m K 1)).comp (measurable_pi_apply a)).add ?_
  exact measurable_const.mul (Finset.measurable_fun_prod _ fun j _=>
    clone_rail_time_mean_meas.comp (measurable_pi_apply (r j)))

theorem clone_physical_terminal_rail_action_exact (hβ : 0<β) (X : Kern)
    (T θ : ℝ) (r : W→R) (y : R→ℝ) (p : R→History 1) :
    clonePhysicalTerminalRailAction (X-(β^2*T/2) • probeMark hβ 0) θ r y
       (fun a=>rail β (p a)) =
      cloneActualTerminalScore β X T y p+θ*clonePhysicalTerminalMonomial β r p := by
  unfold clonePhysicalTerminalRailAction cloneActualTerminalScore clonePhysicalTerminalMonomial
  simp_rw [clone_rail_time_mean_one_actual hβ.le,railMark_eq hβ.le]
  congr 1
  refine Finset.sum_congr rfl fun a _=>?_
  rw [inner_sub_left,real_inner_smul_left,at_one_site_static_probe hβ]
  unfold ScalarCascade.cloneTerminalAction localMark
  push_cast
  ring

/-- At the uncut field endpoint, the exact original d-replica
mixed test and arbitrary physical per-site biases remain inside
each single-site group partition. The transport neither replaces
the physical tape law nor assumes the replicas independent under
the tested action. -/
theorem clone_physical_terminal_field_factor (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (X : Kern) (T θ : ℝ) (r : W→R) (y : Fin n→R→ℝ) :
    let K := X-(β^2*T/2) • probeMark hβ 0
    (∫ p : R→History n,Real.exp
      ((∑ i,∑ a,y i a*timeMean β i (p a))+(∑ a,localMark β K (p a))+
        (n:ℝ)*θ*clone_original_actual_empirical_moment β r p) ∂cloneFreeGroup n R Γ β) =
      Real.exp (∑ i,cloneActualTerminalLog Γ β X T θ (clonePhysicalTerminalMonomial β r) (y i)) := by
  intro K
  have := free_prob hΓ hβ 1
  have := free_prob hΓ hβ n
  let F (i : Fin n) := clonePhysicalTerminalRailAction K θ r (y i)
  let Ψ (p : R→History n) (i : Fin n) := fun a=>ProjectedOverlap.siteHistory β n (p a) i
  have he (p : R→History n) :
      (∑ i,F i (Ψ p i)) = (∑ i,∑ a,y i a*timeMean β i (p a))+
        (∑ a,localMark β K (p a))+(n:ℝ)*θ*clone_original_actual_empirical_moment β r p := by
    unfold F Ψ clonePhysicalTerminalRailAction
    simp_rw [clone_rail_time_mean_actual hβ.le,Finset.sum_add_distrib,← Finset.mul_sum]
    have hK : (∑ i : Fin n,∑ a : R,railMark K (ProjectedOverlap.siteHistory β n (p a) i)) =
        ∑ a,localMark β K (p a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _=>?_
      change many (railMark K) (ProjectedOverlap.siteRails (rail β (p a)))=_
      rw [← ProjectedOverlap.railMark_site_sum hn]
      exact railMark_eq hβ.le K (p a)
    have hM : (n:ℝ)*θ*clone_original_actual_empirical_moment β r p =
        θ*(∑ i,∏ j,timeMean β i (p (r j))) := by
      unfold clone_original_actual_empirical_moment cloneOriginalSiteMoment
      have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
      calc
        _ = θ*((∑ i,∏ j,timeMean β i (p (r j)))/(n:ℝ)*(n:ℝ)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hn']
    rw [hK,hM]
  change (∫ p : R→History n,Real.exp _ ∂cloneFreeGroup n R Γ β) = _
  simp_rw [← he]
  rw [clone_actual_free_site_exponential_factor hΓ hβ F (fun i=>clone_physical_terminal_rail_action_meas _ _ _ _),
    Real.exp_sum]
  refine Finset.prod_congr rfl fun i _=>?_
  let μ := freeLoops 1 Γ β
  have (a : R) : IsProbabilityMeasure (μ.map (rail β)) :=
    ((Measure.isProbabilityMeasure_map_iff (rail_m β).aemeasurable).2 inferInstance)
  have hMap (a : R) : SigmaFinite (μ.map (rail β)) := inferInstance
  have hΨ : Measurable (fun p : R→History 1=>fun a=>rail β (p a)) :=
    Measurable.of_eval fun a=>(rail_m β).comp (measurable_pi_apply a)
  have hF := clone_physical_terminal_rail_action_meas K θ r (y i)
  have hMapEq := Measure.pi_map_pi (μ:=fun _ : R=>μ) (f:=fun _ : R=>rail β)
    (fun _=>(rail_m β (n:=1)).aemeasurable)
  rw [← hMapEq,integral_map hΨ.aemeasurable hF.exp.aestronglyMeasurable]
  change (∫ p : R→History 1,Real.exp (clonePhysicalTerminalRailAction
    (X-(β^2*T/2) • probeMark hβ 0) θ r (y i) (fun a=>rail β (p a)))
    ∂Measure.pi (fun _ : R=>μ)) = _
  simp_rw [clone_physical_terminal_rail_action_exact hβ X T θ r (y i)]
  unfold cloneActualTerminalLog
  rw [Real.exp_log]
  apply expo_pos
  apply tame_add (clone_actual_terminal_score_tame β X T (y i))
  apply tame_mul (tame_const θ)
  unfold clonePhysicalTerminalMonomial
  refine ⟨?_,1,?_⟩
  · exact Finset.measurable_fun_prod _ fun j _=>
      (mean_tame β (0:Fin 1)).1.comp (measurable_pi_apply (r j))
  · intro p
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun j _=>mean_abs β (0:Fin 1) (p (r j)))

end SK
end
end
#print axioms SK.clone_physical_terminal_rail_action_exact
#print axioms SK.clone_physical_terminal_field_factor
