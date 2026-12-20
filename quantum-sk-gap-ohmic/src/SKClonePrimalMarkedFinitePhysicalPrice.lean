module
public import SKCloneOriginalMarkedInterpolation
public import SKClonePhysicalGroupCoreSmoke

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators RealInnerProductSpace
namespace SK
set_option maxHeartbeats 1700000

variable {n d m : ℕ} {I W : Type} [Fintype I] [Fintype W]

/-- The exact finite R102 grouped pressure numerator at the original
external mark K₀. The physical diagonal ρ forms the constrained
block and compensation. Only the terminal sees X=K₀+(β²/2)ρ. -/
theorem clone_primal_marked_finite_physical_group_price {Γ β s ε θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hs : 0≤s) (hε : 0≤ε) (hn : 0<n) (K₀ : Kern) (k : ℕ) (t : ℕ→ℝ)
    (ht : t 0=0) (hm : Monotone t) (hT : s≤t k) (hL : t (k+1)=t k)
    (u : I→ClockVector) {A : Kern} (hA : positiveClock A) (r : W→Fin d)
    (w : ℕ→ℝ) (h₀ : ∀ j,0≤w j) (h₁ : ∀ j,w j≤1) (hW : ∀ j,w j≤w (j+1))
    (hE : cloneFreeGroup n (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d (probeMark hβ 0)
        (cloneFiniteTerminalCenter hβ (t k) u A) s) ε)≠0) :
    let ρ := cloneFiniteTerminalCenter hβ (t k) u A
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    let X := K₀+(β^2/2) • ρ
    let a := fun j=>β^2*min s (t j)
    let b := fun j=>β^2*(t j-min s (t j))
    let U := clonePhysicalStaticDriver (fun j=>Real.sqrt (a (j+1)-a j))
      (fun j=>Real.sqrt (b (j+1)-b j))
    let R := cloneCompensatorSlope d k β s (probeMark hβ 0) ρ t
    let F := cloneActualTerminalLog Γ β X (t k) θ (clonePhysicalTerminalMonomial β r)
    (n:ℝ)*(∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K₀ D ε r g ∂disorder n) ≤
      (n:ℝ)*(cloneGroupBackward F (k+1) U w 0-∑ j∈Finset.range (k+1),w j*(R j)^2/2) +
        Real.sqrt n*(∑ j∈Finset.range (k+1),levelFee (w j) (R j)) +
        (n:ℝ)*β^2*(d:ℝ)^2*ε^2/4 := by
  intro ρ D X a b U R F
  have hM : Measurable (clonePhysicalTerminalMonomial β r) ∧
      ∀ p,|clonePhysicalTerminalMonomial β r p|≤1 := by
    refine ⟨?_,?_⟩
    · exact Finset.measurable_fun_prod _ fun j _=>
        (mean_tame β (0:Fin 1)).1.comp (measurable_pi_apply (r j))
    · intro p
      unfold clonePhysicalTerminalMonomial
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun j _=>mean_abs β (0:Fin 1) (p (r j)))
  obtain ⟨hMeas,C,hC⟩ := clone_actual_terminal_test_control hΓ hβ X (t k) θ hM.1 hM.2
  have hF : cloneVecControlled C F := ⟨hMeas,hC⟩
  have hR (j : ℕ) : 0≤R j := Real.sqrt_nonneg _
  obtain ⟨m,hm₀,c,hprice⟩ := clone_group_arity_price n (k+1) hn hF U w R h₀ h₁ hW hR
  have : NeZero m := ⟨hm₀.ne'⟩
  let ν := flat m
  have : IsProbabilityMeasure ν := by dsimp [ν];infer_instance
  let Y := trialLoad k c (cloneCompProfile n d k β s (probeMark hβ 0) ρ t)
  let Z := trialLoad k c a
  let W' := trialLoad k c b
  let P := (Fin d→History n)×Fin m
  let S := cloneStaticField (n:=n) (R:=Fin d) β Z W'
  let E := cloneExactGroupWindow (n:=n) β D ε
  let μ := cloneExactGroupPrior (n:=n) Γ β D ε
  let μ₀ := cloneFreeGroup n (Fin d) Γ β
  let mass := Real.log ((μ₀ E).toReal)
  let incl := fun p : E×Fin m=>(p.1.1,p.2)
  let test := fun p : P=>(∑ a,localMark β K₀ (p.1 a))+(n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1
  have htest : Tame test := by
    apply tame_add
    · apply tame_sum
      intro a
      exact pair_tame (local_tilt_tame β K₀ n) ((measurable_pi_apply a).comp measurable_fst)
    · apply tame_mul (tame_const _)
      exact pair_tame ⟨clone_empirical_moment_meas β r,1,clone_empirical_moment_cap hn β r⟩ measurable_fst
  have hY : ∀ j,Tame (Y j) := fun j=>finite_tame (Y j)
  have hS : ∀ j,Tame (S j) := clone_all_static_field_tame β Z W'
  have htrue := clone_true_primal_marked_compensated_restricted_endpoint hΓ hβ hn K₀ D ε θ r ν Y hY hE
  obtain ⟨B,hB,hinterp⟩ := clone_primal_marked_finite_tau_group_upper (θ:=θ) hΓ hβ hs hε hn K₀ k c t ht hm hT hL u hA r ν hE
  simp only [Fintype.card_fin] at hinterp
  let G := cloneDynamicField (n:=n) (R:=Fin d) β u B c k
  have hG : ∀ j,Tame (G j) := clone_all_dynamic_field_tame β u B c k
  have hunion : ∀ j,Tame (Sum.elim S G j) := by
    intro j
    cases j with
    | inl i=>exact hS i
    | inr i=>exact hG i
  have hFree := free_prob hΓ hβ n
  have : IsProbabilityMeasure μ₀ := by dsimp [μ₀,cloneFreeGroup];infer_instance
  have huncut := clone_remove_true_constraint hΓ hβ D ε ν htest hunion hE
  have hanneal := clone_raw_final_gaussian_anneal (μ:=μ₀.prod ν) htest hS hG
  let K := X-(β^2*(t k)/2) • probeMark hβ 0
  let V := fun p : P=>(∑ a,localMark β K (p.1 a))+
    (n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1
  have hv : (fun p=>test p+cloneHalfSelf G p) = V := by
    funext p
    let H := (β^2/2) • ρ-(β^2*(t k)/2) • probeMark hβ 0
    have hS₀ : cloneHalfSelf G p=∑ a,localMark β H (p.1 a) :=
      clone_dynamic_group_half_self hn hβ u B A hB c k p
    have ha : K=K₀+H := by
      unfold K X H
      abel
    have hloc (a : Fin d) : localMark β K (p.1 a)=localMark β K₀ (p.1 a)+localMark β H (p.1 a) := by
      rw [ha]
      simp only [localMark,inner_add_left,mul_add]
    have hSum : (∑ a,localMark β K (p.1 a))=
        (∑ a,localMark β K₀ (p.1 a))+(∑ a,localMark β H (p.1 a)) := by
      simp_rw [hloc,Finset.sum_add_distrib]
    change (∑ a,localMark β K₀ (p.1 a))+
        (n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1+cloneHalfSelf G p=
      (∑ a,localMark β K (p.1 a))+(n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1
    rw [hS₀,hSum]
    ring
  rw [hv] at hanneal
  have hnum := clone_true_vector_tree_numerator (k:=k) hΓ hβ hn X (t k) θ r a b c
  have hcost := clone_actual_raw_compensator_price (n:=n) (d:=d) (k:=k) β s (probeMark hβ 0) ρ t c
  change mass+cloneRawValue (μ.prod ν) (fun p=>test (incl p))
      (cloneActualGroupLoad β (fun p : E×Fin m=>p.1.1) Prod.snd Y) =
      (n:ℝ)*(∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K₀ D ε r g ∂disorder n)+cloneRawValue ν 0 Y at htrue
  change cloneRawValue (μ.prod ν) (fun p=>test (incl p))
      (cloneActualGroupLoad β (fun p : E×Fin m=>p.1.1) Prod.snd Y) ≤
    cloneRawValue (μ.prod ν) (fun p=>test (incl p)) (fun j p=>Sum.elim S G j (incl p))+
      (n:ℝ)*β^2*(d:ℝ)^2*ε^2/4 at hinterp
  change mass+cloneRawValue (μ.prod ν) (fun p=>test (incl p))
      (fun j p=>Sum.elim S G j (incl p)) ≤ cloneRawValue (μ₀.prod ν) test (Sum.elim S G) at huncut
  change cloneRawValue (μ₀.prod ν) V S =
    (∫ z,cloneGroupTreeNum (cloneWindLinear U) F c (0 : Fin n→Fin d→ℝ) z
      ∂white ((Fin n×(Unit⊕Fin d))×Wind m (k+1)))-Real.log m at hnum
  change cloneRawValue ν 0 Y = costAvg (k+1) c (fun j=>Real.sqrt n*R j)-Real.log m at hcost
  linarith only [hprice,htrue,hinterp,huncut,hanneal,hnum,hcost]

end SK
end
end
#print axioms SK.clone_primal_marked_finite_physical_group_price
