module
public import SKR102OrderedGraphClosed
public import SKCurrentMonotonicity
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace SK
open RandomCurrent

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def r102BondSpin (x z : V) (σ : V→Bool) : ℝ :=
  RandomCurrent.sign (σ x)*RandomCurrent.sign (σ z)

def r102EdgeAdd (J : E→ℝ) (e : E) (a : ℝ) : E→ℝ :=
  J+(fun d=>if d=e then a else 0)

def r102NormalizedCov (s r : E→V) (J : E→ℝ) (f g : (V→Bool)→ℝ) : ℝ :=
  weightedBiasAvg s r J 0 (fun σ=>f σ*g σ) -
    weightedBiasAvg s r J 0 f * weightedBiasAvg s r J 0 g

omit [DecidableEq V] in
theorem r102EdgeAdd_action (s r : E→V) (J : E→ℝ) (e : E) (a : ℝ) (σ : V→Bool) :
    biasedAction s r (r102EdgeAdd J e a) 0 σ =
      biasedAction s r J 0 σ + a*r102BondSpin (s e) (r e) σ := by
  unfold biasedAction r102EdgeAdd r102BondSpin
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero,Pi.add_apply,add_mul,
    Finset.sum_add_distrib,ite_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_assoc]

theorem r102_edge_average_derivative (s r : E→V) (J : E→ℝ) (e : E) (f : (V→Bool)→ℝ) :
    HasDerivAt (fun a=>weightedBiasAvg s r (r102EdgeAdd J e a) 0 f)
      (r102NormalizedCov s r J f (r102BondSpin (s e) (r e))) 0 := by
  let A := biasedAction s r J 0
  let g := r102BondSpin (s e) (r e)
  let N (u : (V→Bool)→ℝ) (a : ℝ) := ∑ σ : V→Bool, u σ*Real.exp (A σ+a*g σ)
  have hN (u : (V→Bool)→ℝ) : HasDerivAt (N u) (N (fun σ=>u σ*g σ) 0) 0 := by
    unfold N
    apply HasDerivAt.fun_sum
    intro σ _
    have h := (((hasDerivAt_id (0:ℝ)).mul_const (g σ)).const_add (A σ)).exp.const_mul (u σ)
    simp only [id_eq,one_mul] at h
    change HasDerivAt (fun a=>u σ*Real.exp (A σ+a*g σ))
      ((u σ*g σ)*Real.exp (A σ+0*g σ)) 0
    rw [show (u σ*g σ)*Real.exp (A σ+0*g σ)=u σ*(Real.exp (A σ+0*g σ)*g σ) by ring]
    exact h
  have zz : 0<N (fun _=>1) 0 := by
    unfold N
    simp only [one_mul,zero_mul,add_zero]
    exact Finset.sum_pos (fun σ _=>Real.exp_pos _) Finset.univ_nonempty
  have h := (hN f).div (hN (fun _=>1)) zz.ne'
  have act (a : ℝ) (u : (V→Bool)→ℝ) :
      weightedBiasAvg s r (r102EdgeAdd J e a) 0 u = N u a/N (fun _=>1) a := by
    simp [weightedBiasAvg,N,A,g,r102EdgeAdd_action]
  have z (u : (V→Bool)→ℝ) : weightedBiasAvg s r J 0 u = N u 0/N (fun _=>1) 0 := by
    simp [weightedBiasAvg,N,A]
  have eq : (N (fun σ=>f σ*g σ) 0*N (fun _=>1) 0 -
      N f 0*N (fun σ=>1*g σ) 0)/(N (fun _=>1) 0)^2 =
      r102NormalizedCov s r J f g := by
    unfold r102NormalizedCov
    simp only [z,one_mul]
    field_simp
  rw [eq] at h
  rw [show (fun a=>weightedBiasAvg s r (r102EdgeAdd J e a) 0 f) =
      (fun a=>N f a / N (fun _=>1) a) by funext a; exact act a f]
  exact h

omit [Fintype E] in
theorem r102_edge_add_nonneg (J : E→ℝ) (hJ : ∀ e, 0≤J e) (e : E) {a : ℝ} (ha : 0≤a)
    (i : E) : 0 ≤ r102EdgeAdd J e a i :=
  add_nonneg (hJ i) (by change 0≤(if i=e then a else 0); split <;> simp [ha])

theorem r102_weighted_edge_ordered (s r : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (e : E) {a : ℝ} (ha : 0≤a) (x z : V) :
    weightedBiasAvg s r (r102EdgeAdd J e a) 0 (r102BondSpin x z) -
      weightedBiasAvg s r J 0 (r102BondSpin x z) ≤
    a*(weightedBiasAvg s r J 0 (r102BondSpin x (s e)) *
        weightedBiasAvg s r (r102EdgeAdd J e a) 0 (r102BondSpin (r e) z) +
      weightedBiasAvg s r J 0 (r102BondSpin x (r e)) *
        weightedBiasAvg s r (r102EdgeAdd J e a) 0 (r102BondSpin (s e) z)) := by
  let Δ : E→ℝ := fun i=>if i=e then a else 0
  have hΔ (i : E) : 0≤Δ i := by unfold Δ; split <;> simp [ha]
  have q := ordered_original_zerofield_comparison s r hJ hΔ x z
  have hz (K : E→ℝ) (hn : ∀ i,0≤K i) (u v : V) :
      zeroFieldCov s r K u v = weightedBiasAvg s r K 0 (r102BondSpin u v) :=
    (r102_weighted_zero_eq_current s r hn u v).symm
  change zeroFieldCov s r (r102EdgeAdd J e a) x z-zeroFieldCov s r J x z ≤ _ at q
  rw [hz _ (r102_edge_add_nonneg J hJ e ha),hz _ hJ] at q
  change _ ≤ ∑ i, Δ i*(zeroFieldCov s r J x (s i)*zeroFieldCov s r
    (r102EdgeAdd J e a) (r i) z+zeroFieldCov s r J x (r i)*zeroFieldCov s r
    (r102EdgeAdd J e a) (s i) z) at q
  simp only [Δ,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    hz _ hJ,hz _ (r102_edge_add_nonneg J hJ e ha)] at q
  exact q

/-- Exact two-bond Lebowitz inequality, derived by differentiating
one added nonnegative physical edge. Both first-exit orientations are
retained, including parallel labels and diagonal bonds. -/
theorem r102_actual_finite_lebowitz (s r : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (e : E) (x z : V) :
    r102NormalizedCov s r J (r102BondSpin x z) (r102BondSpin (s e) (r e)) ≤
      weightedBiasAvg s r J 0 (r102BondSpin x (s e)) * weightedBiasAvg s r J 0 (r102BondSpin (r e) z) +
      weightedBiasAvg s r J 0 (r102BondSpin x (r e)) * weightedBiasAvg s r J 0 (r102BondSpin (s e) z) := by
  let F (a : ℝ) (u v : V) := weightedBiasAvg s r (r102EdgeAdd J e a) 0 (r102BondSpin u v)
  have e0 (u v : V) : F 0 u v=weightedBiasAvg s r J 0 (r102BondSpin u v) := by
    have q : r102EdgeAdd J e 0=J := by funext i; simp [r102EdgeAdd]
    simp only [F,q]
  have der (u v : V) := r102_edge_average_derivative s r J e (r102BondSpin u v)
  have lhs : Tendsto (fun a => (F a x z-F 0 x z)/a) (𝓝[>] (0:ℝ))
      (𝓝 (r102NormalizedCov s r J (r102BondSpin x z) (r102BondSpin (s e) (r e)))) := by
    simpa only [F,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (der x z).tendsto_slope_zero_right
  have c (u v : V) : Tendsto (fun a=>F a u v) (𝓝[>] (0:ℝ)) (𝓝 (F 0 u v)) :=
    (der u v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have rhs : Tendsto (fun a => F 0 x (s e)*F a (r e) z+F 0 x (r e)*F a (s e) z)
      (𝓝[>] (0:ℝ)) (𝓝 (F 0 x (s e)*F 0 (r e) z+F 0 x (r e)*F 0 (s e) z)) :=
    ((c (r e) z).const_mul _).add ((c (s e) z).const_mul _)
  have le := le_of_tendsto_of_tendsto lhs rhs (by
    filter_upwards [eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with a ha
    change 0<a at ha
    change (F a x z-F 0 x z)/a ≤ F 0 x (s e)*F a (r e) z+F 0 x (r e)*F a (s e) z
    apply (div_le_iff₀' ha).mpr
    simp only [e0,F]
    exact r102_weighted_edge_ordered s r hJ e ha.le x z)
  simpa only [e0] using le

/-- GKS sign of the same covariance, using actual normalized current
monotonicity (no signed-field interpolation). -/
theorem r102_actual_finite_bond_cov_nonneg (s r : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (e : E) (x z : V) :
    0 ≤ r102NormalizedCov s r J (r102BondSpin x z) (r102BondSpin (s e) (r e)) := by
  let F (a : ℝ) := weightedBiasAvg s r (r102EdgeAdd J e a) 0 (r102BondSpin x z)
  have z0 : r102EdgeAdd J e 0=J := by funext i; simp [r102EdgeAdd]
  have lhs : Tendsto (fun a => (F a-F 0)/a) (𝓝[>] (0:ℝ))
      (𝓝 (r102NormalizedCov s r J (r102BondSpin x z) (r102BondSpin (s e) (r e)))) := by
    simpa only [F,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (r102_edge_average_derivative s r J e (r102BondSpin x z)).tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lhs
  filter_upwards [eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with a ha
  change 0<a at ha
  apply div_nonneg _ ha.le
  apply sub_nonneg.mpr
  have o (i : E) : J i ≤ r102EdgeAdd J e a i := le_add_of_nonneg_right
    (by change 0 ≤ if i=e then a else 0; split <;> simp [ha.le])
  have hm := currentMoment_mono s r hJ o (pairSource x z)
  change weightedBiasAvg s r (r102EdgeAdd J e 0) 0 (r102BondSpin x z) ≤
    weightedBiasAvg s r (r102EdgeAdd J e a) 0 (r102BondSpin x z)
  rw [z0]
  exact (r102_weighted_zero_eq_current s r hJ x z).trans_le
    (hm.trans_eq (r102_weighted_zero_eq_current s r (r102_edge_add_nonneg J hJ e ha.le) x z).symm)

end SK
end
end
#print axioms SK.r102EdgeAdd_action
#print axioms SK.r102_edge_average_derivative
#print axioms SK.r102_edge_add_nonneg
#print axioms SK.r102_weighted_edge_ordered
#print axioms SK.r102_actual_finite_lebowitz
#print axioms SK.r102_actual_finite_bond_cov_nonneg
