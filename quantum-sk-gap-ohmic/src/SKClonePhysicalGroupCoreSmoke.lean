module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKCloneGroupTreeLight
public import SKCloneGroupStaticField
public import SKTTrialLoads
public import SKClonePhysicalTerminalFieldFactor
public import SKCloneFiniteTauUpper
public import SKTPriceIdentity
public import SKCloneRestrictedPressure
public import SKTLight
public import SKCloneGroupTreePrice
public import SKCloneCompensatorFinitePrice
public import SKCloneRemoveTrueConstraint
public import SKCloneTrueCompensatedEndpoint
public import SKCloneActualTerminalControl

/- BEGIN EXACT SOURCE SKCloneGroupPhysicalTreePath.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n d m k : ℕ}

/-- The exact physical common Gaussian rows and replica-specific
rows are a relabeling of the vector tree's finite normal drivers. -/
def cloneStaticWindIndex :
    (Fin n×(Unit⊕Fin d))×Wind m (k+1) ≃
      (Fin n×Wind m (k+1)) ⊕ (Fin d×(Fin n×Wind m (k+1))) where
  toFun p := match p.1.2 with
    | .inl _ => .inl (p.1.1,p.2)
    | .inr a => .inr (a,p.1.1,p.2)
  invFun p := match p with
    | .inl p => ((p.1,.inl ()),p.2)
    | .inr p => ((p.2.1,.inr p.1),p.2.2)
  left_inv := by
    rintro ⟨⟨i,u⟩,z⟩
    rcases u with ⟨⟩ | a <;> rfl
  right_inv := by rintro (⟨i,z⟩|⟨a,i,z⟩) <;> rfl

theorem clone_static_wind_law :
    MeasurePreserving (fun z : ((Fin n×(Unit⊕Fin d))×Wind m (k+1))→ℝ=>
      z ∘ cloneStaticWindIndex.symm) (white _) (white _) :=
  white_crop cloneStaticWindIndex.symm.injective

def clonePhysicalStaticDriver (a b : ℕ→ℝ) (h : ℕ) (v : Fin d) (u : Unit⊕Fin d) : ℝ :=
  match u with
    | .inl _ => a h
    | .inr j => if j=v then b h else 0

theorem clone_static_group_trail_components (a b : ℕ→ℝ) (c : LeafCode m)
    (z : (Unit⊕Fin d)×Wind m (k+1)→ℝ) (ℓ : Fin m) (j : Fin d) :
    cloneGroupTrail (cloneWindLinear (clonePhysicalStaticDriver a b)) c z ℓ j =
      trailSum c a (fun e=>z (.inl (),e)) ℓ + trailSum c b (fun e=>z (.inr j,e)) ℓ := by
  simp only [cloneGroupTrail,Finset.sum_apply,cloneWindLinear,
    Fintype.sum_sum_type,clonePhysicalStaticDriver,
    Fintype.sum_unique,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Finset.sum_add_distrib,trailSum]

theorem clone_static_field_spatial_score
    (β : ℝ) (Z W : Wind m (k+1)→Fin m→ℝ)
    (p : Fin d→History n) (ℓ : Fin m)
    (z : ((Fin n×(Unit⊕Fin d))×Wind m (k+1))→ℝ) :
    (∑ e,cloneStaticField β Z W e (p,ℓ)*z (cloneStaticWindIndex.symm e)) =
      ∑ i : Fin n,∑ a : Fin d,timeMean β i (p a) *
        ((∑ e,Z e ℓ*z ((i,.inl ()),e))+(∑ e,W e ℓ*z ((i,.inr a),e))) := by
  have c (i : Fin n) (e : Wind m (k+1)) :
      (cloneStaticWindIndex (d:=d)).symm (.inl (i,e))=((i,.inl ()),e) := rfl
  have e (a : Fin d) (i : Fin n) (e : Wind m (k+1)) :
      (cloneStaticWindIndex (d:=d)).symm (.inr (a,(i,e)))=((i,.inr a),e) := rfl
  simp only [cloneStaticField,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    cloneCommonField,cloneOwnField,siteTree,Fintype.sum_prod_type,
    Finset.sum_mul,mul_add,Finset.mul_sum,Finset.sum_add_distrib,mul_assoc,c,e]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    let f (j : Fin (k+1)) (v : Finset (Fin m)) (a : Fin d) :=
      timeMean β i (p a)*(Z (j,v) ℓ*z ((i,.inl ()),(j,v)))
    change (∑ j,∑ v,∑ a,f j v a)=∑ a,∑ j,∑ v,f j v a
    calc
      _ = ∑ j,∑ a,∑ v,f j v a := Finset.sum_congr rfl fun j _=>Finset.sum_comm
      _ = _ := Finset.sum_comm
  · let f (a : Fin d) (i : Fin n) :=
      ∑ j : Fin (k+1),∑ v : Finset (Fin m),timeMean β i (p a)*(W (j,v) ℓ*z ((i,.inr a),(j,v)))
    change (∑ a,∑ i,f a i)=∑ i,∑ a,f a i
    exact Finset.sum_comm

/-- Pointwise identification of the actual physical static
comparison action with the vector competitor state. The variance
differences and physical β factors reside in the checked trialLoad
profiles, not in a substitute field. -/
theorem clone_original_static_field_tree_score
    (β : ℝ) (A B : ℕ→ℝ) (c : LeafCode m)
    (p : Fin d→History n) (ℓ : Fin m)
    (z : ((Fin n×(Unit⊕Fin d))×Wind m (k+1))→ℝ) :
    let Z := trialLoad k c A
    let W := trialLoad k c B
    let a := fun i=>Real.sqrt (A (i+1)-A i)
    let b := fun i=>Real.sqrt (B (i+1)-B i)
    let U := cloneWindLinear (clonePhysicalStaticDriver a b)
    (∑ e,cloneStaticField β Z W e (p,ℓ)*z (cloneStaticWindIndex.symm e)) =
      ∑ i : Fin n,∑ j : Fin d,timeMean β i (p j)*
        cloneGroupTrail U c (fun w=>z ((i,w.1),w.2)) ℓ j := by
  intro Z W a b U
  rw [clone_static_field_spatial_score]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_ 
  rw [clone_static_group_trail_components]
  congr 2
  · exact trial_path_sum k c A a (fun _=>rfl) (fun e=>z ((i,.inl ()),e)) ℓ
  · exact trial_path_sum k c B b (fun _=>rfl) (fun e=>z ((i,.inr j),e)) ℓ

end SK
end
end
#print axioms SK.clone_static_wind_law
#print axioms SK.clone_original_static_field_tree_score

/- END EXACT SOURCE SKCloneGroupPhysicalTreePath.lean -/

/- BEGIN EXACT SOURCE SKCloneTrueVectorTreeNumerator.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n d m k : ℕ} {W : Type} [Fintype W] {Γ β : ℝ}

/-- Exact original field endpoint after full dynamic half-self
energy has been inserted into the mark and the literal overlap
restriction removed. The finite vector-tree numerator is the
actual original tape/log integral, including the uniform leaf
normalizer and signed same-site mixed test. -/
theorem clone_true_vector_tree_numerator [NeZero m] (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (X : Kern) (T θ : ℝ) (r : W→Fin d) (A B : ℕ→ℝ) (c : LeafCode m) :
    let K := X-(β^2*T/2) • probeMark hβ 0
    let Z := trialLoad k c A
    let W' := trialLoad k c B
    let a := fun i=>Real.sqrt (A (i+1)-A i)
    let b := fun i=>Real.sqrt (B (i+1)-B i)
    let U := cloneWindLinear (clonePhysicalStaticDriver a b)
    let V := fun p : (Fin d→History n)×Fin m=>(∑ a,localMark β K (p.1 a))+
       (n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1
    let F := cloneActualTerminalLog Γ β X T θ (clonePhysicalTerminalMonomial β r)
    cloneRawValue ((cloneFreeGroup n (Fin d) Γ β).prod (flat m)) V (cloneStaticField β Z W') =
      (∫ z,cloneGroupTreeNum U F c (0 : Fin n→Fin d→ℝ) z
        ∂white ((Fin n×(Unit⊕Fin d))×Wind m (k+1)))-Real.log m := by
  intro K Z W' a b U V F
  let Ω := Fin d→History n
  let μ := cloneFreeGroup n (Fin d) Γ β
  let ν := flat m
  let J := (Fin n×Wind m (k+1)) ⊕ (Fin d×(Fin n×Wind m (k+1)))
  let I := (Fin n×(Unit⊕Fin d))×Wind m (k+1)
  have hFree := free_prob hΓ hβ n
  have hμ : IsProbabilityMeasure μ := by dsimp [μ,cloneFreeGroup];infer_instance
  have hν : IsProbabilityMeasure ν := by dsimp [ν];infer_instance
  have hK (a : Fin d) : Tame (fun p : Ω×Fin m=>localMark β K (p.1 a)) :=
    pair_tame (local_tilt_tame β K n) ((measurable_pi_apply a).comp measurable_fst)
  have hM : Tame (clone_original_actual_empirical_moment (n:=n) β r) :=
    ⟨clone_empirical_moment_meas β r,1,clone_empirical_moment_cap hn β r⟩
  have hV : Tame V := tame_add (tame_sum hK)
    (tame_mul (tame_const ((n:ℝ)*θ)) (pair_tame hM measurable_fst))
  let L := cloneStaticField (n:=n) (R:=Fin d) β Z W'
  have hL (e : J) : Tame (L e) := clone_all_static_field_tame β Z W' e
  let w (z : I→ℝ) : J→ℝ := z ∘ cloneStaticWindIndex.symm
  have hw : MeasurePreserving w (white I) (white J) := clone_static_wind_law
  have hx (z : I→ℝ) :
      gLog (μ.prod ν) V L 1 0 (w z) =
        cloneGroupTreeNum U F c (0 : Fin n→Fin d→ℝ) z-Real.log m := by
    let V' := gScore V L 1 0 (w z)
    let y (ℓ : Fin m) (i : Fin n) : Fin d→ℝ :=
      cloneGroupTrail U c (fun u=>z ((i,u.1),u.2)) ℓ
    have hScore (p : Ω) (ℓ : Fin m) :
        V' (p,ℓ) = (∑ i,∑ a,y ℓ i a*timeMean β i (p a))+
          (∑ a,localMark β K (p a))+(n:ℝ)*θ*clone_original_actual_empirical_moment β r p := by
      have hstatic := clone_original_static_field_tree_score β A B c p ℓ z
      dsimp only [Z,W',a,b,U] at hstatic
      change ∑ e,L e (p,ℓ)*w z e = ∑ i,∑ a,timeMean β i (p a)*y ℓ i a at hstatic
      unfold V' V
      simp only [gScore,Pi.one_apply,one_mul,Pi.zero_apply,zero_mul,add_zero]
      have hs : (∑ e,w z e*L e (p,ℓ)) = ∑ e,L e (p,ℓ)*w z e :=
        Finset.sum_congr rfl fun e _=>mul_comm _ _
      rw [hs,hstatic]
      have hm : (∑ i,∑ a,timeMean β i (p a)*y ℓ i a) =
          ∑ i,∑ a,y ℓ i a*timeMean β i (p a) :=
        Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>mul_comm _ _
      rw [hm]
      ring
    have hterm (ℓ : Fin m) :
        (∫ p,Real.exp (V' (p,ℓ)) ∂μ) = Real.exp (∑ i,F (y ℓ i)) := by
      simp_rw [hScore]
      exact clone_physical_terminal_field_factor hΓ hβ hn X T θ r (y ℓ)
    have hInt : Integrable (fun p=>Real.exp (V' p)) (μ.prod ν) :=
      tame_int (tame_exp (score_tame hV hL 1 0 (w z)))
    change Real.log (∫ p,Real.exp (V' p) ∂μ.prod ν)=_
    rw [integral_prod_symm _ hInt]
    simp_rw [hterm]
    change Real.log (∫ ℓ,Real.exp (∑ i,F (y ℓ i)) ∂flat m)=_
    rw [flat_log_pool]
    simp [cloneGroupTreeNum,y]
  have hMeas : Measurable (gLog (μ.prod ν) V L 1 0) := (g_z_m _ hV hL 1 0).log
  have hInt : Integrable (gLog (μ.prod ν) V L 1 0) (white J) := g_log_int hV hL 1 0
  have hPull := hw.integrable_comp_of_integrable hInt
  have hN : Integrable (cloneGroupTreeNum U F c (0 : Fin n→Fin d→ℝ)) (white I) := by
    have hsum := hPull.add (integrable_const (Real.log m))
    have e (z : I→ℝ) : gLog (μ.prod ν) V L 1 0 (w z)+Real.log m =
       cloneGroupTreeNum U F c (0 : Fin n→Fin d→ℝ) z := by rw [hx];ring
    exact hsum.congr (ae_of_all _ e)
  change (∫ w,gLog (μ.prod ν) V L 1 0 w ∂white J)=_
  rw [← sampled_integral hw hMeas]
  simp_rw [hx]
  rw [integral_sub hN (integrable_const _),integral_const,probReal_univ,one_smul]

end SK
end
end
#print axioms SK.clone_true_vector_tree_numerator

/- END EXACT SOURCE SKCloneTrueVectorTreeNumerator.lean -/

/- BEGIN EXACT SOURCE SKCloneFinalGaussianAnneal.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {P I J : Type} [MeasurableSpace P] [Fintype I] [Fintype J]
  {μ : Measure P} [IsProbabilityMeasure μ]

private theorem clone_white_abs_light (a : J) (B : ℝ) :
    lightLog (white J) (fun z=>B*|z a|) := by
  refine light_dom (B:=0) (light_wind (fun j=>if j=a then B else 0))
    (measurable_const.mul (measurable_pi_apply _).abs) ?_
  intro z
  simp [ite_mul,abs_mul,abs_abs]

private theorem clone_white_sum_abs_light (B : J→ℝ) (D : ℝ) :
    lightLog (white J) (fun z=>D+∑ j,B j*|z j|) :=
  light_add (light_const _ _) (light_sum fun j=>clone_white_abs_light j (B j))

/-- Exact annealed partial Gaussian integral with a bounded
history-dependent test. The full dynamic half-self energy is
retained; the dynamics are not dropped or reset. -/
theorem clone_final_gaussian_mean_partition {b : P→ℝ} {H : J→P→ℝ}
    (hb : Tame b) (hH : ∀ j,Tame (H j)) :
    Integrable (fun z=>Real.exp (gLog μ b H 1 0 z)) (white J) ∧
    (∫ z,Real.exp (gLog μ b H 1 0 z) ∂white J) =
      expoZ μ (fun p=>b p+cloneHalfSelf H p) := by
  let E := fun (z : J→ℝ) (p : P)=>Real.exp (gScore b H 1 0 z p)
  have hScore : Measurable (Function.uncurry (fun (z : J→ℝ) (p : P)=>gScore b H 1 0 z p)) := by
    simp only [gScore,Pi.one_apply,one_mul,Pi.zero_apply,zero_mul,add_zero]
    exact (hb.1.comp measurable_snd).add (Finset.measurable_fun_sum _ fun j _=>
      ((measurable_pi_apply j).comp measurable_fst).mul ((hH j).1.comp measurable_snd))
  obtain ⟨D,hD⟩ := hb.2
  choose B hB using fun j=>(hH j).2
  have hE : Integrable (Function.uncurry E) ((white J).prod μ) := by
    have hI := (clone_white_sum_abs_light B D).2 1
    simp only [one_mul] at hI
    refine (hI.comp_fst μ).mono' hScore.exp.aestronglyMeasurable (ae_of_all _ fun x=>?_ )
    change ‖Real.exp (gScore b H 1 0 x.1 x.2)‖≤_
    rw [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp]
    simp only [gScore,Pi.one_apply,one_mul,Pi.zero_apply,zero_mul,add_zero]
    refine add_le_add ((le_abs_self _).trans (hD _)) ?_
    refine Finset.sum_le_sum fun j _=>?_
    calc
      _ ≤ |x.1 j*H j x.2| := le_abs_self _
      _ = |H j x.2| * |x.1 j| := by rw [abs_mul,mul_comm]
      _ ≤ B j * |x.1 j| := mul_le_mul_of_nonneg_right (hB _ _) (abs_nonneg _)
  have hEq (z : J→ℝ) : Real.exp (gLog μ b H 1 0 z) = ∫ p,E z p ∂μ :=
    Real.exp_log (expo_pos (score_tame hb hH 1 0 z))
  simp_rw [hEq]
  refine ⟨hE.integral_prod_left,?_⟩
  rw [integral_integral_swap hE]
  unfold expoZ
  apply integral_congr_ae
  filter_upwards with p
  change (∫ z,Real.exp (gScore b H 1 0 z p) ∂white J) = _
  have e (z : J→ℝ) : gScore b H 1 0 z p=(∑ j,H j p*z j)+b p := by
    simp only [gScore,Pi.one_apply,one_mul,Pi.zero_apply,zero_mul,add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _=>mul_comm _ _
  simp_rw [e]
  rw [white_laplace]
  all_goals (simp only [cloneHalfSelf,cloneGaussianCov,pow_two,add_comm])

/-- Hold the actual static site field fixed and anneal only the
independent final Gaussian dynamic layer. The bound is exact for
every finite branch normalization and all signed same-site tests. -/
theorem clone_raw_final_gaussian_anneal {b : P→ℝ} {F : I→P→ℝ} {H : J→P→ℝ}
    (hb : Tame b) (hF : ∀ i,Tame (F i)) (hH : ∀ j,Tame (H j)) :
    cloneRawValue μ b (Sum.elim F H) ≤
      cloneRawValue μ (fun p=>b p+cloneHalfSelf H p) F := by
  let q (a : I→ℝ) := gScore b F 1 0 a
  have hq (a : I→ℝ) : Tame (q a) := score_tame hb hF 1 0 a
  have hSplit (w : I⊕J→ℝ) :
      gLog μ b (Sum.elim F H) 1 0 w =
        gLog μ (q (w ∘ Sum.inl)) H 1 0 (w ∘ Sum.inr) := by
    unfold gLog expoZ
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    congr 1
    simp only [q,gScore,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      Pi.one_apply,one_mul,Pi.zero_apply,zero_mul,add_zero]
    ring
  let L (z : (I→ℝ)×(J→ℝ)) := gLog μ (q z.1) H 1 0 z.2
  have hAll (z : (I→ℝ)×(J→ℝ)) :
      L z = gLog μ b (Sum.elim F H) 1 0 (Sum.elim z.1 z.2) := by
    rw [hSplit]
    rfl
  have hUnion (a : I⊕J) : Tame (Sum.elim F H a) := by cases a with
    | inl i => exact hF i
    | inr j => exact hH j
  have hMeas : Measurable L := by
    rw [show L=(fun z=>gLog μ b (Sum.elim F H) 1 0 (Sum.elim z.1 z.2)) from funext hAll]
    refine ((g_z_m μ hb hUnion 1 0).log).comp ?_
    apply Measurable.of_eval
    rintro (i|j)
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hInt : Integrable L ((white I).prod (white J)) := by
    apply ((white_pair I J).integrable_comp hMeas.aestronglyMeasurable).mp
    rw [show L ∘ (fun g : I⊕J→ℝ=>(g ∘ Sum.inl,g ∘ Sum.inr)) =
      gLog μ b (Sum.elim F H) 1 0 from funext fun g=>(hSplit g).symm]
    exact g_log_int (μ:=μ) hb hUnion 1 0
  unfold cloneRawValue gValue
  rw [funext hSplit,white_split_int L,integral_prod _ hInt]
  apply integral_mono hInt.integral_prod_left
    (g_log_int (μ:=μ) (tame_add hb (clone_half_self_tame hH)) hF 1 0)
  intro a
  have h₀ := clone_final_gaussian_mean_partition (μ:=μ) (hq a) hH
  have hj := exp_center_le (g_log_int (μ:=μ) (hq a) hH 1 0) h₀.1
  rw [h₀.2] at hj
  have hp := expo_pos (μ:=μ) (tame_add (hq a) (clone_half_self_tame hH))
  have h := Real.exp_le_exp.mp (hj.trans_eq (Real.exp_log hp).symm)
  refine h.trans_eq ?_
  unfold gLog expoZ
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  congr 1
  simp only [q,gScore,Pi.one_apply,one_mul,Pi.zero_apply,zero_mul,add_zero]
  ring

end SK
end
end
#print axioms SK.clone_final_gaussian_mean_partition
#print axioms SK.clone_raw_final_gaussian_anneal

/- END EXACT SOURCE SKCloneFinalGaussianAnneal.lean -/

/- BEGIN EXACT SOURCE SKCloneFinitePhysicalGroupPrice.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n d m : ℕ} {I W : Type} [Fintype I] [Fintype W]

theorem clone_dynamic_group_half_self (hn : 0<n) {β T : ℝ} (hβ : 0<β)
    (u : I→ClockVector) (B : Matrix I I ℝ) (A : Kern)
    (hB : ∀ i j,(∑ c,B c i*B c j)=cloneDynamicClockMatrix u A i j)
    (c : LeafCode m) (k : ℕ) (p : (Fin d→History n)×Fin m) :
    let X := (β^2/2) • cloneFiniteTerminalCenter hβ T u A
    cloneHalfSelf (cloneDynamicField β u B c k) p =
      ∑ a,localMark β (X-(β^2*T/2) • probeMark hβ 0) (p.1 a) := by
  intro X
  have depth : trialDepth k c p.2 p.2=k+1 := by
    unfold trialDepth
    exact Nat.findGreatest_eq (P:=sameStart c p.2 p.2) (by intro j _;rfl)
  rw [cloneHalfSelf,clone_dynamic_field_dot hn β u B A hB c k p p,if_pos depth]
  have mark : X-(β^2*T/2) • probeMark hβ 0=(β^2/2) • cloneDynamicFiniteKernel u A := by
    dsimp [X,cloneFiniteTerminalCenter]
    rw [smul_add,smul_smul]
    rw [show β^2/2*T=β^2*T/2 by ring,add_sub_cancel_left]
  rw [mark]
  simp only [localMark,real_inner_smul_left,← Finset.mul_sum,Qblock]
  ring

/-- Finite original block-fiber upper bound with the true coupled
test at the grouped scalar recursion, not a law assigned to the
fiber. This uses the genuine measured group free prior and all
ordered covariance blocks. -/
theorem clone_finite_physical_group_price {Γ β s ε θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hs : 0≤s) (hε : 0≤ε) (hn : 0<n) (k : ℕ) (t : ℕ→ℝ)
    (ht : t 0=0) (hm : Monotone t) (hT : s≤t k) (hL : t (k+1)=t k)
    (u : I→ClockVector) {A : Kern} (hA : positiveClock A) (r : W→Fin d)
    (w : ℕ→ℝ) (h₀ : ∀ j,0≤w j) (h₁ : ∀ j,w j≤1) (hW : ∀ j,w j≤w (j+1))
    (hE : cloneFreeGroup n (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d (probeMark hβ 0)
        (cloneFiniteTerminalCenter hβ (t k) u A) s) ε)≠0) :
    let ρ := cloneFiniteTerminalCenter hβ (t k) u A
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    let X := (β^2/2) • ρ
    let a := fun j=>β^2*min s (t j)
    let b := fun j=>β^2*(t j-min s (t j))
    let U := clonePhysicalStaticDriver (fun j=>Real.sqrt (a (j+1)-a j))
      (fun j=>Real.sqrt (b (j+1)-b j))
    let R := cloneCompensatorSlope d k β s (probeMark hβ 0) ρ t
    let F := cloneActualTerminalLog Γ β X (t k) θ (clonePhysicalTerminalMonomial β r)
    (n:ℝ)*(∫ g,cloneRestrictedSamplePressure Γ β θ D ε r g ∂disorder n) ≤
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
  let test := fun p : P=>(n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1
  have htest : Tame test := by
    apply tame_mul (tame_const _)
    exact pair_tame ⟨clone_empirical_moment_meas β r,1,clone_empirical_moment_cap hn β r⟩ measurable_fst
  have hY : ∀ j,Tame (Y j) := fun j=>finite_tame (Y j)
  have hS : ∀ j,Tame (S j) := clone_all_static_field_tame β Z W'
  have htrue := clone_true_compensated_restricted_endpoint hΓ hβ hn D ε θ r ν Y hY hE
  obtain ⟨B,hB,hinterp⟩ := clone_finite_tau_group_upper (θ:=θ) hΓ hβ hs hε hn k c t ht hm hT hL u hA r ν hE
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
  let V := fun p : P=>(∑ a,localMark β K (p.1 a))+test p
  have hv : (fun p=>test p+cloneHalfSelf G p) = V := by
    funext p
    dsimp only [V,K,G]
    rw [clone_dynamic_group_half_self hn hβ u B A hB c k p]
    exact add_comm _ _
  rw [hv] at hanneal
  have hnum := clone_true_vector_tree_numerator (k:=k) hΓ hβ hn X (t k) θ r a b c
  have hcost := clone_actual_raw_compensator_price (n:=n) (d:=d) (k:=k) β s (probeMark hβ 0) ρ t c
  change mass+cloneRawValue (μ.prod ν) (fun p=>test (incl p))
      (cloneActualGroupLoad β (fun p : E×Fin m=>p.1.1) Prod.snd Y) =
      (n:ℝ)*(∫ g,cloneRestrictedSamplePressure Γ β θ D ε r g ∂disorder n)+cloneRawValue ν 0 Y at htrue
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
#print axioms SK.clone_dynamic_group_half_self
#print axioms SK.clone_finite_physical_group_price

/- END EXACT SOURCE SKCloneFinitePhysicalGroupPrice.lean -/

/- BEGIN EXACT SOURCE SKClonePhysicalGroupClockCost.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

def clonePhysicalGroupWeight (d k : ℕ) (s : ℝ) (t A : ℕ→ℝ) (j : ℕ) : ℝ :=
  if k≤j then 1 else if t j<s then A j/d else A j

theorem clone_physical_group_weight_bounds (d k : ℕ) (hd : 0<d) (s : ℝ) (t A : ℕ→ℝ)
    (hA : ∀ j,A j∈Icc (0:ℝ) 1) (hMono : Monotone A) (ht : Monotone t) :
    (∀ j,clonePhysicalGroupWeight d k s t A j∈Icc (0:ℝ) 1) ∧
      Monotone (clonePhysicalGroupWeight d k s t A) := by
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hdiv (j : ℕ) : A j/d≤A j := div_le_self (hA j).1 hd1
  have hb (j : ℕ) : clonePhysicalGroupWeight d k s t A j∈Icc (0:ℝ) 1 := by
    unfold clonePhysicalGroupWeight
    by_cases hk : k≤j
    · simp [hk]
    by_cases hj : t j<s
    · simpa only [hk,if_false,hj,if_true] using
        show A j/d∈Icc (0:ℝ) 1 from ⟨div_nonneg (hA j).1 hd0.le,(hdiv j).trans (hA j).2⟩
    · simpa only [hk,if_false,hj] using hA j
  refine ⟨hb,?_⟩
  intro i j hij
  by_cases hk : k≤j
  · simpa only [clonePhysicalGroupWeight,hk,if_true] using (hb i).2
  have hi : ¬ (k ≤ i) := fun h=>hk (h.trans hij)
  simp only [clonePhysicalGroupWeight,hi,hk,if_false]
  by_cases hj : t j<s
  · rw [if_pos hj,if_pos ((ht hij).trans_lt hj)]
    exact div_le_div_of_nonneg_right (hMono hij) hd0.le
  rw [if_neg hj]
  by_cases h : t i<s
  · exact (show (if t i<s then A i/d else A i)≤A i by rw [if_pos h];exact hdiv i).trans (hMono hij)
  · rw [if_neg h]
    exact hMono hij

/-- Exact finite compensation reduction from every physical ordered
group block to the printed scalar coefficient. The mesh genuinely
contains the split; zero-length cells and the final unit-power
jump are retained explicitly. -/
theorem clone_physical_group_cost_exact {β s : ℝ} (d k : ℕ) (hd : 0<d)
    (P ρ : Kern) (hP : ‖P‖=1) (t A : ℕ→ℝ)
    (ht : t 0=0) (hs : 0≤s) (hT : s≤t k) (hρ : t k≤‖ρ‖) (hm : Monotone t)
    (hmesh : ∀ j<k,t (j+1)≤s ∨ s≤t j) :
    (∑ j∈Finset.range (k+1),clonePhysicalGroupWeight d k s t A j*
      (cloneCompensatorSlope d k β s P ρ t j)^2/2) =
      (∑ j∈Finset.range k,(d:ℝ)*β^2*A j*((t (j+1))^2-(t j)^2)/4)+
        (d:ℝ)*β^2*(‖ρ‖^2-(t k)^2)/4 := by
  have hC := clone_comp_profile_mono 1 d k β s P ρ t ht hs hP hT hρ hm
  have sq (j : ℕ) : (cloneCompensatorSlope d k β s P ρ t j)^2 =
      cloneCompProfile 1 d k β s P ρ t (j+1)-cloneCompProfile 1 d k β s P ρ t j := by
    exact Real.sq_sqrt (sub_nonneg.mpr (hC (Nat.le_succ j)))
  rw [Finset.sum_range_succ]
  have hlast :
      clonePhysicalGroupWeight d k s t A k*(cloneCompensatorSlope d k β s P ρ t k)^2/2 =
        (d:ℝ)*β^2*(‖ρ‖^2-(t k)^2)/4 := by
    rw [sq]
    simp only [clonePhysicalGroupWeight,le_refl,if_true,cloneCompProfile,
      show ¬k+1≤k by omega,Nat.cast_one,one_mul,if_false]
    rw [clone_group_terminal_trace d P ρ hP,clone_group_path_as_trace d P hP,min_eq_left hT]
    ring
  rw [hlast]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h : j<k := Finset.mem_range.mp hj
  rw [sq]
  simp only [clonePhysicalGroupWeight,h.not_ge,if_false,cloneCompProfile,
    show j+1≤k by omega,h.le,if_true,Nat.cast_one,one_mul]
  by_cases h' : t j<s
  · rw [if_pos h']
    have hs' : t (j+1)≤s := (hmesh j h).resolve_right h'.not_ge
    exact clone_group_compensate_below d hd P hP β s (t j) (t (j+1)) (A j) h'.le hs'
  · rw [if_neg h']
    exact clone_group_compensate_above d P hP β s (t j) (t (j+1)) (A j)
      (le_of_not_gt h') ((le_of_not_gt h').trans (hm (Nat.le_succ j)))

end SK
end
end
#print axioms SK.clone_physical_group_weight_bounds
#print axioms SK.clone_physical_group_cost_exact

/- END EXACT SOURCE SKClonePhysicalGroupClockCost.lean -/
