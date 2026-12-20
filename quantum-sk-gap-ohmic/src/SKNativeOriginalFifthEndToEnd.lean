module

public import SKOriginalContinuousGaussianForce
public import SKFockPhysicalForceGraphMaps
public import SKFockBoundedPhysicalMultiplier
public import SKOriginalSpinWeyl
public import SKFockSpatialCubicDominated
public import SKFockGroundFifthLineExact
public import SKFockOneRootPhysicalForce
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import SKFockBareCenteredKernelDom
public import SKFockCubicTiltPathObservable
public import SKFockGaussianCubicClipError
public import SKFockSourceCalendarForceLaw
public import SKFockBoundedPhysicalCalendarMark
public import SKFockBoundedSingleGibbs
public import SKFockCubicClipLimit
public import SKFockRootedRingSpectralReflection
public import SKFockCubicWrappedClock
public import SKOriginalCenteredClockTwoPin
public import SKColdFixedBathPhysicalLimit
public import SKFockCubicNaturalPair
public import SKFockCubicTripleConvergence
public import SKFockFifthCanonicalReceiver
public import SKFockCutoffThirdLimitExact
public import SKFockCubicBareFirst
public import SKFockPhysicalFixedPointThirdWard
public import SKNativeColdCompactSpectra
public import SKNativeDeficitPhysicalExclusion

@[expose] public section


-- SOURCE: SKFockSpatialCoherentCoordinate.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Set Filter MeasureTheory Finset SKFock
open scoped ENNReal InnerProductSpace lp

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem single_spatial_pair_gram {Ω : ℝ} (hΩ : 0<Ω) (z w : ℝ) :
    (∫ x,singleSpatialTest Ω z x*singleSpatialTest Ω w x)=Real.exp (z*w) := by
  rw [←normalizedSpatialCoherent_inner Ω hΩ,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [singleSpatial_repr hΩ z,singleSpatial_repr hΩ w] with x hz hw
  rw [Real.inner_apply,hz,hw]

private theorem real_space_coordinate_split (Ω v x : J→ℝ) (j : J) :
    finiteSpatialTest Ω v x =
      singleSpatialTest (Ω j) (v j) (x j) *
        ∏ k∈Finset.univ.erase j,singleSpatialTest (Ω k) (v k) (x k) := by
  unfold finiteSpatialTest
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

/-- Exact Cartesian position matrix element on one mode, in the physical
coordinate normalization (a+a†)=√(2Ω)Q. -/
theorem finite_spatial_coordinate_gram {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (a b : J→ℝ) (j : J) :
    (∫ x, (Real.sqrt (2*Ω j)*x j)*
      (finiteSpatialTest Ω a x*finiteSpatialTest Ω b x)) =
      (a j+b j)*Real.exp (∑ k,a k*b k) := by
  let u (k : J) (x : ℝ) := singleSpatialTest (Ω k) (a k) x*singleSpatialTest (Ω k) (b k) x
  let v (k : J) (x : ℝ) := if k=j then x*u k x else u k x
  have hv (x : J→ℝ) : (∏ k,v k (x k))=x j*(finiteSpatialTest Ω a x*finiteSpatialTest Ω b x) := by
    unfold finiteSpatialTest
    rw [←Finset.prod_mul_distrib,←Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [v,if_true,u]
    have hprod : (∏ k∈Finset.univ.erase j,(if k=j then x k *
        (singleSpatialTest (Ω k) (a k) (x k)*singleSpatialTest (Ω k) (b k) (x k))
        else singleSpatialTest (Ω k) (a k) (x k)*singleSpatialTest (Ω k) (b k) (x k))) =
        ∏ k∈Finset.univ.erase j,singleSpatialTest (Ω k) (a k) (x k)*singleSpatialTest (Ω k) (b k) (x k) :=
      Finset.prod_congr rfl (fun k hk=>if_neg (Finset.mem_erase.mp hk).1)
    rw [hprod]
    ring
  have hI : (∫ x : J→ℝ,∏ k,v k (x k)) =
      ((a j+b j)/Real.sqrt (2*Ω j))*Real.exp (∑ k,a k*b k) := by
    rw [integral_fintype_prod_volume_eq_prod]
    have hTerm (k : J) : (∫ x,v k x) =
        (if k=j then (a j+b j)/Real.sqrt (2*Ω j) else 1)*Real.exp (a k*b k) := by
      by_cases h : k=j
      · subst k
        simpa only [v,u,if_true] using normalized_spatial_coordinate_gram (hΩ j) (a j) (b j)
      · simpa only [v,u,if_neg h,one_mul] using single_spatial_pair_gram (hΩ k) (a k) (b k)
    simp_rw [hTerm,Finset.prod_mul_distrib,←Real.exp_sum]
    simp
  have hS : Real.sqrt (2*Ω j)≠0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hΩ j))).ne'
  calc
    _ = ∫ x : J→ℝ,Real.sqrt (2*Ω j)*(∏ k,v k (x k)) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x=>
        (mul_assoc (Real.sqrt (2*Ω j)) (x j)
          (finiteSpatialTest Ω a x*finiteSpatialTest Ω b x)).trans
          (congrArg ((Real.sqrt (2*Ω j))*·) (hv x).symm))
    _ = _ := by
      rw [integral_const_mul,hI]
      field_simp [hS]

private theorem singleSpatialTest_completed {Ω : ℝ} (hΩ : 0<Ω) (z x : ℝ) :
    singleSpatialTest Ω z x = spatialCoherentScale Ω *
      Real.exp (-Ω*x^2/2+Real.sqrt (2*Ω)*z*x-z^2/2) := by
  let a := oscillatorCoordinateScale Ω
  have ha : 0<a := by dsimp [a,oscillatorCoordinateScale]; positivity
  have hsq : a^2=Ω/2 := by
    exact Real.sq_sqrt (by linarith)
  have hD : Real.sqrt (2*Ω)=2*a := by
    unfold a oscillatorCoordinateScale
    rw [show 2*Ω=4*(Ω/2) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  unfold singleSpatialTest coherentTest
  congr 1
  rw [hD]
  congr 1
  change -Ω*x^2/2+Ω*x*(z/a)-Ω*(z/a)^2/4=
    -Ω*x^2/2+2*a*z*x-z^2/2
  have hΩ' : Ω=2*a^2 := by linarith
  rw [hΩ']
  field_simp [ha.ne']
  ring

private theorem scalar_spatial_exp_shift {Ω : ℝ} (hΩ : 0<Ω) (z t x : ℝ) :
    Real.exp (t*Real.sqrt (2*Ω)*x)*singleSpatialTest Ω z x =
      Real.exp (z*t+t^2/2)*singleSpatialTest Ω (z+t) x := by
  rw [singleSpatialTest_completed hΩ,singleSpatialTest_completed hΩ]
  rw [mul_left_comm _ (spatialCoherentScale Ω),mul_left_comm _ (spatialCoherentScale Ω),
    ←Real.exp_add,←Real.exp_add]
  congr 2
  ring

private theorem finite_spatial_exp_shift {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (z : J→ℝ) (j : J) (t : ℝ) (x : J→ℝ) :
    Real.exp (t*Real.sqrt (2*Ω j)*x j)*finiteSpatialTest Ω z x =
      Real.exp (z j*t+t^2/2)*finiteSpatialTest Ω (Function.update z j (z j+t)) x := by
  rw [real_space_coordinate_split Ω z x j,
    real_space_coordinate_split Ω (Function.update z j (z j+t)) x j,
    Function.update_self,←mul_assoc,scalar_spatial_exp_shift (hΩ j)]
  have hp : (∏ k∈Finset.univ.erase j,singleSpatialTest (Ω k)
      (Function.update z j (z j+t) k) (x k)) =
      ∏ k∈Finset.univ.erase j,singleSpatialTest (Ω k) (z k) (x k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hp,mul_assoc]

private def physicalModeCoherentTest (Ω z : J→ℝ) (j : J) (x : J→ℝ) : ℝ :=
  (Real.sqrt (2*Ω j)*x j)*finiteSpatialTest Ω z x

private theorem spatial_coherent_exp_mode_bound {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (z : J→ℝ) (j : J) : MemLp (physicalModeCoherentTest Ω z j) 2 volume := by
  have hMeas : AEStronglyMeasurable (physicalModeCoherentTest Ω z j) volume := by
    unfold physicalModeCoherentTest
    exact (((measurable_pi_apply j).const_mul _).aestronglyMeasurable).mul
      (finiteSpatial_memLp hΩ z).aestronglyMeasurable
  let t (x : J→ℝ) := Real.sqrt (2*Ω j)*x j
  let p := Function.update z j (z j+1)
  let n := Function.update z j (z j+(-1))
  apply (((finiteSpatial_memLp hΩ p).const_mul (Real.exp (z j+1/2))).add
    ((finiteSpatial_memLp hΩ n).const_mul (Real.exp (-z j+1/2)))).mono' hMeas
  exact ae_of_all _ (fun x=>by
    have hFpos : 0≤finiteSpatialTest Ω z x := by
      unfold finiteSpatialTest singleSpatialTest coherentTest spatialCoherentScale
      exact Finset.prod_nonneg (fun k _=>mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
    have hp' : Real.exp (t x)*finiteSpatialTest Ω z x=
        Real.exp (z j+1/2)*finiteSpatialTest Ω p x := by
      simpa only [t,p,one_mul,mul_one,one_pow] using finite_spatial_exp_shift hΩ z j 1 x
    have hn' : Real.exp (-t x)*finiteSpatialTest Ω z x=
        Real.exp (-z j+1/2)*finiteSpatialTest Ω n x := by
      simpa only [t,n,neg_one_mul,mul_neg_one,neg_sq,one_pow,neg_mul,one_mul] using
        finite_spatial_exp_shift hΩ z j (-1) x
    have hy : |t x|≤Real.exp (t x)+Real.exp (-t x) := by
      rcases le_or_gt 0 (t x) with h|h
      · rw [abs_of_nonneg h]
        linarith [Real.add_one_le_exp (t x),Real.exp_pos (-t x)]
      · rw [abs_of_neg h]
        linarith [Real.add_one_le_exp (-t x),Real.exp_pos (t x)]
    change ‖t x*finiteSpatialTest Ω z x‖≤Real.exp (z j+1/2)*finiteSpatialTest Ω p x+
      Real.exp (-z j+1/2)*finiteSpatialTest Ω n x
    rw [norm_mul,Real.norm_eq_abs (t x),Real.norm_of_nonneg hFpos,←hp',←hn',←add_mul]
    exact mul_le_mul_of_nonneg_right hy hFpos)

omit [Fintype J] [DecidableEq J] in
private theorem original_spin_slice_inner (s : Bool) (u : Fock J) (v : FiniteBathFock J) :
    ⟪originalSpinSlice s u,v⟫_ℝ=⟪u,originalSpinPlace s v⟫_ℝ := by
  have h := congrArg (fun w : Fock J => ⟪w,originalSpinPlace s v⟫_ℝ)
    (originalSpinPlace_decomposition u).symm
  rw [inner_add_left,originalSpinPlace_inner,originalSpinPlace_inner] at h
  cases s <;> simpa using h.symm

def originalSpinSliceLinear (s : Bool) : Fock J→ₗ[ℝ] FiniteBathFock J where
  toFun := originalSpinSlice s
  map_add' u v := by
    apply lp.ext
    funext q
    change originalSpinSlice s (u+v) q=(originalSpinSlice s u+originalSpinSlice s v) q
    rw [lp.coeFn_add]
    change (u+v) (s,q)=u (s,q)+v (s,q)
    rw [lp.coeFn_add]
    rfl
  map_smul' a u := by
    apply lp.ext
    funext q
    change originalSpinSlice s (a • u) q=(a • originalSpinSlice s u) q
    rw [lp.coeFn_smul]
    change (a • u) (s,q)=a*u (s,q)
    rw [lp.coeFn_smul]
    rfl

omit [Fintype J] [DecidableEq J] in
private theorem originalSpinSlice_norm_le (s : Bool) (u : Fock J) : ‖originalSpinSlice s u‖≤‖u‖ := by
  let f := originalSpinSlice false u
  let t := originalSpinSlice true u
  have he : ‖u‖^2=‖f‖^2+‖t‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←originalSpinPlace_decomposition u,inner_add_left,
      inner_add_right,inner_add_right,originalSpinPlace_inner,originalSpinPlace_inner,
      originalSpinPlace_inner,originalSpinPlace_inner]
    simp only [if_true,Bool.false_eq_true,Bool.true_eq_false,if_false,zero_add,add_zero,
      real_inner_self_eq_norm_sq,f,t]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [he]
  cases s
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

def originalWardSpinSliceL (s : Bool) : Fock J→L[ℝ] FiniteBathFock J :=
  (originalSpinSliceLinear s).mkContinuous 1 (fun u=>by
    change ‖originalSpinSlice s u‖≤1*‖u‖
    rw [one_mul]
    exact originalSpinSlice_norm_le s u)

omit [Fintype J] [DecidableEq J] in
theorem originalWardSpinSliceL_at (s : Bool) (u : Fock J) :
    originalWardSpinSliceL s u=originalSpinSlice s u := rfl

omit [DecidableEq J] in
private theorem originalSlice_coherent (s r : Bool) (z : J→ℝ) :
    originalSpinSlice s (originalCoherentSection r z) =
      (if s=r then (1:ℝ) else 0) • finiteFockCoherent z := by
  apply lp.ext
  funext q
  rw [originalSpinSlice_at,originalCoherent_coeff,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    finiteFockCoherent_at]

/-- The exact original finite-bath coherent coordinate matrix, using
only the genuine unchanged Bool slices (no product spin-space trial). -/
theorem actual_mode_multiplication_on_spin_slice_coherent {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (s r : Bool) (z : J→ℝ) (j : J) :
    U (originalSpinSlice s (createOn Ω hΩ j (originalCoherentDom hΩ r z)+
      destroyOn Ω hΩ j (originalCoherentDom hΩ r z))) =ᵐ[volume]
      (fun x=>(Real.sqrt (2*Ω j)*x j)*U (originalSpinSlice s (originalCoherentSection r z)) x) := by
  let m : FiniteBathSpatial J := (spatial_coherent_exp_mode_bound hΩ z j).toLp _
  let e := createOn Ω hΩ j (originalCoherentDom hΩ r z)+destroyOn Ω hΩ j (originalCoherentDom hΩ r z)
  let δ : ℝ := if s=r then 1 else 0
  let v := U (originalSpinSlice s e)-δ • m
  have H (a : J→ℝ) : ⟪m,finiteSpatialLp hΩ a⟫_ℝ = (a j+z j)*Real.exp (∑ k,a k*z k) := by
    rw [←finite_spatial_coordinate_gram hΩ a z j,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(spatial_coherent_exp_mode_bound hΩ z j).coeFn_toLp,
      finiteSpatialLp_ae hΩ a] with p hm ha
    change ⟪m p,finiteSpatialLp hΩ a p⟫_ℝ = _
    rw [Real.inner_apply,hm,ha]
    unfold physicalModeCoherentTest
    ring
  have hGram (a : J→ℝ) : ⟪v,finiteSpatialLp hΩ a⟫_ℝ=0 := by
    unfold v
    rw [inner_sub_left,real_inner_smul_left,H,←hU a,U.inner_map_map,original_spin_slice_inner,
      show originalSpinPlace s (finiteFockCoherent a)=originalCoherentSection s a by rfl,
      show ⟪e,originalCoherentSection s a⟫_ℝ=⟪originalCoherentSection s a,e⟫_ℝ
        from real_inner_comm _ _]
    unfold e
    rw [original_coherent_create_destroy_inner hΩ j s r a z]
    unfold δ
    ring
  have horth (a : J→ℝ) : (∫ x,v x*finiteSpatialTest Ω a x)=0 := by
    have h := hGram a
    rw [L2.inner_def] at h
    rw [←h]
    apply integral_congr_ae
    filter_upwards [finiteSpatialLp_ae hΩ a] with p hp
    rw [Real.inner_apply,hp,mul_comm]
  have hv : v=0 := by
    apply Lp.ext
    exact (finiteSpatial_total hΩ (Lp.memLp v) horth).trans (Lp.coeFn_zero ℝ 2 volume).symm
  have hEq : U (originalSpinSlice s e)=δ • m := sub_eq_zero.mp hv
  rw [hEq,originalSlice_coherent,map_smul,hU]
  filter_upwards [(spatial_coherent_exp_mode_bound hΩ z j).coeFn_toLp,
    Lp.coeFn_smul δ m,Lp.coeFn_smul δ (finiteSpatialLp hΩ z),finiteSpatialLp_ae hΩ z]
      with x hm hXm hXc hZ
  change (δ • m) x=(Real.sqrt (2*Ω j)*x j)*(δ • finiteSpatialLp hΩ z) x
  rw [hXm,hXc]
  change δ*m x=(Real.sqrt (2*Ω j)*x j)*(δ*finiteSpatialLp hΩ z x)
  rw [hm,hZ]
  unfold physicalModeCoherentTest
  ring

def actualOriginalBathCoordinate (Ω g : J→ℝ) (x : J→ℝ) : ℝ :=
  ∑ j,g j*(Real.sqrt (2*Ω j)*x j)

theorem actual_bath_multiplication_on_spin_slice_coherent {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (g : J→ℝ) (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (s r : Bool) (z : J→ℝ) :
    U (originalSpinSlice s (wardBathField Ω hΩ g (originalCoherentDom hΩ r z))) =ᵐ[volume]
      (fun x=>actualOriginalBathCoordinate Ω g x*U (originalSpinSlice s (originalCoherentSection r z)) x) := by
  let e (j : J) := createOn Ω hΩ j (originalCoherentDom hΩ r z)+
    destroyOn Ω hΩ j (originalCoherentDom hΩ r z)
  let T : Fock J→ₗ[ℝ] FiniteBathSpatial J := U.toLinearEquiv.toLinearMap.comp (originalSpinSliceLinear s)
  have hJ (j : J) : ∀ᵐ x ∂volume,(g j • T (e j)) x =
      g j*((Real.sqrt (2*Ω j)*x j)*T (originalCoherentSection r z) x) := by
    filter_upwards [actual_mode_multiplication_on_spin_slice_coherent hΩ U hU s r z j,
      Lp.coeFn_smul (g j) (T (e j))] with x hx hs
    change (g j • T (e j)) x=g j*T (e j) x at hs
    rw [hs]
    exact congrArg (fun a : ℝ=>g j*a) hx
  have hm : ∀ᵐ x ∂volume,∀ j,(g j • T (e j)) x =
      g j*((Real.sqrt (2*Ω j)*x j)*T (originalCoherentSection r z) x) := ae_all_iff.mpr hJ
  unfold wardBathField
  change T (∑ j,g j • e j) =ᵐ[volume] _
  rw [map_sum]
  simp_rw [map_smul]
  filter_upwards [hm,Lp.coeFn_finsetSum Finset.univ (fun j=>g j • T (e j))] with x hx hsum
  change (∑ j,g j • T (e j)) x=actualOriginalBathCoordinate Ω g x*T (originalCoherentSection r z) x
  simp only [Finset.sum_apply] at hsum
  rw [hsum,actualOriginalBathCoordinate,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hx j]
  ring

/-- Exact unbounded original bath field on the whole true number domain,
expressed in either genuine physical spin slice. -/
theorem original_bath_field_exact_spin_slice {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (g : J→ℝ) (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (s : Bool) (u : bathDomain Ω) :
    U (originalSpinSlice s (wardBathField Ω hΩ g u)) =ᵐ[volume]
      (fun x=>actualOriginalBathCoordinate Ω g x*U (originalSpinSlice s u.1) x) := by
  let W : Fock J→L[ℝ] FiniteBathSpatial J :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp (originalWardSpinSliceL s)
  exact original_force_multiplier_of_coherent_core hΩ g W _
    (fun r z=>actual_bath_multiplication_on_spin_slice_coherent hΩ g U hU s r z) u

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.finite_spatial_coordinate_gram
#print axioms SK.PhysicalRenewal.Mehl.original_bath_field_exact_spin_slice
end

-- SOURCE: SKFockActualSliceExteriorMark.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Set Filter MeasureTheory Finset SKFock
open scoped InnerProductSpace lp

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem originalWardSpinSliceL_norm_le (s : Bool) :
    ‖(originalWardSpinSliceL s : Fock J→L[ℝ] FiniteBathFock J)‖≤1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [Fintype J] [DecidableEq J] in
theorem originalWardSpinPlaceL_norm_le (s : Bool) :
    ‖(originalSpinPlaceL s : FiniteBathFock J→L[ℝ] Fock J)‖≤1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

def originalPhysicalSliceMarker
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (M : Bool→FiniteBathSpatial J→L[ℝ] FiniteBathSpatial J) : Fock J→L[ℝ] Fock J :=
  ∑ s : Bool,(originalSpinPlaceL s).comp
    (U.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((M s).comp (U.toLinearIsometry.toContinuousLinearMap.comp (originalWardSpinSliceL s))))

omit [Fintype J] [DecidableEq J] in
private theorem originalWardSpinSliceL_place (s r : Bool) (u : FiniteBathFock J) :
    originalWardSpinSliceL s (originalSpinPlace r u)=if s=r then u else 0 := by
  rw [originalWardSpinSliceL_at]
  by_cases h : s=r
  · subst r
    rw [if_pos rfl,originalSpinSlice_place]
  · rw [if_neg h]
    apply lp.ext
    funext q
    rw [originalSpinSlice_at,originalSpinPlace_at,if_neg h]
    rfl

omit [DecidableEq J] in
/-- The bounded exterior mark is the actual multiplication in each
original spin block; it does not change the spin or the bath dynamics. -/
theorem originalPhysicalSliceMarker_action
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (M : Bool→FiniteBathSpatial J→L[ℝ] FiniteBathSpatial J)
    (s : Bool) (u : FiniteBathFock J) :
    originalPhysicalSliceMarker U M (originalSpinPlace s u)=originalSpinPlace s (U.symm (M s (U u))) := by
  unfold originalPhysicalSliceMarker
  rw [_root_.sum_apply,Finset.sum_eq_single s]
  · simp only [ContinuousLinearMap.comp_apply,originalWardSpinSliceL_place,if_true,
      LinearIsometryEquiv.coe_toLinearIsometry,LinearIsometry.coe_toContinuousLinearMap,
      originalSpinPlaceL_apply]
  · intro r _ hr
    simp only [ContinuousLinearMap.comp_apply,originalWardSpinSliceL_place,if_neg hr,map_zero]
  · simp

omit [DecidableEq J] in
theorem originalPhysicalSliceMarker_norm_le
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (M : Bool→FiniteBathSpatial J→L[ℝ] FiniteBathSpatial J)
    (hM : ∀ s,‖M s‖≤1/2) : ‖originalPhysicalSliceMarker U M‖≤1 := by
  let U1 := U.toLinearIsometry.toContinuousLinearMap
  let U2 := U.symm.toLinearIsometry.toContinuousLinearMap
  have hU1 : ‖U1‖≤1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hU2 : ‖U2‖≤1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hb (s : Bool) : ‖(originalSpinPlaceL s).comp
      (U2.comp ((M s).comp (U1.comp (originalWardSpinSliceL s))))‖≤1/2 := by
    have hg : ‖U1.comp (originalWardSpinSliceL s)‖≤1 :=
      ((U1.opNorm_comp_le _).trans (mul_le_mul hU1 (originalWardSpinSliceL_norm_le s)
        (norm_nonneg _) zero_le_one)).trans_eq (one_mul _)
    have h₁ : ‖(M s).comp (U1.comp (originalWardSpinSliceL s))‖≤1/2 :=
      (((M s).opNorm_comp_le _).trans (mul_le_mul (hM s) hg (norm_nonneg _) (by norm_num))).trans_eq
        (mul_one _)
    have h₂ : ‖U2.comp ((M s).comp (U1.comp (originalWardSpinSliceL s)))‖≤1/2 :=
      ((U2.opNorm_comp_le _).trans (mul_le_mul hU2 h₁ (norm_nonneg _) zero_le_one)).trans_eq (one_mul _)
    exact (((originalSpinPlaceL s).opNorm_comp_le _).trans
      (mul_le_mul (originalWardSpinPlaceL_norm_le s) h₂ (norm_nonneg _) zero_le_one)).trans_eq (one_mul _)
  unfold originalPhysicalSliceMarker
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _=>hb s)).trans_eq ?_)
  norm_num [Fintype.sum_bool]

/-- Continuous bounded clipping of the literal ZB³ coordinate. Clip
before cubing, preserving the true sign and exact interior. Division by
the explicit positive constant permits the norm-one ordered trace. -/
def physicalOriginalCubicClip (Ω g : J→ℝ) (R : ℝ) (s : Bool) (x : J→ℝ) : ℝ :=
  physicalSpinSign s*(max (-R) (min R (actualOriginalBathCoordinate Ω g x)))^3/
    (2*(1+R^3))

omit [DecidableEq J] in
theorem physicalOriginalCubicClip_continuous (Ω g : J→ℝ) (R : ℝ) (s : Bool) :
    Continuous (physicalOriginalCubicClip Ω g R s) := by
  unfold physicalOriginalCubicClip actualOriginalBathCoordinate
  fun_prop

omit [DecidableEq J] in
theorem physicalOriginalCubicClip_measurable (Ω g : J→ℝ) (R : ℝ) (s : Bool) :
    Measurable (physicalOriginalCubicClip Ω g R s) :=
  (physicalOriginalCubicClip_continuous Ω g R s).measurable

omit [DecidableEq J] in
theorem physicalOriginalCubicClip_bound (Ω g : J→ℝ) {R : ℝ} (hR : 0<R)
    (s : Bool) (x : J→ℝ) : |physicalOriginalCubicClip Ω g R s x|≤1/2 := by
  unfold physicalOriginalCubicClip
  have hs : |physicalSpinSign s|=1 := by cases s <;> norm_num [physicalSpinSign]
  have hr : 0<2*(1+R^3) := by positivity
  have hclip : |max (-R) (min R (actualOriginalBathCoordinate Ω g x))|≤R :=
    abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  rw [abs_div,abs_mul,hs,one_mul,abs_pow,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  have hP := pow_le_pow_left₀ (abs_nonneg _) hclip 3
  linarith

def originalBoundedCubicOperator (Ω g : J→ℝ) {R : ℝ} (hR : 0<R)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J) : Fock J→L[ℝ] Fock J :=
  originalPhysicalSliceMarker U (fun s=>boundedCoordinateMul (physicalOriginalCubicClip Ω g R s)
    (physicalOriginalCubicClip_measurable Ω g R s) (1/2) (by norm_num)
      (physicalOriginalCubicClip_bound Ω g hR s))

omit [DecidableEq J] in
theorem originalBoundedCubicOperator_norm_le (Ω g : J→ℝ) {R : ℝ} (hR : 0<R)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J) :
    ‖originalBoundedCubicOperator Ω g hR U‖≤1 :=
  originalPhysicalSliceMarker_norm_le U _ (fun s=>
    bounded_coordinate_mul_norm_le _ _ _ (by norm_num) (physicalOriginalCubicClip_bound Ω g hR s))

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.originalPhysicalSliceMarker_action
#print axioms SK.PhysicalRenewal.Mehl.originalBoundedCubicOperator_norm_le
end

-- SOURCE: SKFockGroundCubicUnclip.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set SKFock
open scoped BigOperators Topology InnerProductSpace lp

variable {I J : Type*} [Fintype J] [DecidableEq J]

private theorem wardPowerTwoField_eq {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (u : bathDomain Ω) (h : PowerDomain 2 (rawWardB g u.1)) :
    (powerTwoInDomain Ω hΩ (rawWardB g u.1) h : Fock J) = wardBathField Ω hΩ g u := by
  apply lp.ext
  funext p
  exact rawWardB_exact Ω hΩ g u p

/-- Iteration of the exact closed original coordinate graph on the full
original eigenvector number domain, so all three unbounded multipliers
really are the same spatial B. -/
theorem original_eigen_cubic_physical_slice {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (ell : ℝ) (u : bathDomain Ω)
    (he : coupled Ω hΩ Γ g u=ell • u.1)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) (s : Bool) :
    U (originalSpinSlice s (originalEigenBathCube Ω hΩ Γ g ell u he)) =ᵐ[volume]
      fun x=>actualOriginalBathCoordinate Ω g x ^3 * U (originalSpinSlice s u.1) x := by
  let h0 := original_eigenvector_all_half_powers Ω hΩ Γ g ell u he 5
  let B := rawWardB g
  let b1 := powerTwoInDomain Ω hΩ (B u.1)
    (powerDomain_mono (by decide : 2≤4) (rawWardB_power g h0))
  let b2 := powerTwoInDomain Ω hΩ (B (B u.1))
    (powerDomain_mono (by decide : 2≤3) (rawWardB_power g (rawWardB_power g h0)))
  let b3 := originalEigenBathCube Ω hΩ Γ g ell u he
  have he1 : (b1:Fock J)=wardBathField Ω hΩ g u := wardPowerTwoField_eq hΩ g u _
  have he2 : (b2:Fock J)=wardBathField Ω hΩ g b1 := wardPowerTwoField_eq hΩ g b1 _
  have he3 : (b3:Fock J)=wardBathField Ω hΩ g b2 := wardPowerTwoField_eq hΩ g b2 _
  have hl (v : bathDomain Ω) := original_bath_field_exact_spin_slice hΩ g U hU s v
  filter_upwards [hl u,hl b1,hl b2] with x h1 h2 h3
  rw [←he1] at h1
  rw [←he2] at h2
  rw [←he3] at h3
  change U (originalSpinSlice s b3.1) x = _
  rw [h3,h2,h1]
  ring

omit [Fintype J] [DecidableEq J] in
private theorem original_spinZ_place (s : Bool) (v : FiniteBathFock J) :
    spinZ (originalSpinPlace s v)=physicalSpinSign s • originalSpinPlace s v := by
  apply lp.ext
  funext p
  rcases p with ⟨r,q⟩
  rw [spinZ_at,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,originalSpinPlace_at]
  by_cases hr : r=s
  · subst r
    cases s <;> simp [spinSign,physicalSpinSign]
  · rw [if_neg hr,mul_zero,mul_zero]

omit [DecidableEq J] in
private theorem original_cubic_bounded_spin_diag {Ω : J→ℝ} (g : J→ℝ)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J) (R : ℝ) (hR : 0<R)
    (v : Fock J) :
    (2*(1+R^3))*⟪v,originalBoundedCubicOperator Ω g hR U v⟫_ℝ =
      ∑ s : Bool,physicalSpinSign s*(∫ x,physicalCubicClipValue R (actualOriginalBathCoordinate Ω g x)*
        (U (originalSpinSlice s v) x)^2) := by
  let v0 := originalSpinSlice false v
  let v1 := originalSpinSlice true v
  let Y := originalBoundedCubicOperator Ω g hR U
  let q := physicalOriginalCubicClip Ω g R
  let M (s : Bool) := boundedCoordinateMul (μ:=volume) (q s) (physicalOriginalCubicClip_measurable Ω g R s)
    (1/2) (by norm_num) (physicalOriginalCubicClip_bound Ω g hR s)
  let d := 2*(1+R^3)
  have hd : 0<d := by dsimp [d]; positivity
  have hy (s : Bool) (w : FiniteBathFock J) :
      Y (originalSpinPlace s w)=originalSpinPlace s (U.symm (M s (U w))) :=
    originalPhysicalSliceMarker_action U _ s w
  have hS (s : Bool) (w : FiniteBathFock J) :
      d*⟪w,U.symm (M s (U w))⟫_ℝ=
        physicalSpinSign s*(∫ x,physicalCubicClipValue R (actualOriginalBathCoordinate Ω g x)*(U w x)^2) := by
    have h := U.inner_map_map w (U.symm (M s (U w)))
    rw [U.apply_symm_apply] at h
    rw [←h,MeasureTheory.L2.inner_def,←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [bounded_coordinate_mul_ae (q s)
      (physicalOriginalCubicClip_measurable Ω g R s) (1/2) (by norm_num)
      (physicalOriginalCubicClip_bound Ω g hR s) (U w)] with x hx
    rw [hx]
    change d*((q s x*U w x) * U w x)=
      physicalSpinSign s*(physicalCubicClipValue R (actualOriginalBathCoordinate Ω g x)*(U w x)^2)
    unfold q physicalOriginalCubicClip physicalCubicClipValue
    change d*(physicalSpinSign s*(max (-R) (min R (actualOriginalBathCoordinate Ω g x)))^3 /
      d * U w x * U w x)=_
    field_simp [hd.ne']
  change d*⟪v,Y v⟫_ℝ=_
  rw [Fintype.sum_bool,add_comm]
  change _=physicalSpinSign false*(∫ x,physicalCubicClipValue R (actualOriginalBathCoordinate Ω g x)*
      (U v0 x)^2)+physicalSpinSign true*(∫ x,physicalCubicClipValue R
      (actualOriginalBathCoordinate Ω g x)*(U v1 x)^2)
  rw [←hS false v0,←hS true v1,←mul_add]
  congr 1
  rw [←originalSpinPlace_decomposition v,map_add,hy,hy,inner_add_left,
    inner_add_right,inner_add_right,originalSpinPlace_inner,originalSpinPlace_inner,
    originalSpinPlace_inner,originalSpinPlace_inner]
  simp [v0,v1]

omit [DecidableEq J] in
private theorem original_cubic_ground_spin_inner
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J) (v w : Fock J) :
    ⟪spinZ v,w⟫_ℝ = ∑ s : Bool,physicalSpinSign s*
      (∫ x,U (originalSpinSlice s w) x*U (originalSpinSlice s v) x) := by
  let v0 := originalSpinSlice false v
  let v1 := originalSpinSlice true v
  let w0 := originalSpinSlice false w
  let w1 := originalSpinSlice true w
  have h (a b : FiniteBathFock J) :
      (∫ x,U b x*U a x)=⟪a,b⟫_ℝ := by
    rw [←U.inner_map_map,MeasureTheory.L2.inner_def]
    rfl
  rw [Fintype.sum_bool,add_comm]
  change _=physicalSpinSign false*(∫ x,U w0 x*U v0 x)+
    physicalSpinSign true*(∫ x,U w1 x*U v1 x)
  rw [h v0 w0,h v1 w1,←originalSpinPlace_decomposition v,←originalSpinPlace_decomposition w,
    map_add,original_spinZ_place,original_spinZ_place,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,inner_add_right,inner_add_right,
    originalSpinPlace_inner,originalSpinPlace_inner,originalSpinPlace_inner,originalSpinPlace_inner]
  simp [v0,v1,w0,w1]

/-- On each exact original ground row, remove the physical cutoff with
a true L² graph-domain majorant; never claim an unbounded thermal trace. -/
theorem original_eigen_ground_cubic_unclip {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (ell : ℝ) (u : bathDomain Ω)
    (he : coupled Ω hΩ Γ g u=ell • u.1)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) :
    Tendsto (fun R : ℝ=>if hR : 0<R then
      (2*(1+R^3))*⟪u.1,originalBoundedCubicOperator Ω g hR U u.1⟫_ℝ else 0)
      atTop (𝓝 (⟪spinZ u.1,(originalEigenBathCube Ω hΩ Γ g ell u he : Fock J)⟫_ℝ)) := by
  let Q := actualOriginalBathCoordinate Ω g
  let B3 := originalEigenBathCube Ω hΩ Γ g ell u he
  have hQ : Measurable Q := by unfold Q actualOriginalBathCoordinate; fun_prop
  have h (s : Bool) := (original_spatial_cubic_ground_unclip Q hQ
    (U (originalSpinSlice s u.1)) (U (originalSpinSlice s B3.1))
    (original_eigen_cubic_physical_slice hΩ Γ g ell u he U hU s)).const_mul (physicalSpinSign s)
  rw [original_cubic_ground_spin_inner U]
  apply (tendsto_finsetSum Finset.univ (fun s _=>h s)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [dif_pos hR,original_cubic_bounded_spin_diag g U R hR]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_eigen_cubic_physical_slice
#print axioms SK.PhysicalRenewal.Mehl.original_eigen_ground_cubic_unclip
end

-- SOURCE: SKFockOriginalCubicTilt.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set Marked SKCold
open scoped ENNReal BigOperators

/-- True spin marginal of the underlying closed oscillator-calendar
trace, represented as a probability rather than a ratio. -/
def cubicClockGibbsMeasure (ν : Measure PathP) (W : PathP→ℝ) : Measure PathP :=
  (ENNReal.ofReal (∫ y,W y ∂ν))⁻¹ • ν.withDensity (fun y=>ENNReal.ofReal (W y))

theorem cubicClockGibbsMeasure_probability {ν : Measure PathP} {W : PathP→ℝ}
    (hW : Integrable W ν) (hWn : ∀ y,0≤W y) (hZ : 0<(∫ y,W y ∂ν)) :
    IsProbabilityMeasure (cubicClockGibbsMeasure ν W) := by
  constructor
  rw [cubicClockGibbsMeasure,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hW (ae_of_all _ hWn)]
  change (ENNReal.ofReal (∫ y,W y ∂ν))⁻¹ * ENNReal.ofReal (∫ y,W y ∂ν)=1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hZ) ENNReal.ofReal_ne_top

theorem cubicClockGibbs_integral_eq_ratio (ν : Measure PathP) {W : PathP→ℝ}
    (hW : Measurable W) (hn : ∀ y,0≤W y) (hZ : 0<(∫ y,W y ∂ν)) (F : PathP→ℝ) :
    (∫ y,F y ∂cubicClockGibbsMeasure ν W)=ratioP ν W F := by
  rw [cubicClockGibbsMeasure,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ.le,integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable (fun y=>ENNReal.ofReal (W y))) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) F]
  simp_rw [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

theorem original_uncenteredLoopPrior_probability {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) :
    IsProbabilityMeasure (originalUncenteredLoopPrior Γ β) := by
  constructor
  have hm := (original_centered_loop_prior_probability prior hΓ hβ).measure_univ
  rw [←original_uncentered_loop_to_centered,
    Measure.map_apply (translateTape_meas (β/2)) MeasurableSet.univ,preimage_univ] at hm
  exact hm

theorem original_cubic_clock_weight_integrable {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hK : Measurable K) {B : ℝ} (hB : ∀ t,|K t|≤B) :
    Integrable (fun y=>Real.exp (originalUncenteredSpinAction β K y))
      (originalUncenteredLoopPrior Γ β) := by
  let _ := original_uncenteredLoopPrior_probability prior hΓ hβ
  refine (integrable_const (Real.exp
    (B*((SKCold.patchTime 0 β).prod (SKCold.patchTime 0 β)).real univ/2))).mono'
    (Real.measurable_exp.comp (originalUncenteredSpinAction_measurable β hK)).aestronglyMeasurable ?_
  exact ae_of_all _ (fun y=>by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (originalUncenteredSpinAction_bound β hB y)))

/-- Genuine arbitrary two marks on the absolute clock are moved by the
same deterministic clock map as the same original unmarked weight. The
comparison to RateP is a separate checked theorem, not built into this. -/
theorem original_cubic_two_marks_absolute_to_centered
    (Γ β : ℝ) {K : ℝ→ℝ} (hK : Measurable K) (he : Function.Even K) (s t : ℝ) :
    ratioP (originalUncenteredLoopPrior Γ β)
      (fun y=>Real.exp (originalUncenteredSpinAction β K y))
      (fun y=>signP y s*signP y t)=
    SKCold.freeResponse (SKCold.physicalLoopPrior (originalCenteredClockMeasure Γ β) β)
      (β/2) K (fun y=>signP y (s-β/2)*signP y (t-β/2)) := by
  let U := originalUncenteredLoopPrior Γ β
  let T := translateTape (β/2)
  let F := SKCold.freeWeight (β/2) K
  let R (y : PathP) := signP y (s-β/2)*signP y (t-β/2)
  have hF : Measurable F := Real.measurable_exp.comp (SKCold.freeAction_meas hK (β/2))
  have hR : Measurable R := (signCoordP _).mul (signCoordP _)
  rw [←original_uncentered_loop_to_centered Γ β]
  change _=ratioP (Measure.map T U) F R
  unfold ratioP
  have hT : AEMeasurable T U := (translateTape_meas (β/2)).aemeasurable
  have hFR : AEStronglyMeasurable (fun y=>F y*R y) (Measure.map T U) :=
    (hF.mul hR).aestronglyMeasurable
  rw [integral_map hT hFR,integral_map hT hF.aestronglyMeasurable]
  have hW (y : PathP) : F (T y)=Real.exp (originalUncenteredSpinAction β K y) :=
    congrArg Real.exp (original_clock_action_exact_centering β hK he y)
  have hP (y : PathP) : R (T y)=signP y s*signP y t := by
    unfold R T
    simp only [translateTape_sign,sub_add_cancel]
  simp_rw [hW,hP]
  rfl

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.cubicClockGibbsMeasure_probability
#print axioms SK.PhysicalRenewal.Mehl.cubicClockGibbs_integral_eq_ratio
#print axioms SK.PhysicalRenewal.Mehl.original_cubic_two_marks_absolute_to_centered
end

-- SOURCE: SKFockCubicSpinGibbsProbability.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set Marked SKFock Finset
open scoped NNReal ENNReal BigOperators Topology InnerProductSpace

variable {J : Type*} [Fintype J]

/-- The same literal normalized closed spin marginal used for all cubic,
pair, and clipped expectations in this file. -/
def originalCubicSpinGibbs (Γ β : ℝ) (K : ℝ→ℝ) : Measure PathP :=
  cubicClockGibbsMeasure (originalUncenteredLoopPrior Γ β)
    (fun y=>Real.exp (originalUncenteredSpinAction β K y))

theorem original_cubic_spinGibbs_probability {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) :
    IsProbabilityMeasure (originalCubicSpinGibbs Γ β (originalFoldedBath Ω g β)) := by
  let K := originalFoldedBath Ω g β
  let _ := original_uncenteredLoopPrior_probability prior hΓ hβ
  have hK : Measurable K := (original_foldedBath_continuous hΩ g hβ).measurable
  obtain ⟨B,_hB,hBound⟩ := SKCold.Winding.periodizedBath_uniform_bounded hβ
    (original_bare_time_integrable hΩ g) (original_bare_time_even Ω g)
    (original_bare_time_nonneg Ω g) (original_bare_time_antitone hΩ g)
  rw [periodized_original_bare_time hΩ g hβ] at hBound
  have hW := original_cubic_clock_weight_integrable prior hΓ hβ hK hBound
  exact cubicClockGibbsMeasure_probability hW (fun _=>Real.exp_nonneg _) (integral_exp_pos hW)

theorem original_cubic_spinGibbs_integral_eq_ratio {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (F : PathP→ℝ) :
    (∫ y,F y ∂originalCubicSpinGibbs Γ β (originalFoldedBath Ω g β)) =
      ratioP (originalUncenteredLoopPrior Γ β)
        (fun y=>Real.exp (originalUncenteredSpinAction β (originalFoldedBath Ω g β) y)) F := by
  let K := originalFoldedBath Ω g β
  let _ := original_uncenteredLoopPrior_probability prior hΓ hβ
  have hK : Measurable K := (original_foldedBath_continuous hΩ g hβ).measurable
  obtain ⟨B,_hB,hBound⟩ := SKCold.Winding.periodizedBath_uniform_bounded hβ
    (original_bare_time_integrable hΩ g) (original_bare_time_even Ω g)
    (original_bare_time_nonneg Ω g) (original_bare_time_antitone hΩ g)
  rw [periodized_original_bare_time hΩ g hβ] at hBound
  have hW := original_cubic_clock_weight_integrable prior hΓ hβ hK hBound
  exact cubicClockGibbs_integral_eq_ratio _
    (Real.measurable_exp.comp (originalUncenteredSpinAction_measurable β hK))
    (fun _=>Real.exp_nonneg _) (integral_exp_pos hW) F

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_cubic_spinGibbs_probability
#print axioms SK.PhysicalRenewal.Mehl.original_cubic_spinGibbs_integral_eq_ratio
end

-- SOURCE: SKFockCubicThermalClipTail.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Set Filter MeasureTheory SKFock ProbabilityTheory Marked
open scoped Topology ENNReal NNReal BigOperators

variable {J : Type*} [Fintype J]

/-- Actual conditional unbounded cubic expectations, defined on the path
side only. On the operator side unbounded marks are taken only after the
Gibbs cold limit and removal of a bounded clip on the ground eigenspace. -/
def sourceCubicOnSpinPath (β : ℝ) (K : ℝ→ℝ) (y : PathP) : ℝ :=
  let m := originalSourceLinearForce β K y
  (-signP y 0)*(m^3+3*(Real.toNNReal (K 0):ℝ)*m)

theorem sourceCubicOnSpinPath_measurable {β : ℝ} {K : ℝ→ℝ} (hK : Measurable K) :
    Measurable (sourceCubicOnSpinPath β K) := by
  unfold sourceCubicOnSpinPath
  have hm := originalSourceLinearForce_measurable β hK
  exact (signCoordP 0).neg.mul ((hm.pow_const 3).add (hm.const_mul _))

/-- The actual signed cubic tail is controlled uniformly over all original
closed spin paths and all sufficiently cold β for this fixed finite bath. -/
theorem original_thermal_cubic_path_clip_tail {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ {R : ℝ},0<R→∀ᶠ β in atTop,∀ y,
      |sourceCubicOnSpinPath β (originalFoldedBath Ω g β) y -
        (2*(1+R^3))*clippedCubicOnSpinPath β (originalFoldedBath Ω g β) R y|≤C/R := by
  let χ := ∑ j,2*(g j)^2/Ω j
  let V := originalBareTime Ω g 0+1
  refine ⟨48*Real.exp (χ+V/2),by positivity,?_⟩
  intro R hR
  have hV : ∀ᶠ β : ℝ in atTop, originalFoldedBath Ω g β 0 < V :=
    (originalFoldedBath_tendsto_originalBare hΩ g 0).eventually
      (Iio_mem_nhds (by dsimp [V]; linarith))
  filter_upwards [eventually_gt_atTop (0:ℝ),hV] with β hβ hv y
  let K := originalFoldedBath Ω g β
  let m := originalSourceLinearForce β K y
  let v := Real.toNNReal (K 0)
  have hM : |m|≤χ := original_source_linear_force_cap hΩ g hβ y
  have hBV : (v:ℝ)≤V := by
    rw [Real.coe_toNNReal _ (original_folded_osc_nonneg hΩ g hβ 0)]
    exact hv.le
  have h := gaussian_continuous_cubic_clip_error m v hM hBV hR
  unfold sourceCubicOnSpinPath clippedCubicOnSpinPath
  change |(-signP y 0)*(m^3+3*(v:ℝ)*m) -
    (2*(1+R^3))*((-signP y 0)*(∫ x,physicalCubicClipValue R x ∂gaussianReal m v)/
      (2*(1+R^3)))|≤_
  have hd : 2*(1+R^3)≠0 := by positivity
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ hd,←mul_sub,abs_mul,abs_neg,signUnitP,one_mul,←gaussian_cubic_moment]
  exact h

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_thermal_cubic_path_clip_tail
end

-- SOURCE: SKFockCubicCalendarNormalizedTrace.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Set Filter MeasureTheory Finset Marked ProbabilityTheory SKFock SKCold
open scoped BigOperators InnerProductSpace ENNReal NNReal

variable {J I : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- The actual literal Cartesian exterior mark is the expected clipped
cubic of the original Gaussian field conditional on the same path. -/
theorem origin_clipped_mark_on_actual_calendar {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (R : ℝ) {β : ℝ} (hβ : 0<β) {n : ℕ} (s : Bool)
    (a : Fin n→ℝ) (ha : a∈strictAbsoluteCalendar n β) :
    exteriorPhysicalCalendarMark Ω g (physicalOriginalCubicClip Ω g R) n
      (absoluteCalendarGaps n β a) s =
      clippedCubicOnSpinPath β (originalFoldedBath Ω g β) R (physicalAbsoluteClockPath s a) := by
  classical
  let d := absoluteCalendarGaps n β a
  let c := actualCalendarForceCoefficient Ω g
  let f := actualSignedCalendarDrive Ω g (fun i : Fin (n+1)=>physicalSpinSign (spinAfter s i))
  let X := Measure.pi (fun j=>cubicEndpointLaw (Ω j) d (f j))
  let pr (z : J→Fin (n+1)→ℝ) (j : J) := z j 0
  let Q := actualOriginalBathCoordinate Ω g
  have hd : ∀ i,0<d i := absoluteCalendarGaps_pos n hβ ha
  have hroot : physicalCalendarRootLaw Ω (extendPositiveClock d hd)
      (fun j i=>physicalSpinForce Ω g (spinAfter s i) j) n = Measure.map pr X := by
    unfold physicalCalendarRootLaw X
    congr 1
    congr 1
    funext j
    congr 1
    · exact funext (extendPositiveClock_apply d hd)
    · funext i
      unfold f actualSignedCalendarDrive actualCalendarForceCoefficient physicalSpinForce
      ring
  have hQ : Q ∘ pr = physicalCalendarRootForce c 0 := by
    funext z
    unfold Q Function.comp pr actualOriginalBathCoordinate physicalCalendarRootForce c actualCalendarForceCoefficient
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hp : Measurable pr := Measurable.of_eval (fun j=>
    (measurable_pi_apply 0).comp (measurable_pi_apply j))
  have hQM : Measurable Q := by unfold Q actualOriginalBathCoordinate; fun_prop
  have hMap : Measure.map Q (Measure.map pr X) =
      gaussianReal (originalSourceLinearForce β (originalFoldedBath Ω g β)
        (physicalAbsoluteClockPath s a)) (Real.toNNReal (originalFoldedBath Ω g β 0)) := by
    rw [Measure.map_map hQM hp,hQ]
    change Measure.map (physicalCalendarRootForce c 0) X = _
    unfold X
    rw [actual_calendar_modes_product_density hΩ d hd f]
    exact actual_source_calendar_collective_force_gaussian hΩ g hβ s a ha
  let clip := physicalCubicClipValue R
  have hcl : Measurable clip := by unfold clip physicalCubicClipValue; fun_prop
  unfold exteriorPhysicalCalendarMark
  rw [dif_pos hd,hroot]
  change (∫ x,physicalSpinSign s * clip (Q x)/(2*(1+R^3)) ∂Measure.map pr X)=_
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,integral_const_mul,←integral_map hQM.aemeasurable
    hcl.aestronglyMeasurable,hMap,actual_source_calendar_root_Z_sign s a ha]
  rfl

omit [DecidableEq J] in
/-- Sum over literal original flip calendars and divide by precisely
the original unmarked spin partition. No change to the loop law. -/
theorem origin_clipped_clock_expectation {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) {Γ β R : ℝ} (hΓ : 0<Γ) (hβ : 0<β) (hR : 0<R) :
    exteriorPhysicalClockUnnormalized Ω Γ g β (physicalOriginalCubicClip Ω g R) =
      ∫ y, originalPhysicalLoopWeight β (originalFoldedBath Ω g β) y*
        clippedCubicOnSpinPath β (originalFoldedBath Ω g β) R y
        ∂originalFairClockMeasure Γ β := by
  let K := originalFoldedBath Ω g β
  let C := clippedCubicOnSpinPath β K R
  have hK : Measurable K := (original_foldedBath_continuous hΩ g hβ).measurable
  obtain ⟨B,hB,hBK⟩ := SKCold.Winding.periodizedBath_uniform_bounded hβ
    (original_bare_time_integrable hΩ g) (original_bare_time_even Ω g)
    (original_bare_time_nonneg Ω g) (original_bare_time_antitone hΩ g)
  rw [periodized_original_bare_time hΩ g hβ] at hBK
  have hC : Measurable C := clippedCubicOnSpinPath_measurable hK
  have hF : Measurable (fun y=>originalPhysicalLoopWeight β K y*C y) :=
    (originalPhysicalLoopWeight_measurable β hK).mul hC
  have hFBound (y : PathP) : |originalPhysicalLoopWeight β K y*C y|≤
      Real.exp (B*((SKCold.patchTime 0 β).prod (SKCold.patchTime 0 β)).real univ/2)*(1/2) := by
    rw [abs_mul]
    exact mul_le_mul (originalPhysicalLoopWeight_bound β hBK y)
      (clippedCubicOnSpinPath_abs_le hR y) (abs_nonneg _) (Real.exp_nonneg _)
  rw [original_fair_clock_physical_integral Γ β hΓ.le hβ.le hF hFBound]
  unfold exteriorPhysicalClockUnnormalized
  congr 1
  apply tsum_congr
  intro n
  congr 1
  rw [←integral_finsetSum Finset.univ]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (strictAbsoluteCalendar_measurable n β)] with a ha
    have hpar (s : Bool) :
        physicalAbsoluteClockPath s a∈originalPhysicalLoopEvent β ↔ Even n := by
      change bitP (physicalAbsoluteClockPath s a) 0=bitP (physicalAbsoluteClockPath s a) β ↔ _
      rw [physicalAbsoluteClockPath_initial s a ha,physicalAbsoluteClockPath_final s a ha]
      exact exact_spin_calendar_closes_iff_even s n
    by_cases hp : Even n
    · rw [exteriorPhysicalLoopSample,if_pos hp]
      apply Finset.sum_congr rfl
      intro s _
      rw [origin_clipped_mark_on_actual_calendar hΩ g R hβ s a ha,
        periodized_original_bare_time hΩ g hβ]
      unfold originalPhysicalLoopWeight
      rw [indicator_of_mem ((hpar s).mpr hp)]
    · rw [exteriorPhysicalLoopSample,if_neg hp]
      symm
      apply Finset.sum_eq_zero
      intro s _
      unfold originalPhysicalLoopWeight
      rw [indicator_of_notMem (fun h=>hp ((hpar s).mp h)),zero_mul]
  · intro s _
    have hG : Integrable (fun a=>originalPhysicalLoopWeight β K
        (physicalAbsoluteClockPath s a)*C (physicalAbsoluteClockPath s a))
        ((volume : Measure (Fin n→ℝ)).restrict (strictAbsoluteCalendar n β)) := by
      have hfin : IsFiniteMeasure ((volume : Measure (Fin n→ℝ)).restrict
          (strictAbsoluteCalendar n β)) := ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
        rw [strictAbsoluteCalendar_measure n hβ.le]
        exact ENNReal.ofReal_lt_top⟩
      apply (integrable_const _).mono' (hF.comp (physicalAbsoluteClockPath_measurable n s)).aestronglyMeasurable
      exact ae_of_all _ (fun a=>by rw [Real.norm_eq_abs]; exact hFBound _)
    exact hG

/-- General same-loop weighting, retaining arbitrary bounded measurable
observable rather than inferring it from the two-spin trace. -/
theorem physical_loop_absolute_ratio_cubic {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (K : ℝ→ℝ)
    (F : PathP→ℝ) :
    ((∫ y,originalPhysicalLoopWeight β K y*F y ∂originalFairClockMeasure Γ β)/
      (∫ y,originalPhysicalLoopWeight β K y ∂originalFairClockMeasure Γ β)) =
      ratioP (originalUncenteredLoopPrior Γ β)
        (fun y=>Real.exp (originalUncenteredSpinAction β K y)) F := by
  let ν := originalFairClockMeasure Γ β
  let L := originalPhysicalLoopEvent β
  let W (y : PathP) := Real.exp (originalUncenteredSpinAction β K y)
  have hM : ν L=μ (SKCold.physicalLoopEvent β) := by
    rw [←original_centered_loop_mass_matches_RateP prior hΓ.le hβ,
      originalCenteredClockMeasure,Measure.map_apply (translateTape_meas (β/2))
        (SKCold.physicalLoopEvent_meas β),original_loop_event_translate]
  have hZ : ν L≠0 := by rw [hM]; exact SKCold.physicalLoopEvent_ne_zero prior hΓ hβ
  have htop : ν L≠⊤ := by rw [hM]; exact measure_ne_top μ _
  have hc : ((ν L)⁻¹).toReal≠0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hZ,htop⟩)
  have hI (y : PathP) : originalPhysicalLoopWeight β K y*F y =
      L.indicator (fun z=>W z*F z) y := by
    change L.indicator W y*F y=_
    by_cases hy : y∈L
    · rw [indicator_of_mem hy,indicator_of_mem hy]
    · rw [indicator_of_notMem hy,indicator_of_notMem hy,zero_mul]
  simp_rw [hI]
  change (∫ y,L.indicator (fun z=>W z*F z) y ∂ν)/(∫ y,L.indicator W y ∂ν)=_
  have hL : MeasurableSet L := originalPhysicalLoopEvent_measurable β
  simp_rw [integral_indicator hL]
  unfold ratioP originalUncenteredLoopPrior
  change _=(∫ y,W y*F y ∂(ν L)⁻¹ • ν.restrict L)/
    (∫ y,W y ∂(ν L)⁻¹ • ν.restrict L)
  rw [integral_smul_measure,integral_smul_measure]
  change _=(((ν L)⁻¹).toReal*(∫ y,W y*F y ∂ν.restrict L))/
      (((ν L)⁻¹).toReal*(∫ y,W y ∂ν.restrict L))
  rw [mul_div_mul_left _ _ hc]

/-- Exact normalized physical one-time thermal spectral expectation of
the literal clipped spin-force cubed, not a diagonal proxy. -/
theorem actual_clipped_cubic_gibbs_path {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β R : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hR : 0<R)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (b : HilbertBasis I ℝ (Fock J))
    (E : I→ℝ) (hb : ∀ i,∃ x : bathDomain Ω,(x:Fock J)=b i ∧
      coupled Ω hΩ Γ g x=E i • b i)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) :
    boundedSingleGibbs E (fun i=>⟪b i,originalBoundedCubicOperator Ω g hR U (b i)⟫_ℝ) β =
      ratioP (originalUncenteredLoopPrior Γ β)
        (fun y=>Real.exp (originalUncenteredSpinAction β (originalFoldedBath Ω g β) y))
        (clippedCubicOnSpinPath β (originalFoldedBath Ω g β) R) := by
  classical
  let Y := originalBoundedCubicOperator Ω g hR U
  let q := physicalOriginalCubicClip Ω g R
  let V := spectralOrbit b E (originalEigenvalue_floor hΩ Γ g b E hb)
  have hY (s : Bool) (z : FiniteBathFock J) :
      Y (originalSpinPlace s z)=originalSpinPlace s
        (U.symm (boundedCoordinateMul (q s) (physicalOriginalCubicClip_measurable Ω g R s)
          (1/2) (by norm_num) (physicalOriginalCubicClip_bound Ω g hR s) (U z))) :=
    originalPhysicalSliceMarker_action U _ s z
  have hTrace := original_exterior_clock_normalized_bounded hΩ Γ hΓ.le g b E hb
    Y U hU q (physicalOriginalCubicClip_measurable Ω g R) (1/2) (by norm_num)
    (physicalOriginalCubicClip_bound Ω g hR) hY hβ
  dsimp only at hTrace
  have hv (i : I) : V β (b i)=Real.exp (-β*E i) • b i := by
    apply b.repr.injective
    ext j
    rw [spectralOrbit_repr,max_eq_left hβ.le,map_smul,b.repr_self,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  change (∑' i,⟪b i,Y (V β (b i))⟫_ℝ)/(∑' i,Real.exp (-β*E i)) = _ at hTrace
  simp_rw [hv,map_smul,real_inner_smul_right] at hTrace
  rw [periodized_original_bare_time hΩ g hβ,origin_clipped_clock_expectation hΩ g hΓ hβ hR,
    physical_loop_absolute_ratio_cubic prior hΓ hβ] at hTrace
  exact hTrace

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.origin_clipped_mark_on_actual_calendar
#print axioms SK.PhysicalRenewal.Mehl.origin_clipped_clock_expectation
#print axioms SK.PhysicalRenewal.Mehl.actual_clipped_cubic_gibbs_path
end

-- SOURCE: SKFockCubicPhysicalColdLimit.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set Marked SKFock Finset
open scoped NNReal ENNReal BigOperators Topology InnerProductSpace

variable {I J : Type*} [Fintype J] [DecidableEq J]

/-- Remove the original physical cubic clipping in the valid order:
β→∞ for each fixed bounded insertion, then R→∞ in the literal original
ground eigenspace. The source path-side cubic is integrable uniformly
enough and no unbounded finite-temperature spin-force trace is assumed. -/
theorem original_thermal_signed_cubic_tendsto_ground {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {Ω : J→ℝ}
    (hΩ : ∀ j,0<Ω j) (g : J→ℝ)
    (b : HilbertBasis I ℝ (Fock J)) (E : I→ℝ) (u : I→bathDomain Ω)
    (hu : ∀ i,(u i:Fock J)=b i) (he : ∀ i,coupled Ω hΩ Γ g (u i)=E i • b i)
    (i₀ : I) (hmin : ∀ i,E i₀≤E i)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) :
    let hEu (i : I) : coupled Ω hΩ Γ g (u i)=E i • (u i).1 := (hu i).symm ▸ he i
    Tendsto (fun β : ℝ=>∫ y,sourceCubicOnSpinPath β (originalFoldedBath Ω g β) y
      ∂originalCubicSpinGibbs Γ β (originalFoldedBath Ω g β)) atTop
      (𝓝 (originalGroundCubicMean Ω hΩ Γ g E u hEu i₀)) := by
  classical
  intro hEu
  let K (β : ℝ) := originalFoldedBath Ω g β
  let P β := originalCubicSpinGibbs Γ β (K β)
  let F β := sourceCubicOnSpinPath β (K β)
  let C R β := clippedCubicOnSpinPath β (K β) R
  let d (R : ℝ) := 2*(1+R^3)
  let A R (i : I) := if hR : 0<R then d R*⟪b i,originalBoundedCubicOperator Ω g hR U (b i)⟫_ℝ else 0
  let L R := (∑' i : GroundLabels E i₀,A R i.1)/groundMultiplicity E i₀
  let m (i : I) := ⟪spinZ (u i).1,(originalEigenBathCube Ω hΩ Γ g (E i) (u i) (hEu i):Fock J)⟫_ℝ
  have hb (i : I) : ∃ x : bathDomain Ω,(x:Fock J)=b i ∧ coupled Ω hΩ Γ g x=E i • b i :=
    ⟨u i,hu i,he i⟩
  have hG := original_gibbs_summable Ω hΩ Γ g b E hb 1 zero_lt_one
  have hG' : Summable (fun i=>Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  let _ : Finite (GroundLabels E i₀) := groundLabels_finite E i₀ hG'
  let _ := Fintype.ofFinite (GroundLabels E i₀)
  have hrow (i : I) : Tendsto (fun R=>A R i) atTop (𝓝 (m i)) := by
    have hh := original_eigen_ground_cubic_unclip hΩ Γ g (E i) (u i) (hEu i) U hU
    simpa only [A,m,d,hu i] using hh
  have hL : Tendsto L atTop (𝓝 (originalGroundCubicMean Ω hΩ Γ g E u hEu i₀)) := by
    unfold L originalGroundCubicMean
    simp_rw [tsum_fintype]
    exact (tendsto_finsetSum Finset.univ (fun i : GroundLabels E i₀=>fun _=>hrow i.1)).div_const _
  obtain ⟨D,_hD,hTail⟩ := original_thermal_cubic_path_clip_tail hΩ g
  apply original_cubic_clip_cold_transfer (fun β=>∫ y,F β y ∂P β)
    (fun R β=>d R*(∫ y,C R β y ∂P β)) L hL
    (C:=D)
  · intro R hR
    have hs := (original_bounded_single_gibbs_tendsto_ground Ω hΩ Γ g b E hb
      (originalBoundedCubicOperator Ω g hR U) i₀ hmin).const_mul (d R)
    have hEq : d R*((∑' i : GroundLabels E i₀,⟪b i.1,
        originalBoundedCubicOperator Ω g hR U (b i.1)⟫_ℝ)/groundMultiplicity E i₀)=L R := by
      unfold L A
      rw [←mul_div_assoc,←tsum_mul_left]
      simp [hR]
    rw [hEq] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
    congr 1
    rw [original_cubic_spinGibbs_integral_eq_ratio prior hΓ hβ hΩ g,
      ←actual_clipped_cubic_gibbs_path prior hΓ hβ hR hΩ g b E hb U hU]
  · intro R hR
    filter_upwards [eventually_gt_atTop (0:ℝ),hTail hR] with β hβ hT
    let _ : IsProbabilityMeasure (P β) := original_cubic_spinGibbs_probability prior hΓ hβ hΩ g
    have hM := (original_foldedBath_continuous hΩ g hβ).measurable
    have hC : Integrable (fun y=>d R*C R β y) (P β) := by
      refine (integrable_const (|d R|/2)).mono'
        ((clippedCubicOnSpinPath_measurable (R:=R) hM).const_mul _).aestronglyMeasurable ?_
      exact ae_of_all _ (fun y=>by
        rw [Real.norm_eq_abs,abs_mul,div_eq_mul_inv]
        have hb : |C R β y|≤2⁻¹ := by
          simpa only [C,one_div] using
            (clippedCubicOnSpinPath_abs_le (β:=β) (K:=K β) hR y)
        exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    have hDiff : Integrable (fun y=>F β y-d R*C R β y) (P β) := by
      refine (integrable_const (D/R)).mono'
        ((sourceCubicOnSpinPath_measurable hM).sub
          ((clippedCubicOnSpinPath_measurable (R:=R) hM).const_mul _)).aestronglyMeasurable ?_
      exact ae_of_all _ (fun y=>by rw [Real.norm_eq_abs]; exact hT y)
    have hF : Integrable (F β) (P β) := by
      apply (hDiff.add hC).congr
      exact ae_of_all _ (fun y=>sub_add_cancel _ _)
    rw [←integral_const_mul,←integral_sub hF hC,←Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ:=P β)
      (f:=fun y=>F β y-d R*C R β y) (C:=D/R)
      (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using hT y))
    simpa only [probReal_univ,mul_one] using h

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_thermal_signed_cubic_tendsto_ground
end

-- SOURCE: SKFockCubicActualPairCold.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set SKFock SKCold Marked
open scoped Topology ENNReal NNReal BigOperators

variable {I J : Type*} [Fintype J] [DecidableEq J]

def cubicWrapTime (β t : ℝ) : ℝ := if t<0 then t+β else t

def cubicWrappedSpin (β t : ℝ) (y : PathP) : ℝ :=
  signP y (cubicWrapTime β t)

def cubicWrappedPair (Ω g : J→ℝ) (Γ β t u : ℝ) : ℝ :=
  ∫ y,cubicWrappedSpin β t y*cubicWrappedSpin β u y ∂
    originalCubicSpinGibbs Γ β (originalFoldedBath Ω g β)

omit [DecidableEq J] in
theorem cubicWrappedPair_swap (Ω g : J→ℝ) (Γ β t u : ℝ) :
    cubicWrappedPair Ω g Γ β t u=cubicWrappedPair Ω g Γ β u t := by
  unfold cubicWrappedPair
  simp only [mul_comm]

private theorem cubic_wrap_time_inside {β t : ℝ} (h : |t|<β/2) (hn : t≠0) :
    |cubicWrapTime β t-β/2|<β/2 := by
  apply abs_lt.mpr
  by_cases ht : t<0
  · rw [cubicWrapTime,if_pos ht]
    exact ⟨by linarith [(abs_lt.mp h).1],by linarith⟩
  · rw [cubicWrapTime,if_neg ht]
    have hp := lt_of_le_of_ne (le_of_not_gt ht) hn.symm
    exact ⟨by linarith,by linarith [(abs_lt.mp h).2,abs_nonneg t]⟩

/-- The literal source spin covariance after wrapping around the force
root. On nonzero absolute time tags the proof is the genuine centered
arbitrary-pair theorem with an integer winding adjustment; the root is
handled by actual Boltzmann reflection, not by assigning a prior
periodicity property. -/
theorem original_cubic_wrapped_pair_eq_physical
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β t u : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (ht : |t|<β/2) (hu₀ : |u|<β/2) (htu : |t-u|<β/2)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (b : HilbertBasis I ℝ (Fock J)) (E : I→ℝ)
    (x : I→bathDomain Ω) (hx : ∀i,(x i:Fock J)=b i)
    (he : ∀i,coupled Ω hΩ Γ g (x i)=E i • b i) :
    cubicWrappedPair Ω g Γ β t u=physicalCyclicResponse μ β (originalBareTime Ω g) (t-u) := by
  let K := originalBareTime Ω g
  let P := originalFoldedBath Ω g β
  have hC : Continuous K := original_bare_time_continuous Ω g
  have hI : Integrable K := original_bare_time_integrable hΩ g
  have hE : Function.Even K := original_bare_time_even Ω g
  have hP : ∀ v,0≤K v := original_bare_time_nonneg Ω g
  have hM : AntitoneOn K (Ici (0:ℝ)) := original_bare_time_antitone hΩ g
  by_cases hT : t=0
  · subst t
    by_cases hU : u=0
    · subst u
      unfold cubicWrappedPair
      have hProb := original_cubic_spinGibbs_probability prior hΓ hβ hΩ g
      let _ := hProb
      have h1 (y : PathP) : cubicWrappedSpin β 0 y * cubicWrappedSpin β 0 y=1 := by
        unfold cubicWrappedSpin signP
        cases bitP y (cubicWrapTime β 0) <;> norm_num [sg]
      simp_rw [h1]
      rw [sub_self,physicalFixedBath_circle_at_zero prior hΓ hβ hC hI hE hP hM]
      simp
    · unfold cubicWrappedPair cubicWrappedSpin
      rw [original_cubic_spinGibbs_integral_eq_ratio prior hΓ hβ hΩ g]
      simp only [cubicWrapTime,lt_irrefl,if_false,zero_sub]
      rw [original_rooted_clock_wrapped_ratio_eq_source prior hΓ hβ hu₀ hU hΩ g b E x hx he]
      exact physicalCyclicResponse_interior_even prior hΓ hβ hC hI hE hP hM hu₀
  · by_cases hU : u=0
    · subst u
      rw [cubicWrappedPair_swap]
      unfold cubicWrappedPair cubicWrappedSpin
      rw [original_cubic_spinGibbs_integral_eq_ratio prior hΓ hβ hΩ g]
      simp only [cubicWrapTime,lt_irrefl,if_false,sub_zero]
      exact original_rooted_clock_wrapped_ratio_eq_source prior hΓ hβ ht hT hΩ g b E x hx he
    · let a := cubicWrapTime β t
      let d := cubicWrapTime β u
      let j : ℤ := (if t<0 then 1 else 0)-(if u<0 then 1 else 0)
      have hΔ : (a-β/2)-(d-β/2)-β*(j:ℝ)=t-u := by
        by_cases ht₀ : t<0 <;> by_cases hu₁ : u<0 <;>
          simp only [a,d,j,cubicWrapTime,ht₀,hu₁,if_true,if_false,Int.cast_sub,Int.cast_one,Int.cast_zero] <;> ring
      have hK : Measurable P := (original_foldedBath_continuous hΩ g hβ).measurable
      have hPE : Function.Even P := by
        intro v
        unfold P originalFoldedBath
        exact Finset.sum_congr rfl (fun l _=>congrArg ((g l)^2*·) (periodicOsc_even (Ω l) β hβ v))
      unfold cubicWrappedPair cubicWrappedSpin
      rw [original_cubic_spinGibbs_integral_eq_ratio prior hΓ hβ hΩ g]
      simp_rw [mul_comm (signP _ (cubicWrapTime β t))]
      rw [original_cubic_two_marks_absolute_to_centered Γ β hK hPE,show P = _ from
        (periodized_original_bare_time hΩ g hβ).symm]
      have hj : |(a-β/2)-(d-β/2)-β*(j:ℝ)|<β/2 := by rwa [hΔ]
      have hMatch := original_centered_clock_pair_mod_eq_source prior hΓ hβ hC hI hE hP hM j
        (cubic_wrap_time_inside hu₀ hU) (cubic_wrap_time_inside ht hT) hj
      rw [hΔ] at hMatch
      exact hMatch

/-- At every fixed pair of physical signed times, all three interior
conditions eventually hold. This avoids any seam claim and gives the
precise cold pointwise limit for dominated time contractions. -/
theorem original_cubic_wrapped_pair_tendsto_line
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (hχ : (∫ t,originalBareTime Ω g t)<Γ)
    (b : HilbertBasis I ℝ (Fock J)) (E : I→ℝ)
    (x : I→bathDomain Ω) (hx : ∀i,(x i:Fock J)=b i)
    (he : ∀i,coupled Ω hΩ Γ g (x i)=E i • b i) (t u : ℝ) :
    Tendsto (fun β : ℝ=>cubicWrappedPair Ω g Γ β t u) atTop
      (𝓝 (uncappedFreeLineValue μ (originalBareTime Ω g) (t-u))) := by
  have h := physicalFixedBath_uncapped_circle_to_line prior hΓ (originalBareTime Ω g)
    (original_bare_time_continuous Ω g) (original_bare_time_integrable hΩ g)
    (original_bare_time_even Ω g) (original_bare_time_nonneg Ω g)
    (original_bare_time_antitone hΩ g) hχ (t-u)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (2*|t|),
    eventually_gt_atTop (2*|u|),eventually_gt_atTop (2*|t-u|)]
    with β hβ ht hu htu
  exact (original_cubic_wrapped_pair_eq_physical prior hΓ hβ (by linarith)
    (by linarith) (by linarith) hΩ g b E x hx he).symm

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_cubic_wrapped_pair_eq_physical
#print axioms SK.PhysicalRenewal.Mehl.original_cubic_wrapped_pair_tendsto_line
end

-- SOURCE: SKFockCubicActualContractionCold.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set SKFock SKCold Marked
open scoped Topology ENNReal NNReal BigOperators

variable {I J : Type*} [Fintype J] [DecidableEq J]

theorem cubicWrappedSpin_joint_measurable (β : ℝ) :
    Measurable (Function.uncurry (cubicWrappedSpin β)) := by
  have hm : Measurable (cubicWrapTime β) := by
    unfold cubicWrapTime
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_id.add_const _) measurable_id
  exact (signJointP proofGridP).comp (measurable_snd.prodMk (hm.comp measurable_fst))

omit [DecidableEq J] in
theorem cubicWrappedPair_measurable {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) :
    Measurable (Function.uncurry (cubicWrappedPair Ω g Γ β)) := by
  let _ := original_cubic_spinGibbs_probability prior hΓ hβ hΩ g
  let ξ := Function.uncurry (cubicWrappedSpin β)
  have hM := cubicWrappedSpin_joint_measurable β
  have hj : Measurable (fun z : (ℝ×ℝ)×PathP=>
      ξ (z.1.1,z.2)*ξ (z.1.2,z.2)) :=
    (hM.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hM.comp (measurable_fst.snd.prodMk measurable_snd))
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

omit [DecidableEq J] in
theorem cubicWrappedPair_bound {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (s t : ℝ) :
    |cubicWrappedPair Ω g Γ β s t|≤1 := by
  let _ := original_cubic_spinGibbs_probability prior hΓ hβ hΩ g
  unfold cubicWrappedPair
  rw [←Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const
    (μ:=originalCubicSpinGibbs Γ β (originalFoldedBath Ω g β))
    (f:=fun y=>cubicWrappedSpin β s y*cubicWrappedSpin β t y) (C:=1)
    (ae_of_all _ (fun y=>by
      unfold cubicWrappedSpin
      rw [Real.norm_eq_abs,abs_mul,signUnitP,signUnitP,one_mul]))
  simpa only [probReal_univ,mul_one] using h

omit [DecidableEq J] in
theorem originalSourceLinearForce_eq_centered_physicalHistory {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (g : J→ℝ) {β : ℝ} (hβ : 0<β) (y : PathP) :
    originalSourceLinearForce β (originalFoldedBath Ω g β) y =
      physicalHistoryForce volume (cubicCenteredThermalKernel Ω g β) (cubicWrappedSpin β) y := by
  let K := originalFoldedBath Ω g β
  have hC : Continuous K := original_foldedBath_continuous hΩ g hβ
  have hξ := ((signJointP proofGridP).comp (measurable_const.prodMk measurable_id) :
    Measurable (fun t=>signP y t))
  have hI (a b : ℝ) : IntervalIntegrable (fun t=>K t*signP y t) volume a b :=
    (hC.intervalIntegrable a b).mono_fun ((hC.measurable.mul hξ).aestronglyMeasurable)
      (ae_of_all _ (fun t=>by
       change ‖K t*signP y t‖≤‖K t‖
       rw [norm_mul,Real.norm_eq_abs (signP y t),signUnitP,mul_one]))
  unfold originalSourceLinearForce physicalHistoryForce cubicCenteredThermalKernel
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hβ.le]
  rw [root_wrapped_force_interval_exact β hβ K (fun t=>signP y t)
    (original_folded_osc_period g hβ) hI,intervalIntegral.integral_of_le (by linarith : -β/2≤β/2),
    integral_Ioc_eq_integral_Ioo,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact ae_of_all _ (fun t=>by
    by_cases ht : t∈Ioo (-β/2) (β/2)
    · simp only [indicator_of_mem ht,cubicWrappedSpin,cubicWrapTime,rootWrappedMark]
      split <;> rfl
    · simp only [indicator_of_notMem ht,zero_mul])

def cubicThermalQ (Ω g : J→ℝ) (Γ β : ℝ) : ℝ :=
  ∫ t,cubicCenteredThermalKernel Ω g β t*cubicWrappedPair Ω g Γ β t 0

def cubicThermalT (Ω g : J→ℝ) (Γ β : ℝ) : ℝ :=
  ∫ p : ℝ×ℝ,cubicCenteredThermalKernel Ω g β p.1*
    cubicCenteredThermalKernel Ω g β p.2*cubicWrappedPair Ω g Γ β p.1 p.2 ∂(volume.prod volume)

omit [DecidableEq J] in
/-- Exact finite thermal path contractions in ordinary physical time. -/
theorem original_cubic_thermal_contractions {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 1≤β)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) :
    let K := originalFoldedBath Ω g β
    let P := originalCubicSpinGibbs Γ β K
    (∫ y,signP y 0*originalSourceLinearForce β K y ∂P)=cubicThermalQ Ω g Γ β ∧
    (∫ y,(originalSourceLinearForce β K y)^2 ∂P)=cubicThermalT Ω g Γ β := by
  intro K P
  have hb : 0<β := by linarith
  let _ := original_cubic_spinGibbs_probability prior hΓ hb hΩ g
  have hK : Measurable (cubicCenteredThermalKernel Ω g β) :=
    (original_foldedBath_continuous hΩ g hb).measurable.indicator measurableSet_Ioo
  have hi := (cubicFixedBathDominant_integrable hΩ g).mono' hK.aestronglyMeasurable
    (ae_of_all _ (fun t=>by
      rw [Real.norm_eq_abs]
      exact cubicCenteredThermalKernel_domination hΩ g hβ t))
  have hPath (y : PathP) := originalSourceLinearForce_eq_centered_physicalHistory hΩ g hb y
  have hZero (y : PathP) : cubicWrappedSpin β 0 y=signP y 0 := by
    simp [cubicWrappedSpin,cubicWrapTime]
  have h := physical_cubic_contractions_natural_pair P volume _ hi (cubicWrappedSpin β)
    (cubicWrappedSpin_joint_measurable β) (fun t y=>by unfold cubicWrappedSpin; rw [signUnitP])
  simp_rw [←hPath] at h
  simpa only [cubicThermalQ,cubicThermalT,cubicWrappedPair,hZero] using h

/-- Exact finite-mode cold passage through both original physical
contractions, with a pointwise signed pair limit and a fixed integrable
mode envelope, before any mode continuum limit. -/
theorem original_cubic_thermal_contractions_tendsto_line
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (hχ : (∫ t,originalBareTime Ω g t)<Γ)
    (b : HilbertBasis I ℝ (Fock J)) (E : I→ℝ)
    (x : I→bathDomain Ω) (hx : ∀i,(x i:Fock J)=b i)
    (he : ∀i,coupled Ω hΩ Γ g (x i)=E i • b i) :
    let K := originalBareTime Ω g
    let G := uncappedFreeLineValue μ K
    Tendsto (cubicThermalQ Ω g Γ) atTop (𝓝 (∫ t,K t*G t)) ∧
      Tendsto (cubicThermalT Ω g Γ) atTop (𝓝 (cubicWardTriple K G)) := by
  intro K G
  let A := cubicFixedBathDominant Ω g
  let V := cubicCenteredThermalKernel Ω g
  let P := cubicWrappedPair Ω g Γ
  have hI : Integrable A := cubicFixedBathDominant_integrable hΩ g
  have hPP : ∀ᶠ β : ℝ in atTop,Measurable (Function.uncurry (P β)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
    exact cubicWrappedPair_measurable prior hΓ hβ hΩ g
  have hVM : ∀ᶠ β : ℝ in atTop,Measurable (V β) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
    exact (original_foldedBath_continuous hΩ g hβ).measurable.indicator measurableSet_Ioo
  have hK (t : ℝ) : Tendsto (fun β=>V β t) atTop (𝓝 (K t)) :=
    cubicCenteredThermalKernel_tendsto_originalBare hΩ g t
  have hG (t u : ℝ) : Tendsto (fun β=>P β t u) atTop (𝓝 (G (t-u))) :=
    original_cubic_wrapped_pair_tendsto_line prior hΓ hΩ g hχ b E x hx he t u
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence A
    · filter_upwards [hVM,hPP] with β hβ hPβ
      exact (hβ.mul (hPβ.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with β hβ
      exact ae_of_all _ (fun t=>by
        change ‖V β t*P β t 0‖≤A t
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (cubicWrappedPair_bound prior hΓ (by linarith) hΩ g t 0)).trans
          (cubicCenteredThermalKernel_domination hΩ g hβ t))
    · exact hI
    · exact ae_of_all _ (fun t=>by simpa only [sub_zero] using (hK t).mul (hG t 0))
  · apply tendsto_integral_filter_of_dominated_convergence (fun p : ℝ×ℝ=>A p.1*A p.2)
    · filter_upwards [hVM,hPP] with β hβ hPβ
      exact (((hβ.comp measurable_fst).mul (hβ.comp measurable_snd)).mul hPβ).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with β hβ
      exact ae_of_all _ (fun p=>by
        change ‖V β p.1*V β p.2*P β p.1 p.2‖≤A p.1*A p.2
        rw [Real.norm_eq_abs,abs_mul,abs_mul]
        have ha₁ := cubicCenteredThermalKernel_domination hΩ g hβ p.1
        have ha₂ := cubicCenteredThermalKernel_domination hΩ g hβ p.2
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (cubicWrappedPair_bound prior hΓ (by linarith) hΩ g p.1 p.2)).trans
          (mul_le_mul ha₁ ha₂ (abs_nonneg _) ((abs_nonneg _).trans ha₁)))
    · exact hI.mul_prod hI
    · exact ae_of_all _ (fun p=>((hK p.1).mul (hK p.2)).mul (hG p.1 p.2))

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_cubic_thermal_contractions
#print axioms SK.PhysicalRenewal.Mehl.original_cubic_thermal_contractions_tendsto_line
end

-- SOURCE: SKFockGroundCubicPrintedEstimate.lean
noncomputable section


namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set SKFock SKCold Marked
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace

variable {I J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- The susceptibility coefficient is exactly the bare ordinary time
integral, retaining its physical factor of two. -/
theorem originalBareTime_integral_eq_mode_susceptibility (Ω g : J→ℝ)
    (hΩ : ∀j,0<Ω j) :
    (∫ t,originalBareTime Ω g t)=∑ j,2*(g j)^2/Ω j := by
  unfold originalBareTime
  rw [integral_finsetSum Finset.univ
    (fun j _=>((Transfer.free_integral _ (hΩ j)).1).const_mul _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,(Transfer.free_integral _ (hΩ j)).2]
  ring

omit [DecidableEq J] in
/-- The unbounded cubic is used only on the original normalized path
side. Exact conditional Gaussian algebra gives the physical bound,
with the same two physical contractions on the actual same ring. -/
theorem original_thermal_cubic_printed_estimate
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 1≤β)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) :
    let K := originalFoldedBath Ω g β
    let P := originalCubicSpinGibbs Γ β K
    (-(∫ y,sourceCubicOnSpinPath β K y ∂P))≤
      3*K 0*cubicThermalQ Ω g Γ β+(∫ t,originalBareTime Ω g t)*cubicThermalT Ω g Γ β := by
  intro K P
  have hb : 0<β := by linarith
  let _ := original_cubic_spinGibbs_probability prior hΓ hb hΩ g
  let χ := ∑ j,2*(g j)^2/Ω j
  let v := Real.toNNReal (K 0)
  let m := originalSourceLinearForce β K
  have hχ : 0≤χ := Finset.sum_nonneg (fun j _=>by have := hΩ j; positivity)
  have hK : Measurable K := (original_foldedBath_continuous hΩ g hb).measurable
  have hm : Measurable m := originalSourceLinearForce_measurable β hK
  have hS := integrated_negative_spin_gaussian_cubic_le P
    (fun y=>-signP y 0) (fun y=>-m y) (signCoordP 0).neg hm.neg χ hχ v
    (ae_of_all _ (fun y=>by rw [abs_neg,signUnitP]))
    (ae_of_all _ (fun y=>by rw [abs_neg]; exact original_source_linear_force_cap hΩ g hb y))
  simp only [neg_neg,neg_mul_neg,neg_sq,gaussian_cubic_moment] at hS
  change -(∫ y,sourceCubicOnSpinPath β K y ∂P)≤
    3*(v:ℝ)*(∫ y,signP y 0*m y ∂P)+χ*(∫ y,(m y)^2 ∂P) at hS
  have hQ := original_cubic_thermal_contractions prior hΓ hβ hΩ g
  change (∫ y,signP y 0*m y ∂P)=cubicThermalQ Ω g Γ β ∧
    (∫ y,(m y)^2 ∂P)=cubicThermalT Ω g Γ β at hQ
  rw [hQ.1,hQ.2,show (v:ℝ)=K 0 from
    Real.coe_toNNReal _ (original_folded_osc_nonneg hΩ g hb 0)] at hS
  rw [originalBareTime_integral_eq_mode_susceptibility Ω g hΩ]
  exact hS

/-- Literal original finite-mode source cubic bound after the physical
β→∞ limit. It concerns the genuine full original ground eigenspace,
not a chosen pure state and not a covariance assumption. -/
theorem original_ground_cubic_printed_estimate
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (hχ : (∫ t,originalBareTime Ω g t)<Γ)
    (b : HilbertBasis I ℝ (Fock J)) (E : I→ℝ) (u : I→bathDomain Ω)
    (hu : ∀i,(u i:Fock J)=b i) (he : ∀i,coupled Ω hΩ Γ g (u i)=E i • b i)
    (i₀ : I) (hmin : ∀ i,E i₀≤E i)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) :
    let K := originalBareTime Ω g
    let G := uncappedFreeLineValue μ K
    let hEu (i : I) : coupled Ω hΩ Γ g (u i)=E i • (u i).1 := (hu i).symm ▸ he i
    (-originalGroundCubicMean Ω hΩ Γ g E u hEu i₀)≤
      3*K 0*(∫ t,K t*G t)+(∫ t,K t)*cubicWardTriple K G := by
  intro K G hEu
  have hC := original_thermal_signed_cubic_tendsto_ground prior hΓ hΩ g b E u hu he i₀ hmin U hU
  have hQ := original_cubic_thermal_contractions_tendsto_line prior hΓ hΩ g hχ b E u hu he
  dsimp only at hC hQ
  have hK := originalFoldedBath_tendsto_originalBare hΩ g 0
  apply le_of_tendsto_of_tendsto hC.neg
    (((hK.const_mul 3).mul hQ.1).add (hQ.2.const_mul (∫ t,K t)))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with β hβ
  exact original_thermal_cubic_printed_estimate prior hΓ hβ hΩ g

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_thermal_cubic_printed_estimate
#print axioms SK.PhysicalRenewal.Mehl.original_ground_cubic_printed_estimate
end

-- SOURCE: SKFockActualCutoffFifth.lean
noncomputable section


namespace SKFock

open Filter MeasureTheory Set SKCold Marked SK.PhysicalRenewal.Mehl
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace

/-- The two literal forms of the finite bath passed to both the physical
Hamiltonian and the fixed-source spin loop. -/
theorem originalBareTime_eq_bareTime (σ : Measure ℝ) (n : ℕ) :
    originalBareTime (cutoffGrid n) (oscillatorCoupling σ n)=bareTime σ n := by
  funext t
  unfold originalBareTime bareTime oscillatorCoupling
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.sq_sqrt (show 0≤cutoffWeight σ n j from measureReal_nonneg)]

theorem CutoffGround.gibbsMixLaw_fifth_integrable {σ : Measure ℝ} {Γ : ℝ} {n : ℕ}
    (b : CutoffGround σ Γ n) : Integrable (fun w : ℝ=>|w|^5) b.gibbsMixLaw := by
  let Ω := cutoffGrid n
  let g := oscillatorCoupling σ n
  have hΩ := cutoffGrid_pos n
  have hb (i : _) : ∃ u : bathDomain Ω,(u:Fock _)=b.basis i ∧
      coupled Ω hΩ Γ g u=b.energy i • b.basis i := ⟨b.vec i,b.vec_exact i,b.eigen i⟩
  have hG := original_gibbs_summable Ω hΩ Γ g b.basis b.energy hb 1 zero_lt_one
  have hG' : Summable (fun i=>Real.exp (-(b.energy i))) := by simpa only [neg_one_mul] using hG
  let _ := groundLabels_finite b.energy b.i₀ hG'
  apply actualGroundSpinMeasure_absMoment_integrable _ b.minimizing
  intro i
  obtain ⟨_,_,hs,_⟩ := original_spin_fifth_exact_row Ω hΩ Γ g b.basis b.energy b.vec
    b.vec_exact b.eigen i.1
  simpa only [i.property] using hs

/-- Exact physical strict finite cutoff fifth estimate, with the true
finite ground overlap and triple on the identical oscillator line.
The only response input is the already constructively checked cold
identification of its original marked Gibbs law. -/
theorem original_actual_fixed_cutoff_fifth_bound
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (σ : Measure ℝ) (n : ℕ)
    (b : CutoffGround σ Γ n) (hχ : (∫ t,bareTime σ n t)<Γ)
    (hχ₁ : (∫ t,bareTime σ n t)≤1) (hK₀ : bareTime σ n 0≤1)
    (hG : ∀ t,uncappedFreeLineValue μ (bareTime σ n) t=b.gibbsMixLag t) :
    let M := 2*(∫ w,|w| ∂b.gibbsMixLaw)
    let Mb := ∑ j,2*cutoffGrid n j*(oscillatorCoupling σ n j)^2
    let Q := ∫ t,bareTime σ n t*b.gibbsMixLag t
    let T := cubicWardTriple (bareTime σ n) b.gibbsMixLag
    (∫⁻ w,ENNReal.ofReal (|w|^5) ∂b.gibbsMixLaw)≤
      ENNReal.ofReal ((16*Γ^4*M+16*Γ^2*Mb+(128*Γ^4+192*Γ^2)*Q+64*Γ^2*T)/2) := by
  classical
  intro M Mb Q T
  let Ω := cutoffGrid n
  let g := oscillatorCoupling σ n
  have hΩ := cutoffGrid_pos n
  obtain ⟨U,hU⟩ := finiteMode_spatial_unitary hΩ
  have hB : originalBareTime Ω g=bareTime σ n := originalBareTime_eq_bareTime σ n
  have hχ' : (∫ t,originalBareTime Ω g t)<Γ := by rwa [hB]
  have hCub := original_ground_cubic_printed_estimate prior hΓ hΩ g hχ' b.basis b.energy
    b.vec b.vec_exact b.eigen b.i₀ b.minimizing U hU
  dsimp only at hCub
  rw [hB,funext hG] at hCub
  have hFin := original_groundMixture_fifth_line_exact Ω hΩ Γ g b.basis b.energy b.vec
    b.vec_exact b.eigen b.i₀ b.minimizing
  dsimp only at hFin
  have hF(t : ℝ) : (∑ j,(g j)^2*Transfer.free (Ω j) t)=bareTime σ n t := congrFun hB t
  simp_rw [hF] at hFin
  let hEu (i : _) : coupled Ω hΩ Γ g (b.vec i)=b.energy i • (b.vec i).1 :=
    (b.vec_exact i).symm ▸ b.eigen i
  let C := originalGroundCubicMean Ω hΩ Γ g b.energy b.vec hEu b.i₀
  let m₅ := ∫ w,|w|^5 ∂b.gibbsMixLaw
  have hSum : Mb=2*(∑ j,Ω j*(g j)^2) := by
    unfold Mb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change m₅=16*Γ^4*(∫ w,|w| ∂b.gibbsMixLaw)+64*Γ^4*Q+
      16*Γ^2*(∑ j,Ω j*(g j)^2)-32*Γ^2*C at hFin
  have hFive : 2*m₅=16*Γ^4*M+16*Γ^2*Mb+128*Γ^4*Q-64*Γ^2*C := by
    rw [hFin,hSum]
    unfold M
    ring
  have hG₀ (t : ℝ) : 0≤b.gibbsMixLag t :=
    integral_nonneg (fun w=>Real.exp_nonneg _)
  have hQ : 0≤Q := integral_nonneg (fun t=>mul_nonneg (bareTime_nonneg σ n t) (hG₀ t))
  have hT : 0≤T := integral_nonneg (fun p=>mul_nonneg (mul_nonneg
    (bareTime_nonneg σ n p.1) (bareTime_nonneg σ n p.2)) (hG₀ (p.1-p.2)))
  have hbnd := original_fifth_bound_of_exact_cubic Γ M Mb Q T
    (bareTime σ n 0) (∫ t,bareTime σ n t) C m₅ hQ hT hK₀ hχ₁ hFive hCub
  rw [←ofReal_integral_eq_lintegral_ofReal b.gibbsMixLaw_fifth_integrable
    (ae_of_all _ (fun _=>pow_nonneg (abs_nonneg _) _))]
  apply ENNReal.ofReal_le_ofReal
  change m₅≤_
  linarith

end SKFock

#print axioms SKFock.original_actual_fixed_cutoff_fifth_bound
end

-- SOURCE: SKFockCanonicalActualFifth.lean
noncomputable section


namespace SKCold

open Filter MeasureTheory Set Marked SKFock
open scoped Topology ENNReal NNReal BigOperators

private theorem normalized_free_spectral_lag_abs {σ : ProbabilityMeasure ℝ}
    (h : ∀ᵐ w ∂(σ : Measure ℝ),0≤w) (t : ℝ) :
    |Passive.line (σ : Measure ℝ) t|≤1 := by
  unfold Passive.line
  have h0 : ∀ᵐ w ∂(σ : Measure ℝ),0≤Real.exp (-w*|t|) := ae_of_all _ (fun _=>Real.exp_nonneg _)
  rw [abs_of_nonneg (integral_nonneg_of_ae h0)]
  have hb : ∀ᵐ w ∂(σ : Measure ℝ),Real.exp (-w*|t|)≤1 :=
    h.mono (fun w hw=>Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hw) (abs_nonneg _)))
  simpa only [integral_const,probReal_univ,smul_eq_mul,mul_one] using
    (integral_mono_of_nonneg h0 (integrable_const (1:ℝ)) hb)

private theorem same_original_positive_lag_spectrum {Γ : ℝ} {K : ℝ→ℝ}
    (s t : PhysicalPicardSpectrum Γ K) : s.law=t.law := by
  apply SK.cold_laplace_unique s.nonneg t.nonneg
  intro k
  have he (a : PhysicalPicardSpectrum Γ K) : SK.coldLaplaceLag a.law (k:ℝ)=K k := by
    rw [a.lag]
    unfold SK.coldLaplaceLag Passive.line
    apply integral_congr_ae
    exact ae_of_all _ (fun w=>by
      rw [abs_of_nonneg (Nat.cast_nonneg k),Real.exp_eq_exp]
      ring)
  exact (he s).trans (he t).symm

/-- The exact source fifth moment on the actual canonical fixed-point
law, taking the original fixed-mode cold limit before removing the
oscillator cutoff. The same positive law as the second/third Ward is
identified by its actual positive Laplace lags. -/
theorem physicalFixedPoint_original_fifth_ward
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 1<Γ) (K : ColdIterBath)
    (input : PhysicalPicardSpectrum Γ K.val) (hI : Integrable K.val)
    (hMass : (∫ t,K.val t)≤1) (hFix : ∀ t,(physicalFreeLineUpdate μ K).val t=K.val t)
    (hFK : CanonicalPicardMarkedGibbsGate μ Γ) :
    Integrable (fun w : ℝ=>|w|^5) (input.law : Measure ℝ) ∧
      2*(∫ w,w^5 ∂(input.law : Measure ℝ))≤
      (16*Γ^4+16*Γ^2)*(2*∫ w,w ∂(input.law : Measure ℝ))+
        (128*Γ^4+192*Γ^2)*(∫ t,(K.val t)^2)+
        64*Γ^2*(∫ t,K.val t*(∫ u,K.val u*K.val (-t-u))) := by
  have hΓ₀ : 0<Γ := zero_lt_one.trans hΓ
  let σ : ProbabilityMeasure ℝ := input.law
  have hp : ∀ᵐ w ∂(σ : Measure ℝ),0<w := input.positive_of_integrable hI
  have hσ : (σ : Measure ℝ).real univ=1 := probReal_univ
  have hi₂ : Integrable (fun w : ℝ=>w^2) (σ : Measure ℝ) :=
    ⟨(measurable_id.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun w=>sq_nonneg w))).mpr
        (input.ward.trans_lt ENNReal.ofReal_lt_top)⟩
  have hi₁ : Integrable (id : ℝ→ℝ) (σ : Measure ℝ) := by
    refine ((integrable_const 1).add hi₂).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [hp] with w hw
    change ‖w‖≤1+w^2
    rw [Real.norm_of_nonneg hw.le]
    nlinarith [sq_nonneg (w-1/2)]
  obtain ⟨hχ,hId⟩ := input.susceptibility hI
  have hs : (∫ w,2/w ∂(σ : Measure ℝ))<Γ := by rw [←hId]; exact hMass.trans_lt hΓ
  have hs₁ : (∫ w,2/w ∂(σ : Measure ℝ))≤1 := by rw [←hId]; exact hMass
  let J (n : ℕ) := canonicalCutoffColdBath (σ : Measure ℝ) hp hσ n
  have hN (n : ℕ) (t : ℝ) : 0≤(J n).val t := bareTime_nonneg (σ : Measure ℝ) n t
  have hL (n : ℕ) (t : ℝ) : (J n).val t≤K.val t :=
    (bareTime_le_line (σ : Measure ℝ) n t hp).trans_eq (input.lag t).symm
  have hK₀ (t : ℝ) : 0≤K.val t := (hN 0 t).trans (hL 0 t)
  obtain ⟨e,he,hU⟩ := bareTime_global_uniform_bound (σ : Measure ℝ) hp hχ
  have hLim (t : ℝ) : Tendsto (fun n=>(J n).val t) atTop (𝓝 (K.val t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,abs_sub_comm,input.lag t]
    exact (hU n t).trans_lt hn
  have hPacket (n : ℕ) : ∃ b : CutoffGround (σ : Measure ℝ) Γ n,
      ∀ β>0,∀ t,0<abs t→abs t<β/2→
        physicalCyclicResponse μ β (bareTime (σ : Measure ℝ) n) t=b.gibbsSpinLag β t :=
    hFK σ n ⟨hp,hχ,hs⟩
  choose b htrace using hPacket
  have hEq (n : ℕ) (t : ℝ) : (physicalFreeLineUpdate μ (J n)).val t=(b n).gibbsMixLag t := by
    by_cases h0 : t=0
    · subst t
      let _ := (b n).gibbsMixLaw_probability
      rw [physicalFreeLineUpdate_at_zero]
      simp only [CutoffGround.gibbsMixLag,Passive.line,abs_zero,mul_zero,
        Real.exp_zero,integral_const,probReal_univ,smul_eq_mul,mul_one]
    · obtain ⟨hc,hi,hE,hP,hm,hS⟩ := canonicalCutoffColdBath_exact (σ : Measure ℝ) hp hσ hχ Γ hs n
      have hA := physicalFixedBath_circle_to_line prior hΓ₀ (J n) hc hi hE hP hm hS t
      apply tendsto_nhds_unique hA
      refine ((b n).gibbsSpinLag_tendsto t).congr' ?_
      filter_upwards [eventually_gt_atTop (2*|t|)] with β hβ
      exact (htrace n β (by linarith [abs_nonneg t]) t (abs_pos.mpr h0) (by linarith)).symm
  let sel (n : ℕ) : PhysicalPicardSpectrum Γ (physicalFreeLineUpdate μ (J n)).val :=
    ⟨(b n).gibbsMixProbability,(b n).gibbsMixLaw_nonnegative_support,(b n).gibbsMixLaw_ward_exact.le,hEq n⟩
  have hOrig := physicalFreeLineUpdate_tendsto_of_lower_bath prior hΓ₀ K J hN hL hLim
  obtain ⟨s,φ,hφ,hWeak⟩ := physicalPicardSpectrum_of_pointwise_limit sel hOrig
  let S : PhysicalPicardSpectrum Γ K.val := ⟨s.law,s.nonneg,s.ward,
    fun t=>(hFix t).symm.trans (s.lag t)⟩
  have hIdσ : s.law=σ := same_original_positive_lag_spectrum S input
  have hw : Tendsto (fun j=>(b (φ j)).gibbsMixProbability) atTop (𝓝 σ) := by
    rw [hIdσ] at hWeak
    exact hWeak
  have hG (t : ℝ) : Tendsto (fun j=>(b (φ j)).gibbsMixLag t) atTop (𝓝 (K.val t)) := by
    rw [←hFix t]
    exact ((hOrig t).comp hφ.tendsto_atTop).congr (fun j=>hEq (φ j) t)
  let M j := 2*(∫ w,|w| ∂(b (φ j)).gibbsMixLaw)
  let Mb j := ∑ l,2*cutoffGrid (φ j) l*(oscillatorCoupling (σ : Measure ℝ) (φ j) l)^2
  let Q j := ∫ t,bareTime (σ : Measure ℝ) (φ j) t*(b (φ j)).gibbsMixLag t
  let T j := cubicWardTriple (bareTime (σ : Measure ℝ) (φ j)) (b (φ j)).gibbsMixLag
  let m := 2*(∫ w,w ∂(σ : Measure ℝ))
  let q := ∫ t,(K.val t)^2
  let t₃ := cubicWardTriple K.val K.val
  have hM : Tendsto M atTop (𝓝 m) := by
    have h := weak_abs_moment_tendsto_of_next_cap 1 hw (4*Γ^2) (by positivity)
      (fun j=>by
        change (∫⁻ w,ENNReal.ofReal (|w|^(1+1)) ∂(b (φ j)).gibbsMixLaw)≤_
        simpa only [Nat.reduceAdd,sq_abs] using (b (φ j)).gibbsMixLaw_ward_exact.le)
    simp only [pow_one] at h
    have hEqAbs : (∫ w,|w| ∂(σ : Measure ℝ))=∫ w,w ∂(σ : Measure ℝ) :=
      integral_congr_ae (input.nonneg.mono (fun _ hw=>abs_of_nonneg hw))
    rw [hEqAbs] at h
    exact h.const_mul 2
  have hMb : Tendsto Mb atTop (𝓝 m) :=
    (original_cutoff_bare_first_tendsto (σ : Measure ℝ) hp hi₁).comp hφ.tendsto_atTop
  have hd (j : ℕ) (t : ℝ) : |(b (φ j)).gibbsMixLag t|≤1 :=
    normalized_free_spectral_lag_abs (σ:=(b (φ j)).gibbsMixProbability)
      (b (φ j)).gibbsMixLaw_nonnegative_support t
  have hQ : Tendsto Q atTop (𝓝 q) := by
    apply tendsto_integral_of_dominated_convergence K.val
    · intro j
      let _ := (b (φ j)).gibbsMixLaw_finite
      exact ((bareTime_continuous (σ : Measure ℝ) (φ j)).measurable.mul
        (b (φ j)).gibbsMixLag_measurable).aestronglyMeasurable
    · exact hI
    · intro j
      exact ae_of_all _ (fun t=>by
        rw [norm_mul,Real.norm_of_nonneg (bareTime_nonneg (σ : Measure ℝ) (φ j) t),Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (hN _ t) (hd j t)).trans (hL _ t))
    · exact ae_of_all _ (fun t=>by
        simp only [pow_two]
        exact ((hLim t).comp hφ.tendsto_atTop).mul (hG t))
  have hT : Tendsto T atTop (𝓝 t₃) := by
    apply cubicWardTriple_tendsto _ _ _ _ K.val hI hK₀
    · exact fun j=>(bareTime_continuous (σ : Measure ℝ) (φ j)).measurable
    · intro j
      let _ := (b (φ j)).gibbsMixLaw_finite
      exact (b (φ j)).gibbsMixLag_measurable
    · exact Eventually.of_forall (fun j t=>⟨by
        rw [abs_of_nonneg (bareTime_nonneg (σ : Measure ℝ) (φ j) t)]
        exact hL _ t,hd j t⟩)
    · exact fun t=>(hLim t).comp hφ.tendsto_atTop
    · exact hG
  have hCut (j : ℕ) := original_actual_fixed_cutoff_fifth_bound prior hΓ₀ (σ : Measure ℝ)
    (φ j) (b (φ j)) ((bareTime_actual_mass_upper (σ : Measure ℝ) hp hχ (φ j)).trans_lt hs)
    ((bareTime_actual_mass_upper (σ : Measure ℝ) hp hχ (φ j)).trans hs₁)
    ((hL (φ j) 0).trans ((le_abs_self _).trans (K.property.2 0)))
    (fun t=>(uncappedFreeLineValue_eq (J (φ j)) t).trans (hEq (φ j) t))
  have hfive := original_fifth_printed_canonical_of_cutoff hw Γ M Mb Q T m q t₃ hM hMb hQ hT hCut
  have hF : Integrable (fun w : ℝ=>|w|^5) (σ : Measure ℝ) :=
    ⟨((continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.pow_const 5).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun w=>pow_nonneg (abs_nonneg w) _))).mpr
        (hfive.trans_lt ENNReal.ofReal_lt_top)⟩
  have ht₃ : 0≤t₃ := integral_nonneg (fun p=>mul_nonneg (mul_nonneg (hK₀ p.1) (hK₀ p.2)) (hK₀ _))
  have hm : 0≤m := mul_nonneg (by norm_num) (integral_nonneg_of_ae input.nonneg)
  have hq : 0≤q := integral_nonneg (fun t=>sq_nonneg _)
  have hBd : 0≤((16*Γ^4+16*Γ^2)*m+(128*Γ^4+192*Γ^2)*q+64*Γ^2*t₃)/2 := by positivity
  have hInt := (ENNReal.ofReal_le_ofReal_iff hBd).mp (by
    rw [ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ (fun w=>pow_nonneg (abs_nonneg w) _))]
    exact hfive)
  have hS (w : ℝ) (h : 0≤w) : |w|^5=w^5 := by rw [abs_of_nonneg h]
  rw [integral_congr_ae (input.nonneg.mono hS)] at hInt
  have hEven : Function.Even K.val := fun t=>by
    rw [input.lag (-t),input.lag t]
    unfold Passive.line
    simp only [abs_neg]
  have hConv := cubicWardTriple_even_convolution K.val hI K.property.1 hEven K.property.2
  change t₃ = _ at hConv
  rw [hConv] at hInt
  refine ⟨hF,?_⟩
  have h := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hInt
  dsimp only [m,q] at h
  linarith only [h]

end SKCold

#print axioms SKCold.physicalFixedPoint_original_fifth_ward
end

-- SOURCE: SKOriginalCanonicalThresholdFifthComplete.lean
noncomputable section


namespace SKCold

open MeasureTheory Set Marked SKCold.R102Threshold
open scoped ENNReal

/-- No caller-supplied fifth numerical datum: the same actual least
Picard spectral probability enters the fully physical fifth Ward. -/
theorem original_canonical_r102_fifth_gate
    {m : Measure PathP} [IsProbabilityMeasure m] (prior : RateP g m) :
    R102ActualCanonicalFifthGate m := by
  have hg : 1<g := by norm_num [g]
  have hg₀ : 0<g := zero_lt_one.trans hg
  intro s hi hm
  have h := physicalFixedPoint_original_fifth_ward prior hg (physicalLineLeast m) s hi hm
    (physicalLineLeast_fixed prior hg₀) (canonicalPicardMarkedGibbsGate_original prior hg₀)
  have hAbs (p : ℕ) : Deficit.moment (s.law : Measure ℝ) p=∫ w,w^p ∂(s.law : Measure ℝ) :=
    integral_congr_ae (s.nonneg.mono (fun _ h=>congrArg (fun a : ℝ=>a^p) (abs_of_nonneg h)))
  refine ⟨h.1,?_⟩
  have hG : G^2=g^4 := by unfold G; ring
  rw [hAbs,hAbs,hG]
  simpa only [pow_one,G] using h.2

/-- Actual physical sharp canonical threshold without an external
oscillator/clipping/fifth moment premise. The original many-spin
thermodynamic selection is a separate theorem and not claimed here. -/
theorem original_canonical_sharp_threshold_complete
    (m : ℝ→Measure PathP) [∀ q,IsProbabilityMeasure (m q)] (prior : RateFamily m) :
    let q := PhysicalCapThreshold m
    PhysicalCapRates m=Ici q ∧ g<q ∧ q<(19/10:ℝ) ∧
    lineMass (physicalLineLeast (m q))=1 ∧
    ∀ r>q,lineMass (physicalLineLeast (m r))<1 := by
  have hg₀ : 0<g := by norm_num [g]
  exact original_canonical_sharp_threshold_from_actual_fifth m prior
    (original_canonical_r102_fifth_gate (prior g hg₀))

end SKCold

#print axioms SKCold.original_canonical_r102_fifth_gate
#print axioms SKCold.original_canonical_sharp_threshold_complete
end

#check SKCold.physicalFixedPoint_original_fifth_ward
#check SKCold.original_canonical_r102_fifth_gate
#check SKCold.original_canonical_sharp_threshold_complete
