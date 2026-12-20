module
public import SKNativeOpenStationaryRow
public import SKNativeOpenMassFubini
public import SKColdOriginalHighFieldCap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

theorem orderedWindowPair_joint_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T : ℝ) (K : ColdIterBath) : Measurable (fun p : ℝ×ℝ=>orderedWindowPair μ T K p.1 p.2) := by
  have hW := Real.measurable_exp.comp (freeAction_meas K.property.1 T)
  have h1 : Measurable (fun p : (ℝ×ℝ)×PathP=>signP p.2 p.1.1) :=
    (signJointP proofGridP).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have h2 : Measurable (fun p : (ℝ×ℝ)×PathP=>signP p.2 p.1.2) :=
    (signJointP proofGridP).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h : StronglyMeasurable (Function.uncurry
      (fun p : ℝ×ℝ=>fun y : PathP=>freeWeight T K.val y*(signP y p.1*signP y p.2))) :=
    ((hW.comp measurable_snd).mul (h1.mul h2)).stronglyMeasurable
  exact (h.integral_prod_right (ν:=μ)).measurable.div_const _

private theorem windowPair_integrable {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T : ℝ) (K : ColdIterBath) (s : ℝ) : Integrable (orderedWindowPair μ T K s) (freeTime T) :=
  (integrable_const (1:ℝ)).mono' (orderedWindowPair_left_meas T K s).aestronglyMeasurable
    (Eventually.of_forall fun t=>by
      rw [Real.norm_eq_abs]
      exact orderedWindowPair_abs_le_one T K s t)

private theorem ae_freeTime (T : ℝ) : ∀ᵐ t ∂freeTime T,t∈Icc (-T) T :=
  ae_restrict_mem measurableSet_Icc

private theorem ae_freeTime_prod (T : ℝ) :
    ∀ᵐ p : ℝ×ℝ ∂((freeTime T).prod (freeTime T)),p.1∈Icc (-T) T ∧ p.2∈Icc (-T) T := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [ae_freeTime T] with u hu
  filter_upwards [ae_freeTime T] with v hv
  exact ⟨hu,hv⟩

theorem physical_window_ordered_mass {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ T : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hT : 0≤T) (K J : ColdIterBath)
    (hK : ∀ t,0≤K.val t) (hle : ∀ t,K.val t≤J.val t)
    (hKI : Integrable K.val) (hJI : Integrable J.val)
    (hLineI : Integrable (physicalFreeLineUpdate μ J).val) :
    (∫ t,orderedWindowPair μ T J 0 t ∂freeTime T)-
      (∫ t,orderedWindowPair μ T K 0 t ∂freeTime T)≤
      lineMass (physicalFreeLineUpdate μ J)*(∫ t,orderedWindowPair μ T K 0 t ∂freeTime T)*
        (lineMass J-lineMass K) := by
  let τ := freeTime T
  let W := Icc (-T) T
  let A₀ := orderedWindowPair μ T K 0
  let A := fun u=>max 0 (A₀ u)
  let G₀ := fun p : ℝ×ℝ=>orderedWindowPair μ T J p.1 p.2
  let G := fun p : ℝ×ℝ=>if p.1∈W then max 0 (G₀ p) else 0
  let d := fun t=>J.val t-K.val t
  let D₁ := fun p : ℝ×ℝ=>d (p.1-p.2)
  let D₂ := fun p : ℝ×ℝ=>d (p.2-p.1)
  let F := (physicalFreeLineUpdate μ J).val
  let L := ∫ t,d t
  let M := ∫ t,F t
  have h0 : (0:ℝ)∈W := ⟨by linarith,hT⟩
  have hJ (t : ℝ) : 0≤J.val t := (hK t).trans (hle t)
  have hF (t : ℝ) : 0≤F t := (physicalFreeLineUpdate_pos prior hΓ hJ t).le
  have hDn (t : ℝ) : 0≤d t := sub_nonneg.mpr (hle t)
  have hDb (t : ℝ) : d t≤2 := le_trans (le_abs_self _) ((abs_sub _ _).trans (by linarith [K.property.2 t,J.property.2 t]))
  have hdm : Measurable d := J.property.1.sub K.property.1
  have hdI : Integrable d := hJI.sub hKI
  have hL : 0≤L := integral_nonneg hDn
  have hM : 0≤M := integral_nonneg hF
  have hA : Measurable A := measurable_const.max (orderedWindowPair_left_meas T K 0)
  have hG : Measurable G := (measurable_const.max (orderedWindowPair_joint_meas T J)).ite
    (measurable_fst measurableSet_Icc) measurable_const
  have hAn (u : ℝ) : 0≤A u ∧ A u≤1 :=
    ⟨le_max_left _ _,max_le zero_le_one ((abs_le.mp (orderedWindowPair_abs_le_one T K 0 u)).2)⟩
  have hGn (p : ℝ×ℝ) : 0≤G p ∧ G p≤1 := by
    by_cases hp : p.1∈W
    · simp only [G,if_pos hp]
      exact ⟨le_max_left _ _,max_le zero_le_one ((abs_le.mp (orderedWindowPair_abs_le_one T J p.1 p.2)).2)⟩
    · simp only [G,if_neg hp]
      exact ⟨le_rfl,zero_le_one⟩
  have hAr (u : ℝ) (hu : u∈W) : A u=A₀ u :=
    max_eq_right (orderedWindowPair_nonneg prior hΓ K hK h0 hu)
  have hGr (u t : ℝ) (hu : u∈W) (ht : t∈W) : G (u,t)=G₀ (u,t) := by
    simp only [G,if_pos hu]
    exact max_eq_right (orderedWindowPair_nonneg prior hΓ J hJ hu ht)
  have hD₁ : Measurable D₁ := hdm.comp (measurable_fst.sub measurable_snd)
  have hD₂ : Measurable D₂ := hdm.comp (measurable_snd.sub measurable_fst)
  have hD₁n (q : ℝ×ℝ) : 0≤D₁ q ∧ D₁ q≤2 := ⟨hDn _,hDb _⟩
  have hD₂n (q : ℝ×ℝ) : 0≤D₂ q ∧ D₂ q≤2 := ⟨hDn _,hDb _⟩
  have hτ : τ≤(volume : Measure ℝ) := Measure.restrict_le_self
  have hR₁ (u : ℝ) : (∫ v,D₁ (u,v) ∂τ)≤L := by
    change (∫ v,d (u-v) ∂τ)≤L
    calc
      _ ≤ ∫ v,d (u-v) := integral_mono_measure hτ (Eventually.of_forall fun v=>hDn (u-v))
        (hdI.comp_sub_left u)
      _ = L := integral_sub_left_eq_self d volume u
  have hR₂ (u : ℝ) : (∫ v,D₂ (u,v) ∂τ)≤L := by
    change (∫ v,d (v-u) ∂τ)≤L
    calc
      _ ≤ ∫ v,d (v-u) := integral_mono_measure hτ (Eventually.of_forall fun v=>hDn (v-u))
        (hdI.comp_sub_right u)
      _ = L := integral_sub_right_eq_self d u
  have hGR (v : ℝ) : (∫ t,G (v,t) ∂τ)≤M := by
    by_cases hv : v∈W
    · have hI : Integrable (fun t=>F (t-v)) volume := hLineI.comp_sub_right v
      calc
        _ = ∫ t,G₀ (v,t) ∂τ := by
          apply integral_congr_ae
          filter_upwards [ae_freeTime T] with t ht
          exact hGr v t hv ht
        _ ≤ ∫ t,F (t-v) ∂τ := integral_mono_ae (windowPair_integrable T J v) (hI.mono_measure hτ)
          (by
            filter_upwards [ae_freeTime T] with t ht
            exact physicalWindow_pair_le_line_lag prior hΓ J hJ hv ht)
        _ ≤ ∫ t,F (t-v) := integral_mono_measure hτ (Eventually.of_forall fun t=>hF (t-v)) hI
        _ = M := integral_sub_right_eq_self F v
    · have hz : (fun t=>G (v,t))=fun _=>0 := funext fun t=>if_neg hv
      rw [hz,integral_zero]
      exact hM
  have hBound₁ := orderedTri_integral_le (τ:=τ) hD₁ hA hG hD₁n hAn hGn hL hM hR₁ hGR
  have hBound₂ := orderedTri_integral_le (τ:=τ) hD₂ hA hG hD₂n hAn hGn hL hM hR₂ hGR
  have hEqA : (∫ t,A t ∂τ)=∫ t,A₀ t ∂τ := by
    apply integral_congr_ae
    filter_upwards [ae_freeTime T] with t ht
    exact hAr t ht
  have hPoint (t : ℝ) (ht : t∈W) :
      orderedWindowPair μ T J 0 t-A₀ t≤orderedTri τ D₁ A G t/2+orderedTri τ D₂ A G t/2 := by
    let B := fun u=>G₀ (u,t)
    have h₁ : nativeWindowBilinear T d A₀ B=orderedTri τ D₁ A G t/2 := by
      unfold nativeWindowBilinear orderedTri
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_freeTime_prod T] with q hq
      simp only [D₁,hAr q.1 hq.1,hGr q.2 t hq.2 ht,B]
    have h₂ : nativeWindowBilinear T d B A₀=orderedTri τ D₂ A G t/2 := by
      unfold nativeWindowBilinear orderedTri
      congr 1
      calc
        _ = ∫ q : ℝ×ℝ,d (q.2-q.1)*(B q.2*A₀ q.1) ∂(τ.prod τ) :=
          (integral_prod_swap (μ:=τ) (ν:=τ) (fun q : ℝ×ℝ=>d (q.1-q.2)*(B q.1*A₀ q.2))).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [ae_freeTime_prod T] with q hq
          simp only [D₂,hAr q.1 hq.1,hGr q.2 t hq.2 ht,B,mul_comm (G₀ (q.2,t))]
    have h := physical_ordered_window_current prior hΓ h0 ht K J hK hle
    change orderedWindowPair μ T J 0 t-A₀ t≤nativeWindowBilinear T d A₀ B+nativeWindowBilinear T d B A₀ at h
    rwa [h₁,h₂] at h
  have hI₁ := orderedTri_integrable (τ:=τ) hD₁ hA hG hD₁n hAn hGn
  have hI₂ := orderedTri_integrable (τ:=τ) hD₂ hA hG hD₂n hAn hGn
  have hI₀ := (windowPair_integrable (μ:=μ) T J 0).sub (windowPair_integrable (μ:=μ) T K 0)
  have hI := (hI₁.div_const 2).add (hI₂.div_const 2)
  have h : (∫ t,orderedWindowPair μ T J 0 t-A₀ t ∂τ)≤
      ∫ t,orderedTri τ D₁ A G t/2+orderedTri τ D₂ A G t/2 ∂τ :=
    integral_mono_ae hI₀ hI (by
      filter_upwards [ae_freeTime T] with t ht
      exact hPoint t ht)
  have hdeq : L=lineMass J-lineMass K := integral_sub hJI hKI
  rw [integral_sub (windowPair_integrable T J 0) (windowPair_integrable T K 0),
    integral_add (hI₁.div_const 2) (hI₂.div_const 2),integral_div,integral_div] at h
  rw [hEqA,hdeq] at hBound₁ hBound₂
  change _≤M*(∫ t,A₀ t ∂τ)*(lineMass J-lineMass K)
  linarith

end SKCold
end
#print axioms SKCold.orderedWindowPair_joint_meas
#print axioms SKCold.physical_window_ordered_mass
