module
public import SKColdOpenArrayEntryDominance
import all SKColdAliasRetardedRowMass

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped Classical ENNReal Topology BigOperators Matrix.Norms.Operator
namespace SKCold
open Current Winding

/-- Probe interval and positive fractional height of the explicit strict
cell saving. The constants are intentionally conservative. -/
def renewalClipLag : ℝ := 1/32768
def renewalClipHeight : ℝ := 1/2048
def renewalClipSaving : ℝ := 1/33554432

theorem renewalClip_constants : 0<renewalClipLag ∧ 0<renewalClipHeight ∧
    0<renewalClipSaving ∧ renewalClipSaving=2*renewalClipLag*renewalClipHeight := by
  norm_num [renewalClipLag,renewalClipHeight,renewalClipSaving]

/-- Exact physical two-function polarization of the retained ordered
half-normalized interaction array. -/
theorem sampleRetardedMatrix_bilinear {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {tag : ℝ→V} (ht : Measurable tag)
    (T : ℝ) (K : ColdIterBath) (f g : V→ℝ) :
    2*(∑ i : V,∑ j : V,sampleRetardedMatrix tag T K.val i j*(f i*g j))=
      ∫ q,K.val (q.1-q.2)*(f (tag q.1)*g (tag q.2)) ∂(freeTime T).prod (freeTime T) := by
  have he (q : ℝ×ℝ) : K.val (q.1-q.2)*(f (tag q.1)*g (tag q.2)) =
      ∑ i : V,∑ j : V,sampleRetardedTerm tag K.val i j q*(f i*g j) := by
    rw [Finset.sum_eq_single (tag q.1)]
    · rw [Finset.sum_eq_single (tag q.2)]
      · rw [sampleRetardedTerm,
          indicator_of_mem (show q∈sampleRetardedLabel tag (tag q.1) (tag q.2) from ⟨rfl,rfl⟩)]
      · intro j _ hbad
        have h : q∉sampleRetardedLabel tag (tag q.1) j := fun e=>hbad e.2.symm
        rw [sampleRetardedTerm,indicator_of_notMem h,zero_mul]
      · simp
    · intro i _ hbad
      apply Finset.sum_eq_zero
      intro j _
      have h : q∉sampleRetardedLabel tag i j := fun e=>hbad e.1.symm
      rw [sampleRetardedTerm,indicator_of_notMem h,zero_mul]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>
    (sampleRetardedTerm_int_rows ht T K.property.1 zero_le_one K.property.2 i j).mul_const _))]
  simp_rw [integral_finsetSum _ (fun j _=>
    (sampleRetardedTerm_int_rows ht T K.property.1 zero_le_one K.property.2 _ j).mul_const _),
    integral_mul_const]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold sampleRetardedMatrix
  ring

private theorem mark_cell_dist {β T : ℝ} (hβ : 0<β) (hT : T<β/2) {m : ℕ}
    (hFine : ∀ t∈Icc (-T) T,(circleCellIndex β m t).val<m+1) {t : ℝ} (ht : t∈Icc (-T) T) :
    |circleCellSite β m (circleCellTag β m t).castSucc-t|≤circleCellStep β m := by
  have hp : t∈Icc (-β/2) (β/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hEq : (circleCellTag β m t).castSucc=circleCellIndex β m t := by
    apply Fin.ext
    simp only [circleCellTag,circleDropTerminal,dif_pos (hFine t ht),Fin.val_castSucc]
  rw [hEq]
  have hs := circleCellSample_bracket hβ m hp
  exact abs_le.mpr ⟨by linarith [hs.1,circleCellStep_pos hβ m],by linarith [hs.2]⟩

private theorem rho_lower_linear {Γ : ℝ} (hΓ : Γ≤2) (t : ℝ) : 1-4*|t|≤rho Γ |t| := by
  unfold rho
  have h := Real.add_one_le_exp (-2*Γ*|t|)
  exact (by nlinarith only [mul_nonneg (show 0≤2-Γ by linarith) (abs_nonneg t)] :
    1-4*|t|≤-2*Γ*|t|+1).trans h

/-- First convolution of the exact clipped physical cell array. The
positive floor is quantitative and uniform for Γ≤2, tiny retained
physical marks, and every bath above the actual free telegraph kernel. -/
theorem physical_open_array_first_floor {Γ β T t : ℝ} (hΓ0 : 0<Γ) (hΓ2 : Γ≤2)
    (hβ : 0<β) (hT : T<β/2) (hTw : (1:ℝ)/16≤T) {m : ℕ}
    (hFine : ∀ u∈Icc (-T) T,(circleCellIndex β m u).val<m+1)
    (hSmall : circleCellStep β m≤renewalClipLag) (ht : |t|≤renewalClipLag)
    (K : ColdIterBath) (hLOW : ∀ u,rho Γ |u|≤K.val u) :
    let h := circleCellStep β m
    let tag := circleCellTag β m
    let x : Fin (m+1)→ℝ := fun i=>circleCellSite β m i.castSucc
    let F := physicalOpenFreeMatrix Γ h x
    let J := physicalOpenRetardedRowMatrix h (sampleRetardedMatrix tag T K.val)
    h*(1+renewalClipHeight)≤F (tag 0) (tag t)+(F*J*F) (tag 0) (tag t) := by
  intro h tag x F J
  let a := tag 0
  let b := tag t
  let f (i : Fin (m+1)) := rho Γ |x i-x a|
  let g (j : Fin (m+1)) := rho Γ |x b-x j|
  let W : Set ℝ := Icc (-(1/16:ℝ)) (1/16)
  let V₀ := volume.restrict W
  let P := (freeTime T).prod (freeTime T)
  let U (q : ℝ×ℝ) := K.val (q.1-q.2)*(f (tag q.1)*g (tag q.2))
  let B := sampleRetardedMatrix tag T K.val
  have hh : 0<h := circleCellStep_pos hβ m
  have hc : 0<renewalClipLag := renewalClip_constants.1
  have hK (u : ℝ) : 0≤K.val u := (Real.exp_pos _).le.trans (hLOW u)
  have hf (i : Fin (m+1)) : 0≤f i ∧ f i≤1 := by
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))⟩
  have hg (j : Fin (m+1)) : 0≤g j ∧ g j≤1 := by
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))⟩
  have hA : (0:ℝ)∈Icc (-T) T := ⟨by linarith,by linarith⟩
  have htT : t∈Icc (-T) T := by
    apply abs_le.mp
    exact ht.trans (by unfold renewalClipLag; linarith)
  have hWS : W⊆Icc (-T) T := fun u hu=>⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hNear {u v : ℝ} (hu : u∈Icc (-T) T) (hv : v∈Icc (-T) T) :
      |x (tag u)-x (tag v)|≤2*h+|u-v| := by
    have H₁ : |x (tag u)-u|≤h := mark_cell_dist hβ hT hFine hu
    have H₂ : |v-x (tag v)|≤h := by rw [abs_sub_comm]; exact mark_cell_dist hβ hT hFine hv
    linarith only [abs_sub_le (x (tag u)) u (x (tag v)),
      abs_sub_le u v (x (tag v)),H₁,H₂]
  have huI : Integrable U P := by
    have htag : Measurable tag := circleCellTag_meas β m
    have hfM : Measurable (fun q : ℝ×ℝ=>f (tag q.1)) :=
      (Measurable.of_discrete (f:=f)).comp (htag.comp measurable_fst)
    have hgM : Measurable (fun q : ℝ×ℝ=>g (tag q.2)) :=
      (Measurable.of_discrete (f:=g)).comp (htag.comp measurable_snd)
    have hM : Measurable U := (K.property.1.comp (measurable_fst.sub measurable_snd)).mul (hfM.mul hgM)
    apply (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable
    exact Eventually.of_forall fun q=>by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hf _).1,abs_of_nonneg (hg _).1]
      exact (mul_le_mul (K.property.2 _) (mul_le_mul (hf _).2 (hg _).2 (hg _).1 zero_le_one)
        (mul_nonneg (hf _).1 (hg _).1) zero_le_one).trans_eq (by ring)
  have hSub : V₀.prod V₀≤P := Measure.prod_mono (Measure.restrict_mono_set _ hWS)
    (Measure.restrict_mono_set _ hWS)
  have hUi : Integrable U (V₀.prod V₀) := huI.mono_measure hSub
  have hLoc (q : ℝ×ℝ) (hq : q∈W×ˢW) : (1:ℝ)/8≤U q := by
    have hUV : |q.1-q.2|≤(1:ℝ)/8 := by
      apply abs_le.mpr
      exact ⟨by linarith [hq.1.1,hq.2.2],by linarith [hq.1.2,hq.2.1]⟩
    have hzero : |(0:ℝ)-q.1|≤(1:ℝ)/16 := by
      rw [zero_sub,abs_neg]
      exact abs_le.mpr hq.1
    have htq : |t-q.2|≤renewalClipLag+(1:ℝ)/16 := by
      have ht0 : |t-0|≤renewalClipLag := by simpa only [sub_zero] using ht
      have h0q : |(0:ℝ)-q.2|≤(1:ℝ)/16 := by
        rw [zero_sub,abs_neg]
        exact abs_le.mpr hq.2
      exact (abs_sub_le t 0 q.2).trans (add_le_add ht0 h0q)
    have hfu : |x (tag q.1)-x a|≤(1:ℝ)/8 := by
      rw [abs_sub_comm]
      have hk := (hNear hA (hWS hq.1)).trans (add_le_add (le_rfl : 2*h≤2*h) hzero)
      dsimp [a]
      unfold renewalClipLag at hSmall
      linarith
    have hgv : |x b-x (tag q.2)|≤(1:ℝ)/8 := by
      have hk := (hNear htT (hWS hq.2)).trans (add_le_add (le_rfl : 2*h≤2*h) htq)
      dsimp [b]
      unfold renewalClipLag at hSmall hk
      linarith
    have h1 : (1:ℝ)/2≤K.val (q.1-q.2) :=
      (show (1:ℝ)/2≤1-4*|q.1-q.2| from by linarith).trans ((rho_lower_linear hΓ2 _).trans (hLOW _))
    have h2 : (1:ℝ)/2≤f (tag q.1) :=
      (show (1:ℝ)/2≤1-4*|x (tag q.1)-x a| from by linarith).trans (rho_lower_linear hΓ2 _)
    have h3 : (1:ℝ)/2≤g (tag q.2) :=
      (show (1:ℝ)/2≤1-4*|x b-x (tag q.2)| from by linarith).trans (rho_lower_linear hΓ2 _)
    change (1:ℝ)/8≤K.val (q.1-q.2)*(f (tag q.1)*g (tag q.2))
    exact (show (1:ℝ)/8=(1/2)*(1/2*(1/2)) by norm_num).le.trans
      (mul_le_mul h1 (mul_le_mul h2 h3 (by norm_num) (hf _).1) (by positivity) (hK _))
  have hVol : (V₀.prod V₀).real univ=(1:ℝ)/64 := by
    rw [measureReal_def,←Set.univ_prod_univ,Measure.prod_prod]
    simp only [V₀,W,Measure.restrict_apply_univ,Real.volume_Icc]
    norm_num
  have hUv : (1:ℝ)/512≤∫ q,U q ∂V₀.prod V₀ := by
    have hAe : ∀ᵐ q ∂V₀.prod V₀,(1:ℝ)/8≤U q := by
      have hS : V₀.prod V₀=(volume.prod volume).restrict (W×ˢW) := Measure.prod_restrict _ _
      rw [hS]
      exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun q hq=>hLoc q hq
    have h := integral_mono_ae (integrable_const (1/8:ℝ)) hUi hAe
    rwa [integral_const,smul_eq_mul,hVol,show (1:ℝ)/64*(1/8)=1/512 by norm_num] at h
  have hFull : (1:ℝ)/512≤∫ q,U q ∂P := hUv.trans
    (integral_mono_measure hSub (Eventually.of_forall fun q=>mul_nonneg (hK _) (mul_nonneg (hf _).1 (hg _).1)) huI)
  have hConv : h/1024≤(F*J*F) a b := by
    have hBil := sampleRetardedMatrix_bilinear (circleCellTag_meas β m) T K f g
    change 2*(∑ i : Fin (m+1),∑ j : Fin (m+1),B i j*(f i*g j))=∫ q,U q ∂P at hBil
    have hMass : h/1024≤h*(∑ i : Fin (m+1),∑ j : Fin (m+1),B i j*(f i*g j)) := by
      have H : (1:ℝ)/1024≤∑ i : Fin (m+1),∑ j : Fin (m+1),B i j*(f i*g j) := by linarith only [hBil,hFull]
      calc
        h/1024=h*(1/1024) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left H hh.le
    refine hMass.trans ?_
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    change h*(B i j*(f i*g j))≤(h*f i)*((B i j+B j i)/h)*(h*g j)
    have hq : (h*f i)*((B i j+B j i)/h)*(h*g j)=h*((B i j+B j i)*(f i*g j)) := by
      field_simp
    rw [hq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sampleRetardedMatrix_nonneg tag T hK j i))
      (mul_nonneg (hf _).1 (hg _).1)) hh.le
  have hF : h*(1-12*renewalClipLag)≤F a b := by
    have hNear' := (hNear htT hA).trans (by simpa only [sub_zero] using add_le_add (le_rfl : 2*h≤2*h) ht)
    have hLo : 1-12*renewalClipLag≤rho Γ |x b-x a| := by
      apply le_trans _ (rho_lower_linear hΓ2 _)
      change |x b-x a|≤2*h+renewalClipLag at hNear'
      linarith only [hSmall,hNear']
    exact mul_le_mul_of_nonneg_left hLo hh.le
  have hConst : (1+renewalClipHeight:ℝ)≤(1-12*renewalClipLag)+1/1024 := by
    norm_num [renewalClipHeight,renewalClipLag]
  exact ((mul_le_mul_of_nonneg_left hConst hh.le).trans_eq (by ring)).trans (add_le_add hF hConv)

end SKCold
end
#print axioms SKCold.renewalClip_constants
#print axioms SKCold.sampleRetardedMatrix_bilinear
#print axioms SKCold.physical_open_array_first_floor
