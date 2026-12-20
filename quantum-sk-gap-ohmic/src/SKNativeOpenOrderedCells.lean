module
public import SKNativeOpenOrderedFinite

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical BigOperators
namespace SKCold

private theorem ordCellTerm_int {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    {tag : ℝ→V} (ht : Measurable tag) (T : ℝ) {K : ℝ→ℝ} {B : ℝ}
    (hK : Measurable K) (hB : 0≤B) (hKb : ∀ t,|K t|≤B) (i j : V) :
    Integrable (sampleRetardedTerm tag K i j) ((freeTime T).prod (freeTime T)) := by
  have hE : MeasurableSet (sampleRetardedLabel tag i j) :=
    (ht (measurableSet_singleton i)).prod (ht (measurableSet_singleton j))
  refine (integrable_const B).mono' ?_ ?_
  · exact ((hK.comp (measurable_fst.sub measurable_snd)).indicator hE).aestronglyMeasurable
  · refine Eventually.of_forall fun q=>?_ 
    rw [Real.norm_eq_abs]
    by_cases h : q∈sampleRetardedLabel tag i j
    · rw [sampleRetardedTerm,indicator_of_mem h]
      exact hKb _
    · rw [sampleRetardedTerm,indicator_of_notMem h,abs_zero]
      exact hB

theorem sampleRetardedMatrix_sub_exact {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    {tag : ℝ→V} (ht : Measurable tag) (T : ℝ) (K J : ColdIterBath) (i j : V) :
    sampleRetardedMatrix tag T J.val i j-sampleRetardedMatrix tag T K.val i j =
      sampleRetardedMatrix tag T (fun t=>J.val t-K.val t) i j := by
  have hK := ordCellTerm_int ht T K.property.1 zero_le_one K.property.2 i j
  have hJ := ordCellTerm_int ht T J.property.1 zero_le_one J.property.2 i j
  have he (q : ℝ×ℝ) : sampleRetardedTerm tag (fun t=>J.val t-K.val t) i j q =
      sampleRetardedTerm tag J.val i j q-sampleRetardedTerm tag K.val i j q := by
    by_cases h : q∈sampleRetardedLabel tag i j
    · simp only [sampleRetardedTerm,indicator_of_mem h]
    · simp only [sampleRetardedTerm,indicator_of_notMem h,sub_zero]
  unfold sampleRetardedMatrix
  simp_rw [he]
  rw [integral_sub hJ hK,sub_div]

/-- Both physical retarded integration variables are preserved exactly.
No δ² approximation and no unit-clock factors enter. -/
theorem sampleRetardedMatrix_bilinear_exact {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V]
    {tag : ℝ→V} (ht : Measurable tag) (T : ℝ) {K : ℝ→ℝ} {B : ℝ}
    (hK : Measurable K) (hB : 0≤B) (hKb : ∀ t,|K t|≤B) (a b : V→ℝ) :
    (∑ i : V,∑ j : V,sampleRetardedMatrix tag T K i j*(a i*b j)) =
      (∫ q : ℝ×ℝ,K (q.1-q.2)*(a (tag q.1)*b (tag q.2)) ∂((freeTime T).prod (freeTime T)))/2 := by
  have he (q : ℝ×ℝ) :
      K (q.1-q.2)*(a (tag q.1)*b (tag q.2)) =
        ∑ i : V,∑ j : V,sampleRetardedTerm tag K i j q*(a i*b j) := by
    rw [Finset.sum_eq_single (tag q.1)]
    · rw [Finset.sum_eq_single (tag q.2)]
      · have hw : q∈sampleRetardedLabel tag (tag q.1) (tag q.2) := ⟨rfl,rfl⟩
        rw [sampleRetardedTerm,indicator_of_mem hw]
      · intro j _ hj
        have hw : q∉sampleRetardedLabel tag (tag q.1) j := fun e=>hj e.2.symm
        simp only [sampleRetardedTerm,indicator_of_notMem hw,zero_mul]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      have hw : q∉sampleRetardedLabel tag i j := fun e=>hi e.1.symm
      simp only [sampleRetardedTerm,indicator_of_notMem hw,zero_mul]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _
    (fun j _=>(ordCellTerm_int ht T hK hB hKb i j).mul_const _))]
  simp_rw [integral_finsetSum _ (fun j _=>(ordCellTerm_int ht T hK hB hKb _ j).mul_const _),
    integral_mul_const,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold sampleRetardedMatrix
  ring

def nativeOpenCellPair (Γ β T : ℝ) (K : ColdIterBath) (m : ℕ) (a b : Fin (m+1)) : ℝ :=
  nativeGraphPair (meshSrc m) (meshDst m)
    (openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m)))
      (sampleRetardedMatrix (circleCellTag β m) T K.val)) a b

theorem nativeOpenCellPair_repr {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (T : ℝ) (K : ColdIterBath) (m : ℕ) (s t : ℝ) :
    aliasGibbsPair μ β T K.val m s t =
      nativeOpenCellPair Γ β T K m (circleCellTag β m s) (circleCellTag β m t) :=
  aliasGibbsPair_open μ prior hΓ hβ T m K.property.1 zero_le_one K.property.2 s t

theorem nativeGraphPair_abs_le_one {V E : Type} [Fintype V] [Fintype E]
    (s t : E→V) (J : E→ℝ) (x y : V) : |nativeGraphPair s t J x y|≤1 := by
  let A := bondAction s t J
  have hp := spinPartition_empty_pos A
  unfold nativeGraphPair spinExpect
  change |spinPartition A (endpointParity x y)/spinPartition A 0|≤1
  rw [abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  change |∑ σ : V→Parity,Real.exp (A σ)*spinChar (spinDot σ (endpointParity x y))|≤
    ∑ σ : V→Parity,Real.exp (A σ)*spinChar (spinDot σ 0)
  have hz (σ : V→Parity) : spinDot σ 0=0 := by simp [spinDot]
  simp only [hz,spinChar_zero,mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro σ _
  rcases parity_cases (spinDot σ (endpointParity x y)) with h|h <;>
    simp [h,abs_of_pos (Real.exp_pos _)]

/-- At fixed window and mesh, apply the genuine old×new inequality and
reassemble the two exact label orientations as the averaged bath. -/
theorem nativeOpenCellPair_ordered_integral
    {Γ β T : ℝ} (hΓ : 0<Γ) (hβ : 0<β) (K J : ColdIterBath)
    (hn : ∀ x,0≤K.val x) (hKJ : ∀ x,K.val x≤J.val x)
    (m : ℕ) (x z : Fin (m+1)) :
    let d := fun t=>J.val t-K.val t
    let A := fun u=>nativeOpenCellPair Γ β T K m x (circleCellTag β m u)
    let B := fun u=>nativeOpenCellPair Γ β T J m (circleCellTag β m u) z
    nativeOpenCellPair Γ β T J m x z-nativeOpenCellPair Γ β T K m x z≤
      ((∫ q : ℝ×ℝ,d (q.1-q.2)*(A q.1*B q.2) ∂((freeTime T).prod (freeTime T)))/2)+
      ((∫ q : ℝ×ℝ,d (q.1-q.2)*(B q.1*A q.2) ∂((freeTime T).prod (freeTime T)))/2) := by
  intro d A B
  let tag := circleCellTag β m
  let rst := fun i : Fin (m+1) => nativeOpenCellPair Γ β T K m x i
  let snd := fun i : Fin (m+1) => nativeOpenCellPair Γ β T J m i z
  let J₀ := openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m))) (sampleRetardedMatrix tag T K.val)
  let J₁ := openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m))) (sampleRetardedMatrix tag T J.val)
  have hJ₀ (e : MeshEdge m) : 0≤J₀ e := by
    cases e with
    | inl i =>
      have hr := rho_range hΓ (circleCellStep_pos hβ m)
      exact meshFreeBond_nonneg hr.1 hr.2
    | inr i => exact sampleRetardedMatrix_nonneg _ _ hn i.1 i.2
  have h₀₁ (e : MeshEdge m) : J₀ e≤J₁ e := by
    cases e with
    | inl i => exact le_rfl
    | inr i =>
      exact sampleRetardedMatrix_mono (circleCellTag_meas β m) le_rfl K.property.1 J.property.1
        zero_le_one zero_le_one K.property.2 J.property.2 hn hKJ i.1 i.2
  have h := nativeGraphPair_ordered (meshSrc m) (meshDst m) hJ₀ h₀₁ x z
  rw [Fintype.sum_sum_type] at h
  have hzero (e : Fin m) :
      (J₁ (Sum.inl e)-J₀ (Sum.inl e))=0 := sub_self _
  have hD (e : Fin (m+1)×Fin (m+1)) :
      J₁ (Sum.inr e)-J₀ (Sum.inr e)=sampleRetardedMatrix tag T d e.1 e.2 :=
    sampleRetardedMatrix_sub_exact (circleCellTag_meas β m) T K J e.1 e.2
  simp only [hzero,zero_mul,Finset.sum_const_zero,zero_add,hD] at h
  change nativeOpenCellPair Γ β T J m x z-nativeOpenCellPair Γ β T K m x z≤
    ∑ e : Fin (m+1)×Fin (m+1),sampleRetardedMatrix tag T d e.1 e.2*
      (rst e.1*snd e.2+rst e.2*snd e.1) at h
  simp only [mul_add,Finset.sum_add_distrib,Fintype.sum_prod_type] at h
  have hm : Measurable d := J.property.1.sub K.property.1
  have hd (t : ℝ) : |d t|≤2 := (abs_sub _ _).trans (by linarith [J.property.2 t,K.property.2 t])
  have hr := sampleRetardedMatrix_bilinear_exact (circleCellTag_meas β m) T hm (by norm_num) hd rst snd
  have hl := sampleRetardedMatrix_bilinear_exact (circleCellTag_meas β m) T hm (by norm_num) hd snd rst
  have hf : (∑ i,∑ j,sampleRetardedMatrix tag T d i j*(rst j*snd i)) =
      ∑ i,∑ j,sampleRetardedMatrix tag T d i j*(snd i*rst j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (rst j) (snd i)]
  change (∑ i,∑ j,sampleRetardedMatrix tag T d i j*(rst i*snd j))=_ at hr
  change (∑ i,∑ j,sampleRetardedMatrix tag T d i j*(snd i*rst j))=_ at hl
  rw [hf,hr,hl] at h
  exact h

end SKCold
end
#print axioms SKCold.sampleRetardedMatrix_sub_exact
#print axioms SKCold.sampleRetardedMatrix_bilinear_exact
#print axioms SKCold.nativeOpenCellPair_ordered_integral
