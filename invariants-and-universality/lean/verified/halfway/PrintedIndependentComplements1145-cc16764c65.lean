import PrintedComparison1142
open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]

/-- Completion of the actual restricted sigma-field, not a completion by all
ambient null events (these need not be covered by a restricted null event). -/
def ComplementFieldAdmissible (μ : @Measure X large) (θ : Cardinal.{u})
    (small : MeasurableSpace X) : Prop :=
  ∃ hs : small≤large,
    (∃ S : Set (Set X), #S≤θ ∧ generateFrom S=small) ∧
    (∃ A : Set X,@MeasurableSet X small A ∧ μ A≠0 ∧ μ Aᶜ≠0) ∧
    ¬(∀ A : Set X,@MeasurableSet X large A→@NullMeasurableSet X small A (μ.trim hs))

/-- No positive atom in the measured subfield. -/
def ComplementFieldAtomless (μ : @Measure X large) (small : MeasurableSpace X) : Prop :=
  ∀ A : Set X,@MeasurableSet X small A→μ A≠0→
    ∃ B : Set X,@MeasurableSet X small B ∧ B⊆A ∧ μ B≠0 ∧ μ (A\B)≠0

/-- The same physical laws and the actual σ join, allowing only the indicated
null completion of that join. -/
def ComplementFieldIndependent (μ : @Measure X large) (A B : MeasurableSpace X) : Prop :=
  ∀ E F : Set X,@MeasurableSet X A E→@MeasurableSet X B F→μ (E∩F)=μ E*μ F

/-- Literal completion of the raw joined field. -/
def ComplementFieldGenerates (μ : @Measure X large) (small extra : MeasurableSpace X) : Prop :=
  ∃ hs : small⊔extra≤large,
    ∀ A : Set X,@MeasurableSet X large A→@NullMeasurableSet X (small⊔extra) A (μ.trim hs)

abbrev ordinaryMeasuredType (μ : @Measure X large) (A : Set X) : Cardinal.{u} :=
  relativeMeasuredType (large:=large) μ ⊥ A

omit large in
theorem complement_bank_of_generated (F P : Set (Set X)) :
    BankField (generateFrom F) P=BankField ⊥ (F∪P) := by
  apply le_antisymm
  · apply generateFrom_le
    rintro A (h|h)
    · exact (generateFrom_le fun V hv=>
        measurableSet_generateFrom (Or.inr (Or.inl hv))) _ h
    · exact measurableSet_generateFrom (Or.inr (Or.inr h))
  · apply generateFrom_le
    rintro A (h|(h|h))
    · exact measurableSet_generateFrom (Or.inl ((bot_le : ⊥≤generateFrom F) _ h))
    · exact measurableSet_generateFrom (Or.inl (measurableSet_generateFrom h))
    · exact measurableSet_generateFrom (Or.inr h)

theorem complement_ordinary_type_le_bank_sum (μ : @Measure X large)
    (small : MeasurableSpace X) (hs : small≤large)
    (F : Set (Set X)) (hF : generateFrom F=small)
    (A : Set X) :
    ordinaryMeasuredType (large:=large) μ A≤#F+relativeMeasuredType (large:=large) μ small A := by
  obtain ⟨P,hP,eq⟩ := (relativeMeasuredType_min (large:=large) μ small A).1
  have gen : RelativeGenerators (large:=large) μ ⊥ A (F∪P) := by
    refine ⟨?_,?_⟩
    · intro V hV
      rcases hV with h|h
      · exact hs _ (hF ▸ measurableSet_generateFrom h)
      · exact hP.1 V h
    · intro V mV hV
      obtain ⟨W,mW,eW⟩ := hP.2 V mV hV
      exact ⟨W,complement_bank_of_generated F P ▸ (hF.symm ▸ mW),eW⟩
  have l := (relativeMeasuredType_min (large:=large) μ ⊥ A).2
    (show #(↥(F∪P))∈relativeGeneratingTypes (large:=large) μ ⊥ A from ⟨_,gen,rfl⟩)
  exact l.trans ((Cardinal.mk_union_le F P).trans_eq (congrArg (fun z=>#F+z) eq))

theorem complement_relative_type_le_ordinary (μ : @Measure X large)
    (small : MeasurableSpace X) (A : Set X) :
    relativeMeasuredType (large:=large) μ small A≤ordinaryMeasuredType (large:=large) μ A := by
  obtain ⟨P,hP,eq⟩ := (relativeMeasuredType_min (large:=large) μ ⊥ A).1
  refine ((relativeMeasuredType_min (large:=large) μ small A).2
    (show #P∈relativeGeneratingTypes (large:=large) μ small A from ⟨P,⟨hP.1,?_⟩,rfl⟩)).trans_eq eq
  intro B mB hB
  obtain ⟨W,mW,eW⟩ := hP.2 B mB hB
  have le : BankField ⊥ P≤BankField small P := by
    apply generateFrom_le
    exact fun V h=>measurableSet_generateFrom (h.imp (fun h=>(bot_le : ⊥≤small) _ h) id)
  exact ⟨W,le _ mW,eW⟩

theorem complement_relative_lower_of_small_base
    (μ : @Measure X large) (small : MeasurableSpace X) (hs : small≤large)
    (F : Set (Set X)) (hF : generateFrom F=small)
    {θ κ : Cardinal.{u}} (hθ : ℵ₀≤θ) (hk : θ<κ) (hf : #F≤θ)
    (h : ∀ A : Set X,@MeasurableSet X large A→μ A≠0→κ≤ordinaryMeasuredType (large:=large) μ A) :
    RelativeLocalLower (large:=large) μ small κ := by
  intro A mA pA P hP mP hg
  have rel : relativeMeasuredType (large:=large) μ small A≤#P :=
    (relativeMeasuredType_min (large:=large) μ small A).2 ⟨P,⟨mP,hg⟩,rfl⟩
  have h₁ := (h A mA pA).trans (complement_ordinary_type_le_bank_sum (large:=large) μ small hs F hF A)
  have sumB : #F+#P<κ := by
    have hm : max θ (#P)<κ := max_lt hk hP
    have he : max θ (#P)+max θ (#P)=max θ (#P) :=
      Cardinal.add_eq_self (hθ.trans (le_max_left _ _))
    have l : #F≤max θ (#P) := hf.trans (le_max_left _ _)
    have r : #P≤max θ (#P) := le_max_right _ _
    exact ((add_le_add l r).trans_eq he).trans_lt hm
  exact sumB.not_ge (h₁.trans (add_le_add_right rel _))

theorem complement_relative_atomless_of_large_parts
    (μ : @Measure X large) (small : MeasurableSpace X) (hs : small≤large)
    (F : Set (Set X)) (hF : generateFrom F=small)
    {θ : Cardinal.{u}} (hf : #F≤θ)
    (h : ∀ A : Set X,@MeasurableSet X large A→μ A≠0→θ<ordinaryMeasuredType (large:=large) μ A) :
    RelativeAtomless (large:=large) μ small := by
  classical
  intro A mA pA
  by_contra! bad
  have nil : RelativeGenerators (large:=large) μ small A ∅ := by
    refine ⟨fun _ h=>False.elim h,fun B mB hBA=>?_⟩
    obtain ⟨V,mV,eV⟩ := bad B mB hBA
    refine ⟨viewMap X small ⁻¹' V,?_,eV⟩
    rw [bankField_empty]
    exact viewMap_measurable (large:=small) le_rfl mV
  have rel : relativeMeasuredType (large:=large) μ small A≤0 :=
    (relativeMeasuredType_min (large:=large) μ small A).2 ⟨∅,nil,Cardinal.mk_eq_zero _⟩
  have hi : ordinaryMeasuredType (large:=large) μ A≤#F+0 :=
    (complement_ordinary_type_le_bank_sum (large:=large) μ small hs F hF A).trans (add_le_add_right rel _)
  rw [add_zero] at hi
  exact (h A mA pA).not_ge (hi.trans hf)

theorem complement_homogeneous_relative
    (μ : @Measure X large) (small : MeasurableSpace X) (hs : small≤large)
    (F : Set (Set X)) (hF : generateFrom F=small)
    {θ κ : Cardinal.{u}} (hθ : ℵ₀≤θ) (hk : θ<κ) (hf : #F≤θ)
    (H : RelativelyHomogeneous (large:=large) μ ⊥ univ κ) :
    RelativelyHomogeneous (large:=large) μ small univ κ := by
  have l := complement_relative_lower_of_small_base (large:=large) μ small hs F hF hθ hk hf
    (fun A mA pA=>(H.2.2 A (subset_univ _) mA pA).ge)
  refine ⟨H.1,H.2.1,fun A hA mA pA=>le_antisymm ?_ ?_⟩
  · exact (complement_relative_type_le_ordinary (large:=large) μ small A).trans_eq (H.2.2 A hA mA pA)
  · by_contra! b
    obtain ⟨P,⟨mP,hP⟩,eq⟩ := (relativeMeasuredType_min (large:=large) μ small A).1
    exact l A mA pA P (eq.symm ▸ b) mP hP

#print axioms complement_relative_atomless_of_large_parts
#print axioms complement_homogeneous_relative
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]

/-- The actual measurable factor of an independent joint product has
independent sigma-field, on any measurable base. -/
theorem complement_indep_from_joint_product {V : Type*} [MeasurableSpace V]
    (μ : @Measure X large) [@IsProbabilityMeasure X large μ] (small : MeasurableSpace X) (hs : small≤large)
    (f : X→V) (mf : @Measurable X V large _ f)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (h : @Measure.map X (View X small×V) large _ (fun x=>(viewMap X small x,f x)) μ=(observable (large:=large) (small:=small) μ hs univ).prod ν) :
    ComplementFieldIndependent (large:=large) μ small (MeasurableSpace.comap f inferInstance) ∧ @Measure.map X V large _ f μ=ν := by
  have mv := viewMap_measurable (large:=large) hs
  have mJ : @Measurable X (View X small×V) large _ (fun x=>(viewMap X small x,f x)) := mv.prodMk mf
  have nu : @Measure.map X V large _ f μ=ν := by
    have e := congrArg (Measure.map Prod.snd) h
    rw [Measure.map_map measurable_snd mJ,Measure.map_snd_prod,observable_total (large:=large) μ hs,
      measure_univ,one_smul] at e
    exact e
  refine ⟨?_,nu⟩
  intro A B mA mB
  obtain ⟨A',mA',eA⟩ := view_covers_observable (large:=large) hs mA
  obtain ⟨B',mB',eB⟩ := mB
  have e := congrArg (fun a : Measure (View X small×V)=>a (A'×ˢ B')) h
  rw [Measure.map_apply mJ (mA'.prod mB'),show (fun x=>(viewMap X small x,f x))⁻¹' (A'×ˢ B')=
    (viewMap X small ⁻¹' A')∩f⁻¹' B' from rfl,Measure.prod_prod,
    observable_apply (large:=large) μ hs univ mA',inter_univ,eA,
    ← nu,Measure.map_apply mf mB',eB] at e
  exact e

theorem complement_fair_independent_field
    (μ : @Measure X large) [@IsProbabilityMeasure X large μ]
    (small : MeasurableSpace X) (hs : small≤large)
    (ha : RelativeAtomless (large:=large) μ small) :
    ∃ U : MeasurableSpace X,U≤large ∧ ComplementFieldAtomless (large:=large) μ U ∧
      ComplementFieldIndependent (large:=large) μ small U := by
  let S₀ : @ObservableStage X large μ := @ObservableStage.mk X large μ small hs ha
  let T (_ : ℕ) : Set X := ∅
  obtain ⟨S,B,hS,hB⟩ := exists_countable_observable_fair_blocks (large:=large) μ S₀ T
    (fun _=>@MeasurableSet.empty X large)
  let f : X→FairTape := fun x n=>@ObservableFairBlock.read X large μ (S n) (n+1) (T n) (B n) x
  have mf : @Measurable X FairTape large _ f :=
    (@measurable_pi_iff _ _ _ large _ f).2 fun n=>@ObservableFairBlock.measurable X large μ (S n) (n+1) (T n) (B n)
  have laws (A : Set X) (mA : @MeasurableSet X small A) (w : FairTape) (n : ℕ) :
      μ (Nat.rec A (fun j P=>P∩{x | f x j=w j}) n)=
      (∏ j ∈ Finset.range n,((2:ENNReal)⁻¹)^(j+1))*μ A := by
    have mA' : @MeasurableSet X (@ObservableStage.field X large μ (S 0)) A := by rw [hS]; exact mA
    exact (observable_fair_prefix_product (large:=large) μ S T B hB w A mA' n).2
  have nz : μ≠0 := by intro e; have a := congrArg (fun r : @Measure X large=>r univ) e; simp at a
  obtain ⟨ν,hn,prob,law⟩ := probability_product_from_fair_prefix_law (large:=large) μ nz hs f mf laws
  let _ := hn
  obtain ⟨ind,read⟩ := complement_indep_from_joint_product (large:=large) μ small hs f mf ν law
  refine ⟨MeasurableSpace.comap f inferInstance,mf.comap_le,?_,ind⟩
  intro A mA hA
  obtain ⟨C,mC,rfl⟩ := mA
  have pC : 0<ν C := pos_iff_ne_zero.mpr fun e=>hA (by rw [← read,Measure.map_apply mf mC] at e; exact e)
  have half : (2:ENNReal)⁻¹<1 := by norm_num
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one half).eventually_lt_const pC)
  have ub (w : FairTape) : ν (fairPrefix n w) < ν C := by
    rw [prob]
    refine (Finset.prod_le_prod (g:=fun _=>(2:ENNReal)⁻¹) fun j _=>?_).trans_lt ?_
    · rw [pow_succ]
      exact mul_le_of_le_one_left' (by exact pow_le_one₀ zero_le half.le)
    · simpa only [Finset.prod_const,Finset.card_range] using hn n le_rfl
  let index := (j : Fin n)→Fin (j.1+1)→Bool
  let pad (w : index) : FairTape := fun j=>if h : j<n then w ⟨j,h⟩ else fun _=>false
  have cover : C⊆⋃ w : index,C∩fairPrefix n (pad w) := by
    intro x hx
    refine mem_iUnion.mpr ⟨fun j=>x j,⟨hx,?_⟩⟩
    intro j hj
    simp [pad,hj]
  have somePos : ∃ w : index,ν (C∩fairPrefix n (pad w))≠0 := by
    by_contra! h
    exact pC.ne' (measure_mono_null cover (measure_iUnion_null h))
  obtain ⟨w,hpos⟩ := somePos
  let D := C∩fairPrefix n (pad w)
  have mD : MeasurableSet D := mC.inter (measurable_fairPrefix _ _)
  have lt : ν D<ν C := (measure_mono inter_subset_right).trans_lt (ub (pad w))
  have mass (B : Set FairTape) (mB : MeasurableSet B) : μ (f⁻¹' B)=ν B := by
    rw [← read,Measure.map_apply mf mB]
  refine ⟨f⁻¹' D,⟨D,mD,rfl⟩,preimage_mono inter_subset_left,?_ ,?_⟩
  · exact (mass D mD).symm ▸ hpos
  · rw [← preimage_sdiff,mass _ (mC.diff mD),measure_sdiff inter_subset_left mD.nullMeasurableSet (measure_ne_top _ _)]
    exact (tsub_pos_of_lt lt).ne'

#print axioms complement_fair_independent_field
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]

/-- Saturate only the complement subfield by actual ambient measurable null
modifications. Every set remains an original measurable event. -/
@[instance_reducible] def complementFieldSaturation (μ : @Measure X large) (U : MeasurableSpace X) : MeasurableSpace X where
  MeasurableSet' A := @MeasurableSet X large A ∧ ∃ B : Set X,@MeasurableSet X U B ∧ A=ᵐ[μ] B
  measurableSet_empty := ⟨@MeasurableSet.empty X large,∅,@MeasurableSet.empty X U,EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro A ⟨mA,B,mB,eq⟩
    exact ⟨mA.compl,Bᶜ,mB.compl,eq.mono fun x h=>congrArg Not h⟩
  measurableSet_iUnion := by
    intro A h
    choose mA B mB e using h
    refine ⟨MeasurableSet.iUnion mA,⋃ n,B n,MeasurableSet.iUnion mB,?_⟩
    filter_upwards [ae_all_iff.mpr e] with x hx
    exact propext (by simp only [mem_iUnion]; simp_rw [hx])

theorem complementFieldSaturation_le (μ : @Measure X large) (U : MeasurableSpace X) :
    complementFieldSaturation (large:=large) μ U≤large := fun _ h=>h.1

theorem le_complementFieldSaturation (μ : @Measure X large) {U : MeasurableSpace X} (hu : U≤large) :
    U≤complementFieldSaturation (large:=large) μ U := fun A h=>⟨hu A h,A,h,EventuallyEq.rfl⟩

theorem complement_indep_saturation (μ : @Measure X large)
    {L U : MeasurableSpace X} (_hm : L≤large) (_hU : U≤large) (h : ComplementFieldIndependent (large:=large) μ L U) :
    ComplementFieldIndependent (large:=large) μ L (complementFieldSaturation (large:=large) μ U) := by
  rintro A B mA ⟨mB,C,mC,e⟩
  have eq : A∩B=ᵐ[μ] A∩C := e.mono fun _ hx=>congrArg (fun p=>_ ∧ p) hx
  rw [measure_congr eq,measure_congr e]
  exact h A C mA mC

theorem complement_saturation_adds_full_raw_join
    (μ : @Measure X large)
    {L U : MeasurableSpace X} (hL : L≤large) (hU : U≤large)
    (gen : ∀ A : Set X,@MeasurableSet X large A→
      ∃ B : Set X,@MeasurableSet X (L⊔U) B ∧ A=ᵐ[μ] B) :
    L⊔complementFieldSaturation (large:=large) μ U=large := by
  let V := complementFieldSaturation (large:=large) μ U
  have lV : V≤large := complementFieldSaturation_le (large:=large) μ U
  have hLV : L⊔V≤large := sup_le hL lV
  refine le_antisymm hLV fun A mA=>?_ 
  obtain ⟨B,mB,eB⟩ := gen A mA
  have hB : @MeasurableSet X (L⊔V) B := sup_le_sup_left (le_complementFieldSaturation (large:=large) μ hU) L _ mB
  have mB₀ : @MeasurableSet X large B := (sup_le hL hU) _ mB
  have hdiff (C D : Set X) (mC : @MeasurableSet X large C) (mD : @MeasurableSet X large D)
      (e : C=ᵐ[μ] D) : @MeasurableSet X V (C\D) := by
    change @MeasurableSet X large (C\D) ∧ ∃ B : Set X,@MeasurableSet X U B ∧ (C\D)=ᵐ[μ] B
    refine ⟨mC.diff mD,∅,@MeasurableSet.empty X U,?_⟩
    exact e.mono fun x hx=>propext (by simp [Set.mem_sdiff,hx])
  have sa : @MeasurableSet X (L⊔V) (A\B) := (le_sup_right : V≤L⊔V) _ (hdiff A B mA mB₀ eB)
  have sb : @MeasurableSet X (L⊔V) (B\A) := (le_sup_right : V≤L⊔V) _ (hdiff B A mB₀ mA eB.symm)
  have eq : A=(B\(B\A))∪(A\B) := by ext x; by_cases h : x∈B <;> simp [h]
  rw [eq]
  exact (hB.diff sb).union sa

theorem complement_chart_complete_join {V : Type*} [MeasurableSpace V]
    (μ : @Measure X large) (small : MeasurableSpace X) (f : X→V)
    (h : ∀ A : Set X,@MeasurableSet X large A→
      ∃ C : Set (View X small×V),MeasurableSet C ∧
        (∀ᵐ x∂μ,(viewMap X small x,f x)∈C↔x∈A)) :
    ∀ A : Set X,@MeasurableSet X large A→
      ∃ B : Set X,@MeasurableSet X (small⊔MeasurableSpace.comap f inferInstance) B ∧ A=ᵐ[μ] B := by
  let U := MeasurableSpace.comap f inferInstance
  let J (x : X) := (viewMap X small x,f x)
  have mJ : @Measurable X (View X small×V) (small⊔U) _ J :=
    ((viewMap_measurable (large:=small) le_rfl).mono le_sup_left le_rfl).prodMk
      (Measurable.of_comap_le (le_sup_right : U≤small⊔U))
  intro A mA
  obtain ⟨C,mC,e⟩ := h A mA
  exact ⟨J⁻¹' C,mJ mC,e.mono fun _ hh=>propext hh.symm⟩

theorem complement_homogeneous_gives_literal_join
    (μ : @Measure X large) [@IsProbabilityMeasure X large μ]
    (small : MeasurableSpace X) (hs : small≤large)
    (F : Set (Set X)) (hF : generateFrom F=small)
    {θ κ : Cardinal.{u}} (hθ : ℵ₀≤θ) (hk : θ<κ) (hf : #F≤θ)
    (H : RelativelyHomogeneous (large:=large) μ ⊥ univ κ) :
    ∃ U : MeasurableSpace X,U≤large ∧ ComplementFieldIndependent (large:=large) μ small U ∧ small⊔U=large := by
  have H' := complement_homogeneous_relative (large:=large) μ small hs F hF hθ hk hf H
  obtain ⟨C⟩ := canonical_homogeneous_fibre_chart_recovered (large:=large) μ small hs κ H'
  let _ : IsProbabilityMeasure (@HomogeneousFibreChart.law X large μ small hs _ C) :=
    @HomogeneousFibreChart.probability X large μ small hs _ C
  obtain ⟨ind,_⟩ := complement_indep_from_joint_product (large:=large) μ small hs (@HomogeneousFibreChart.read X large μ small hs _ C)
    (@HomogeneousFibreChart.measurable X large μ small hs _ C)
    (@HomogeneousFibreChart.law X large μ small hs _ C)
    (@HomogeneousFibreChart.product X large μ small hs _ C)
  let U := MeasurableSpace.comap (@HomogeneousFibreChart.read X large μ small hs _ C) inferInstance
  have hU : U≤large := (@HomogeneousFibreChart.measurable X large μ small hs _ C).comap_le
  let W := complementFieldSaturation (large:=large) μ U
  exact ⟨W,complementFieldSaturation_le (large:=large) μ U,complement_indep_saturation (large:=large) μ hs hU ind,
    complement_saturation_adds_full_raw_join (large:=large) μ hs hU (complement_chart_complete_join (large:=large) μ small (@HomogeneousFibreChart.read X large μ small hs _ C) (@HomogeneousFibreChart.complete X large μ small hs _ C))⟩

#print axioms complement_homogeneous_gives_literal_join
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory Set Filter Function MeasurableSpace
open scoped Cardinal ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]

theorem complement_atomless_upwards (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    {U : MeasurableSpace X} (hu : U≤large) (hU : ComplementFieldAtomless (large:=large) μ U) :
    ComplementFieldAtomless (large:=large) μ large := by
  classical
  intro A mA pA
  by_contra! hA
  let I := {B : Set X // @MeasurableSet X U B ∧ μ (A∩B)=0}
  let E (i : I) := i.1
  obtain ⟨J,cJ,cover⟩ := @finiteMeasure_countable_essential_cover X I large μ _ E (fun i=>hu _ i.2.1)
  let _ : Countable J := cJ.to_subtype
  let B := ⋃ j : J,E j.1
  have mB : @MeasurableSet X U B := @MeasurableSet.iUnion X J U _ _ fun j=>j.1.2.1
  have hAB : μ (A∩B)=0 := by
    rw [show A∩B=⋃ j : J,A∩E j.1 from inter_iUnion A (fun j : J=>E j.1)]
    exact measure_iUnion_null fun j=>j.1.2.2
  let W := Bᶜ
  have mW : @MeasurableSet X U W := mB.compl
  have pW : μ W≠0 := by
    intro zero
    have e : A=(A∩B)∪(A∩W) := by
      ext x
      simp [W]
    exact pA (e ▸ measure_union_null hAB (measure_mono_null inter_subset_right zero))
  obtain ⟨C,mC,hC,z1,z2⟩ := hU W mW pW
  by_cases h : μ (A∩C)=0
  · let i : I := ⟨C,mC,h⟩
    have e : E i\B=C := by ext x; exact ⟨And.left,fun h=>⟨h,hC h⟩⟩
    exact z1 (e ▸ cover i)
  · have hz : μ (A\(A∩C))=0 := hA (A∩C) (mA.inter (hu _ mC)) inter_subset_left h
    have pZ : μ (A∩(W\C))=0 := measure_mono_null (by intro x hx; exact ⟨hx.1,fun h=>hx.2.2 h.2⟩) hz
    let i : I := ⟨W\C,mW.diff mC,pZ⟩
    have e : E i\B=W\C := by ext x; exact ⟨And.left,fun h=>⟨h,h.1⟩⟩
    exact z2 (e ▸ cover i)

theorem complement_completed_field_trace (μ : @Measure X large)
    {U : MeasurableSpace X} (hu : U≤large) {C : Set X}
    (mC : @NullMeasurableSet X U C (μ.trim hu)) :
    ∃ V : Set X,@MeasurableSet X U V ∧ C=ᵐ[μ] V := by
  obtain ⟨B,mB,e⟩ := mC
  exact ⟨B,mB,ae_eq_of_ae_eq_trim e⟩

omit large in
theorem complement_bottom_bank (H : Set (Set X)) : BankField ⊥ H=generateFrom H := by
  apply le_antisymm
  · apply generateFrom_le
    intro A h
    rcases h with h|h
    · exact (bot_le : ⊥≤generateFrom H) _ h
    · exact measurableSet_generateFrom h
  · exact generateFrom_le fun _ h=>measurableSet_generateFrom (Or.inr h)

omit large in
theorem complement_bank_trace_comap {A : Set X} {P : Set (Set X)} {L : MeasurableSpace X}
    (incl : ∀ E∈P,@MeasurableSet X L (A∩E)) :
    MeasurableSpace.comap (Subtype.val : A→X) (BankField ⊥ P)≤
      MeasurableSpace.comap (Subtype.val : A→X) L := by
  rw [complement_bottom_bank,MeasurableSpace.comap_generateFrom]
  apply generateFrom_le
  rintro _ ⟨E,hE,rfl⟩
  refine ⟨A∩E,incl E hE,?_⟩
  ext x
  exact ⟨And.right,fun h=>⟨x.2,h⟩⟩

theorem complement_small_positive_part_blocks (μ : @Measure X large) [@IsProbabilityMeasure X large μ]
    {θ : Cardinal.{u}} (hinf : ℵ₀≤θ) (atomless : ComplementFieldAtomless (large:=large) μ large)
    {V : Set X} (mV : @MeasurableSet X large V) (pV : μ V≠0)
    (ty : ordinaryMeasuredType (large:=large) μ V≤θ) :
    ∃ L : MeasurableSpace X,ComplementFieldAdmissible (large:=large) μ θ L ∧
      ∀ U : MeasurableSpace X,U≤large→
        ComplementFieldIndependent (large:=large) μ L U→¬ComplementFieldAtomless (large:=large) μ U := by
  classical
  obtain ⟨A,mA,hAV,pA,pVA⟩ := atomless V mV pV
  have pAc : μ Aᶜ≠0 := fun h=>pVA (measure_mono_null (fun _ h=>h.2) h)
  have tA : ordinaryMeasuredType (large:=large) μ A≤θ :=
    (relativeMeasuredType_shrink (large:=large) μ ⊥ hAV).trans ty
  obtain ⟨P,gen,hgen⟩ := (relativeMeasuredType_min (large:=large) μ ⊥ A).1
  let T := insert A ((fun E : Set X=>A∩E) '' P)
  let L := generateFrom T
  have hL : L≤large := by
    apply generateFrom_le
    rintro E (e|⟨B,hB,rfl⟩)
    · exact e.symm ▸ mA
    · exact mA.inter (gen.1 B hB)
  have θadd : θ+1=θ := (Cardinal.add_eq_max (b:=1) hinf).trans
    (max_eq_left (Cardinal.one_le_aleph0.trans hinf))
  have mT : #T≤θ := (Cardinal.mk_insert_le.trans
    (add_le_add (Cardinal.mk_image_le.trans (hgen.le.trans tA)) le_rfl)).trans_eq θadd
  have mAL : @MeasurableSet X L A := measurableSet_generateFrom (mem_insert _ _)
  have obs (W : Set X) (mW : @MeasurableSet X large W) :
      ∃ B : Set X,@MeasurableSet X L B ∧ (W∩A)=ᵐ[μ] (B∩A) := by
    obtain ⟨Z,mZ,eZ⟩ := gen.2 (W∩A) (mW.inter mA) inter_subset_right
    have lt : MeasurableSpace.comap (Subtype.val : A→X) (BankField ⊥ P)≤
        MeasurableSpace.comap (Subtype.val : A→X) L :=
      complement_bank_trace_comap fun E hE=>measurableSet_generateFrom (mem_insert_of_mem _ ⟨E,hE,rfl⟩)
    obtain ⟨B,mB,hB⟩ := lt ((Subtype.val : A→X)⁻¹' Z) ⟨Z,mZ,rfl⟩
    refine ⟨B,mB,?_⟩
    filter_upwards [eZ] with x hx
    apply propext
    rw [hx]
    by_cases h : x∈A
    · have b := Set.ext_iff.mp hB ⟨x,h⟩
      simp only [mem_preimage] at b
      simpa only [mem_inter_iff,h,true_and,and_true] using b.symm
    · simp [h]
  have strict : ¬ (∀ B : Set X,@MeasurableSet X large B→@NullMeasurableSet X L B (μ.trim hL)) := by
    obtain ⟨D,mD,hD,zD,zE⟩ := atomless Aᶜ mA.compl pAc
    intro hcc
    obtain ⟨B,mB,eB⟩ := complement_completed_field_trace (large:=large) μ hL (hcc D mD)
    have le : L≤observableTraceField ⊥ Aᶜ := by
      change generateFrom T≤_
      rw [← complement_bottom_bank T]
      apply bankField_trace_of_fixed
      rintro E (e|⟨F,_,rfl⟩)
      · exact Or.inr (e ▸ subset_rfl)
      · exact Or.inr (fun x h hx=>h hx.1)
    have hBT := le B mB
    obtain ⟨Z,mZ,ez⟩ := hBT
    have e : D=ᵐ[μ](Z∩Aᶜ) := by
      refine (eB.mono ?_)
      intro x h
      change (x∈D)=(x∈Z∩Aᶜ)
      rw [← ez]
      exact propext ⟨fun hd=>⟨(Iff.of_eq h).mp hd,hD hd⟩,fun hv=>(Iff.of_eq h).mpr hv.1⟩
    rcases measurableSet_bot_iff.mp mZ with rfl|rfl
    · exact zD ((measure_congr e).trans (by rw [empty_inter,measure_empty]))
    · have ee : (Aᶜ\D)=ᵐ[μ] (∅ : Set X) := e.mono fun x hx=>propext (by simp only [Set.mem_sdiff,mem_empty_iff_false,univ_inter] at *; rw [hx]; tauto)
      exact zE ((measure_congr ee).trans measure_empty)
  refine ⟨L,⟨hL,⟨T,mT,rfl⟩,⟨A,mAL,pA,pAc⟩,strict⟩,?_⟩
  intro U hU ind aU
  obtain ⟨C,mC,_,zC,zCc⟩ := aU univ (@MeasurableSet.univ X U) (by rw [measure_univ]; exact one_ne_zero)
  obtain ⟨B,mB,eb⟩ := obs C (hU _ mC)
  have eq1 : μ (B∩C∩A)=μ (B∩A) := by
    apply measure_congr
    filter_upwards [eb] with x he
    have hd : (x∈C∩A)↔x∈B∩A := Iff.of_eq he
    exact propext ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,(hd.mpr h).1⟩,h.2⟩⟩
  have law1 := ind (B∩A) C (mB.inter mAL) mC
  have re (Z : Set X) : Z∩A∩C=Z∩C∩A := by ext x; simp only [mem_inter_iff]; tauto
  rw [re,eq1] at law1
  have pBA : μ (B∩A)≠0 := by
    have h := ind A C mAL mC
    rw [inter_comm,measure_congr eb] at h
    exact h.trans_ne (mul_ne_zero pA zC)
  have hlt : μ (B∩A)*μ C<μ (B∩A)*1 := by
    apply ENNReal.mul_lt_mul_right pBA (measure_ne_top _ _)
    rw [← measure_univ (μ:=μ)]
    have h := measure_sdiff (μ:=μ) (subset_univ C) ((hU _ mC).nullMeasurableSet) (measure_ne_top μ C)
    by_contra! e
    exact zCc (h.trans (tsub_eq_zero_of_le e))
  rw [mul_one,← law1] at hlt
  exact hlt.false

#print axioms complement_atomless_upwards
#print axioms complement_small_positive_part_blocks
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory Set Filter Function MeasurableSpace
open scoped Cardinal ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]

theorem complement_type_congr_carrier (μ : @Measure X large) {A D : Set X}
    (mA : @MeasurableSet X large A) (mD : @MeasurableSet X large D) (e : A=ᵐ[μ] D) :
    ordinaryMeasuredType (large:=large) μ A=ordinaryMeasuredType (large:=large) μ D := by
  have pass {A D : Set X} (mA : @MeasurableSet X large A) (e : A=ᵐ[μ] D) :
      ordinaryMeasuredType (large:=large) μ D≤ordinaryMeasuredType (large:=large) μ A := by
    obtain ⟨P,⟨mP,gP⟩,eq⟩ := (relativeMeasuredType_min (large:=large) μ ⊥ A).1
    refine ((relativeMeasuredType_min (large:=large) μ ⊥ D).2
      (show #P∈relativeGeneratingTypes (large:=large) μ ⊥ D from ⟨P,⟨mP,?_⟩,rfl⟩)).trans_eq eq
    intro W mW hW
    obtain ⟨B,mB,hB⟩ := gP (W∩A) (mW.inter mA) inter_subset_right
    refine ⟨B,mB,?_⟩
    filter_upwards [e,hB] with x he hb
    have h : (x∈A)↔x∈D := Iff.of_eq he
    exact ⟨fun hx=>⟨hW hx,(hb.mp ⟨hx,h.mpr (hW hx)⟩).2⟩,fun hx=>
      (hb.mpr ⟨h.mpr hx.1,hx.2⟩).1⟩
  exact le_antisymm (pass mD e.symm) (pass mA e)

theorem complement_type_zero_on_null (μ : @Measure X large) {A : Set X} (hA : μ A=0) :
    ordinaryMeasuredType (large:=large) μ A=0 := by
  apply le_antisymm _ bot_le
  apply (relativeMeasuredType_min (large:=large) μ ⊥ A).2
  refine ⟨∅,⟨fun _ h=>False.elim h,fun W _ hW=>⟨∅,@MeasurableSet.empty X (BankField ⊥ ∅),?_⟩⟩,Cardinal.mk_eq_zero _⟩
  have hn : ∀ᵐ x∂μ,x∉A := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hA
  exact hn.mono fun _ hx=>⟨fun h=>False.elim (hx (hW h)),fun h=>False.elim (hx h.1)⟩

theorem complement_type_bound_union (μ : @Measure X large) {A B : Set X}
    (mA : @MeasurableSet X large A) (mB : @MeasurableSet X large B)
    {κ : Cardinal.{u}} (hk : ℵ₀≤κ)
    (hA : ordinaryMeasuredType (large:=large) μ A≤κ) (hB : ordinaryMeasuredType (large:=large) μ B≤κ) :
    ordinaryMeasuredType (large:=large) μ (A∪B)≤κ := by
  obtain ⟨P,⟨mP,gP⟩,eP⟩ := (relativeMeasuredType_min (large:=large) μ ⊥ A).1
  obtain ⟨Q,⟨mQ,gQ⟩,eQ⟩ := (relativeMeasuredType_min (large:=large) μ ⊥ B).1
  let T := insert A (P∪Q)
  have ee : κ+1=κ := (Cardinal.add_eq_max (b:=1) hk).trans (max_eq_left (Cardinal.one_le_aleph0.trans hk))
  have hT : #T≤κ := by
    have sum : #(↥(P∪Q))≤κ := (Cardinal.mk_union_le P Q).trans
      ((add_le_add (eP.le.trans hA) (eQ.le.trans hB)).trans_eq (Cardinal.add_eq_self hk))
    exact ((Cardinal.mk_insert_le).trans (add_le_add sum le_rfl)).trans_eq ee
  refine ((relativeMeasuredType_min (large:=large) μ ⊥ (A∪B)).2
    (show #T∈relativeGeneratingTypes (large:=large) μ ⊥ (A∪B) from ⟨T,⟨?_,?_⟩,rfl⟩)).trans hT
  · rintro E (h|h|h)
    · exact h.symm ▸ mA
    · exact mP E h
    · exact mQ E h
  · intro W mW hW
    obtain ⟨U,mU,hU⟩ := gP (W∩A) (mW.inter mA) inter_subset_right
    obtain ⟨V,mV,hV⟩ := gQ (W∩B) (mW.inter mB) inter_subset_right
    have incl (J : Set (Set X)) (s : J⊆T) : BankField ⊥ J≤BankField ⊥ T :=
      generateFrom_le fun E h=>measurableSet_generateFrom (h.imp_right (fun he=>s he))
    have a : @MeasurableSet X (BankField ⊥ T) A := measurableSet_generateFrom (Or.inr (mem_insert _ _))
    have u := incl P (fun _ h=>mem_insert_of_mem _ (Or.inl h)) _ mU
    have v := incl Q (fun _ h=>mem_insert_of_mem _ (Or.inr h)) _ mV
    refine ⟨(A∩U)∪(Aᶜ∩V),(a.inter u).union (a.compl.inter v),?_⟩
    filter_upwards [hU,hV] with x eu ev
    by_cases ha : x∈A
    · simpa [ha] using eu
    · have ww : x∈W→x∈B := fun h=>(hW h).resolve_left ha
      simp only [mem_inter_iff,mem_union,mem_compl_iff,ha,false_or,false_and,not_false_eq_true,true_and] at *
      exact ⟨fun h=>ev.mp ⟨h,ww h⟩,fun h=>(ev.mpr h).1⟩

def ComplementBranchTrace (μ : @Measure X large) (U : MeasurableSpace X) (A : Set X) : Prop :=
  ∀ V : Set X,@MeasurableSet X large V→∃ C : Set X,@MeasurableSet X U C ∧ (V∩A)=ᵐ[μ](C∩A)

theorem complement_binary_traces_of_generation (μ : @Measure X large)
    (A : Set X) (U : MeasurableSpace X)
    (h : ComplementFieldGenerates (large:=large) μ (generateFrom {A}) U) :
    ComplementBranchTrace (large:=large) μ U A ∧ ComplementBranchTrace (large:=large) μ U Aᶜ := by
  obtain ⟨hu,gen⟩ := h
  have H (D : Set X) (fixed : D⊆A∨D⊆Aᶜ) : ComplementBranchTrace (large:=large) μ U D := by
    intro W mW
    obtain ⟨V,mV,eV⟩ := complement_completed_field_trace (large:=large) μ hu (gen W mW)
    have inj : generateFrom {A}⊔U≤BankField U {A} := by
      apply sup_le
      · exact generateFrom_le (fun _ h=>measurableSet_generateFrom (Or.inr h))
      · exact fun _ h=>measurableSet_generateFrom (Or.inl h)
    have tr := (bankField_trace_of_fixed U (fun E h=>show D⊆E∨D⊆Eᶜ from (mem_singleton_iff.mp h).symm ▸ fixed))
      _ (inj _ mV)
    obtain ⟨Z,mZ,ez⟩ := tr
    refine ⟨Z,mZ,?_⟩
    rw [← ez]
    exact eV.mono fun x e=>congrArg (fun w=>w∧x∈D) e
  exact ⟨H A (Or.inl subset_rfl),H Aᶜ (Or.inr subset_rfl)⟩

#print axioms complement_binary_traces_of_generation
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory Set Filter Function MeasurableSpace
open scoped Cardinal ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]

/-- Transferring a generator from one branch to another uses the
same actual complement event and only the two exact scalar independence
identities. It does not choose point-level isomorphisms. -/
theorem complement_transfer_type_between_branches
    (μ : @Measure X large) [@IsProbabilityMeasure X large μ] {U : MeasurableSpace X}
    (hU : U≤large) (A B H : Set X)
    (mA : @MeasurableSet X large A) (mB : @MeasurableSet X large B) (mH : @MeasurableSet X U H)
    (pA : μ A≠0)
    (lawA : ∀ C : Set X,@MeasurableSet X U C→μ (A∩C)=μ A*μ C)
    (trA : ComplementBranchTrace (large:=large) μ U A)
    (trB : ComplementBranchTrace (large:=large) μ U B) :
    ordinaryMeasuredType (large:=large) μ (B∩H)≤ordinaryMeasuredType (large:=large) μ (A∩H) := by
  classical
  let D := A∩H
  let E := B∩H
  have mD : @MeasurableSet X large D := mA.inter (hU _ mH)
  have mE : @MeasurableSet X large E := mB.inter (hU _ mH)
  obtain ⟨P,⟨mP,gP⟩,ep⟩ := (relativeMeasuredType_min (large:=large) μ ⊥ D).1
  choose C mC cEq using fun i : P=>trA i.1 (mP i.1 i.2)
  let Q := range C
  have mQU : ∀ V∈Q,@MeasurableSet X U V := by rintro V ⟨i,rfl⟩; exact mC i
  have qle : BankField ⊥ Q≤U := by
    rw [complement_bottom_bank]
    exact generateFrom_le mQU
  have mQ : ∀ V∈Q,@MeasurableSet X large V := fun V hV=>hU V (mQU V hV)
  have sat : BankField ⊥ P≤complementFieldSaturation (large:=large) (μ.restrict D) (BankField ⊥ Q) := by
    apply generateFrom_le
    intro W hW
    rcases hW with h|h
    · exact le_complementFieldSaturation (large:=large) (μ.restrict D)
        (bankField_le (large:=large) ⊥ bot_le Q mQ) W (measurableSet_generateFrom (Or.inl h))
    · let i : P := ⟨W,h⟩
      refine ⟨mP W h,C i,measurableSet_generateFrom (Or.inr (mem_range_self i)),?_⟩
      change ∀ᵐ x ∂μ.restrict D,(x∈W)=(x∈C i)
      rw [ae_restrict_iff' mD]
      filter_upwards [cEq i] with x hx hd
      have h : (x∈W∩A)=(x∈C i∩A) := hx
      simpa only [mem_inter_iff,hd.1,and_true] using h
  have hg : RelativeGenerators (large:=large) μ ⊥ E Q := by
    refine ⟨mQ,?_⟩
    intro V mV hVE
    obtain ⟨I,mI,eI⟩ := trB V mV
    let W := D∩I
    obtain ⟨Z,mZ,eZ⟩ := gP W (mD.inter (hU _ mI)) inter_subset_left
    obtain ⟨Z',mZ',eZ'⟩ := (sat Z mZ).2
    have mZ'U : @MeasurableSet X U Z' := qle _ mZ'
    have eqD : (D∩I)=ᵐ[μ] (D∩Z') := by
      have eZR : ∀ᵐ x∂μ,x∈D→(x∈Z)=(x∈Z') :=
        (ae_restrict_iff' mD).mp (show ∀ᵐ x∂μ.restrict D,(x∈Z)=(x∈Z') from eZ')
      filter_upwards [eZ,eZR] with x ex he
      apply propext
      change (x∈D∧x∈I)↔(x∈D∧x∈Z')
      exact ⟨fun h=>⟨h.1,(Iff.of_eq (he h.1)).mp ((ex.mp h).2)⟩,
        fun h=>ex.mpr ⟨h.1,(Iff.of_eq (he h.1)).mpr h.2⟩⟩
    let Null := H∩((I\Z')∪(Z'\I))
    have mNull : @MeasurableSet X U Null := mH.inter ((mI.diff mZ'U).union (mZ'U.diff mI))
    have zero : μ (A∩Null)=0 := by
      apply measure_mono_null (t:={x | ¬(x∈D∩I)=(x∈D∩Z')}) _ (ae_iff.mp eqD)
      intro x hx
      change ¬(x∈D∩I)=(x∈D∩Z')
      have hD : x∈D := ⟨hx.1,hx.2.1⟩
      intro he
      rcases hx.2.2 with h|h
      · exact h.2 (((Iff.of_eq he).mp ⟨hD,h.1⟩).2)
      · exact h.2 (((Iff.of_eq he).mpr ⟨hD,h.1⟩).2)
    have zero' : μ Null=0 := by
      rw [lawA _ mNull] at zero
      exact (mul_eq_zero.mp zero).resolve_left pA
    have good : ∀ᵐ x∂μ,x∉Null := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using zero'
    refine ⟨Z',mZ',?_⟩
    filter_upwards [good,eI] with x hn He
    have hv : x∈V↔x∈I∩B := by
      have ee := Iff.of_eq He
      exact ⟨fun h=>ee.mp ⟨h,(hVE h).1⟩,fun h=>(ee.mpr h).1⟩
    change x∈V↔x∈E∩Z'
    have inside : x∈H→(x∈I↔x∈Z') :=
      fun h=>⟨fun i=>by by_contra z; exact hn ⟨h,Or.inl ⟨i,z⟩⟩,
        fun z=>by by_contra i; exact hn ⟨h,Or.inr ⟨z,i⟩⟩⟩
    exact ⟨fun h=>⟨hVE h,(inside (hVE h).2).mp (hv.mp h).1⟩,
      fun h=>hv.mpr ⟨(inside h.1.2).mpr h.2,h.1.1⟩⟩
  exact ((relativeMeasuredType_min (large:=large) μ ⊥ E).2
    (show #Q∈relativeGeneratingTypes (large:=large) μ ⊥ E from ⟨Q,hg,rfl⟩)).trans
      (Cardinal.mk_range_le.trans_eq ep)

#print axioms complement_transfer_type_between_branches
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory Set Filter Function MeasurableSpace
open scoped Cardinal ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]
variable (μ : @Measure X large) [@IsProbabilityMeasure X large μ]

def ComplementLargeParts (θ : Cardinal.{u}) : Prop :=
  ∀ A : Set X,@MeasurableSet X large A→μ A≠0→θ<ordinaryMeasuredType (large:=large) μ A

def ComplementAllAtomless (θ : Cardinal.{u}) : Prop :=
  ∀ L : MeasurableSpace X,ComplementFieldAdmissible (large:=large) μ θ L→
    ∃ U : MeasurableSpace X,U≤large ∧ ComplementFieldAtomless (large:=large) μ U ∧
      ComplementFieldIndependent (large:=large) μ L U

def ComplementAllGenerating (θ : Cardinal.{u}) : Prop :=
  ∀ L : MeasurableSpace X,ComplementFieldAdmissible (large:=large) μ θ L→
    ∃ U : MeasurableSpace X,U≤large ∧ ComplementFieldIndependent (large:=large) μ L U ∧
      ComplementFieldGenerates (large:=large) μ L U

def ComplementAllLiteral (θ : Cardinal.{u}) : Prop :=
  ∀ L : MeasurableSpace X,ComplementFieldAdmissible (large:=large) μ θ L→
    ∃ U : MeasurableSpace X,U≤large ∧ ComplementFieldIndependent (large:=large) μ L U ∧ L⊔U=large

def ComplementHomogeneousAbove (θ : Cardinal.{u}) : Prop :=
  ∃ κ>θ,RelativelyHomogeneous (large:=large) μ ⊥ univ κ

theorem complement_binary_admissible {θ : Cardinal.{u}} (hθ : ℵ₀≤θ)
    (h : ComplementLargeParts (large:=large) μ θ)
    {A : Set X} (mA : @MeasurableSet X large A) (pA : μ A≠0) (qA : μ Aᶜ≠0) :
    ComplementFieldAdmissible (large:=large) μ θ (generateFrom {A}) := by
  let B : Set (Set X) := {A}
  let L := generateFrom B
  have hs : L≤large := generateFrom_le
    (fun E h=>show @MeasurableSet X large E from (mem_singleton_iff.mp h).symm ▸ mA)
  have ht : #B≤θ := (Cardinal.mk_singleton A).le.trans (Cardinal.one_le_aleph0.trans hθ)
  refine ⟨hs,⟨B,ht,rfl⟩,⟨A,measurableSet_generateFrom (mem_singleton A),pA,qA⟩,?_⟩
  intro hall
  have k := h univ (@MeasurableSet.univ X large) (by rw [measure_univ]; exact one_ne_zero)
  have gen : RelativeGenerators (large:=large) μ ⊥ univ B := by
    refine ⟨fun E hE=>(mem_singleton_iff.mp hE).symm ▸ mA,fun E mE _=>?_⟩
    obtain ⟨W,mW,eW⟩ := complement_completed_field_trace (large:=large) μ hs (hall E mE)
    exact ⟨W,(complement_bottom_bank B).symm ▸ mW,
      eW.mono fun x h=>Iff.of_eq (by simpa only [univ_inter] using h)⟩
  exact k.not_ge (((relativeMeasuredType_min (large:=large) μ ⊥ univ).2
    (show #B∈relativeGeneratingTypes (large:=large) μ ⊥ univ from ⟨B,gen,rfl⟩)).trans ht)

theorem complement_generating_forces_homogeneous {θ : Cardinal.{u}} (hθ : ℵ₀≤θ)
    (h₀ : ∃ L : MeasurableSpace X,ComplementFieldAdmissible (large:=large) μ θ L)
    (h : ComplementLargeParts (large:=large) μ θ)
    (gen : ComplementAllGenerating (large:=large) μ θ) :
    ComplementHomogeneousAbove (large:=large) μ θ := by
  obtain ⟨L,hL,_,⟨F,mF,pF,pFc⟩,_⟩ := h₀
  obtain ⟨A,hAF,κ,H⟩ := exists_positive_homogeneous_restriction (large:=large) μ ⊥ (hL F mF) pF
  have pAc : μ Aᶜ≠0 := fun e=>pFc (measure_mono_null (compl_subset_compl.mpr hAF) e)
  have bκ : θ<κ := (h A H.1 H.2.1).trans_eq (H.2.2 A subset_rfl H.1 H.2.1)
  have bL := complement_binary_admissible (large:=large) μ hθ h H.1 H.2.1 pAc
  obtain ⟨U,hU,ind,genU⟩ := gen (generateFrom {A}) bL
  obtain ⟨trA,trB⟩ := complement_binary_traces_of_generation (large:=large) μ A U genU
  have mA : @MeasurableSet X (generateFrom {A}) A := measurableSet_generateFrom (mem_singleton A)
  have lawA (C : Set X) (mC : @MeasurableSet X U C) : μ (A∩C)=μ A*μ C := ind A C mA mC
  have lawB (C : Set X) (mC : @MeasurableSet X U C) : μ (Aᶜ∩C)=μ Aᶜ*μ C := ind Aᶜ C mA.compl mC
  have other (D : Set X) (hD : D⊆Aᶜ) (mD : @MeasurableSet X large D) (pD : μ D≠0) :
      ordinaryMeasuredType (large:=large) μ D=κ := by
    obtain ⟨C,mC,eC⟩ := trB D mD
    have e : D=ᵐ[μ] (Aᶜ∩C) := by simpa only [inter_eq_left.mpr hD,inter_comm C] using eC
    have ed := complement_type_congr_carrier (large:=large) μ mD (H.1.compl.inter (hU _ mC)) e
    have q : μ C≠0 := by
      intro e0
      apply pD
      rw [measure_congr e,lawB C mC,e0,mul_zero]
    have p : μ (A∩C)≠0 := (lawA C mC).trans_ne (mul_ne_zero H.2.1 q)
    have tr1 := complement_transfer_type_between_branches (large:=large) μ hU A Aᶜ C H.1 H.1.compl
      mC H.2.1 lawA trA trB
    have tr2 := complement_transfer_type_between_branches (large:=large) μ hU Aᶜ A C H.1.compl H.1
      mC pAc lawB trB trA
    rw [ed,le_antisymm tr1 tr2]
    exact H.2.2 _ inter_subset_left (H.1.inter (hU _ mC)) p
  refine ⟨κ,bκ,MeasurableSet.univ,by rw [measure_univ]; exact one_ne_zero,?_⟩
  intro D _ mD pD
  let P := D∩A
  let Q := D∩Aᶜ
  have mP : @MeasurableSet X large P := mD.inter H.1
  have mQ : @MeasurableSet X large Q := mD.inter H.1.compl
  have d : D=P∪Q := by ext x; simp [P,Q]
  have h1 : μ P≠0→ ordinaryMeasuredType (large:=large) μ P=κ := H.2.2 _ inter_subset_right mP
  have h2 : μ Q≠0→ ordinaryMeasuredType (large:=large) μ Q=κ := other _ inter_subset_right mQ
  have h1' : ordinaryMeasuredType (large:=large) μ P≤κ := by
    by_cases hp : μ P≠0
    · exact (h1 hp).le
    · exact (complement_type_zero_on_null (large:=large) μ (not_not.mp hp)).trans_le bot_le
  have h2' : ordinaryMeasuredType (large:=large) μ Q≤κ := by
    by_cases hp : μ Q≠0
    · exact (h2 hp).le
    · exact (complement_type_zero_on_null (large:=large) μ (not_not.mp hp)).trans_le bot_le
  apply le_antisymm
  · rw [d]
    exact complement_type_bound_union (large:=large) μ mP mQ (hθ.trans bκ.le) h1' h2'
  · by_cases hp : μ P≠0
    · exact (h1 hp).symm.trans_le (relativeMeasuredType_shrink (large:=large) μ ⊥ inter_subset_left)
    · have hq : μ Q≠0 := fun eq=>pD (d.symm ▸ measure_union_null (not_not.mp hp) eq)
      exact (h2 hq).symm.trans_le (relativeMeasuredType_shrink (large:=large) μ ⊥ inter_subset_left)

/-- Corollary 11.4.5, Independent complements, geo:c:anton.
Theta is any infinite cardinal, and admissibility uses the actual completed
restricted subfield, not completion by arbitrary ambient null sets. -/
theorem printed_independent_complements (θ : Cardinal.{u}) (hθ : ℵ₀≤θ)
    (hn : ∃ L : MeasurableSpace X,ComplementFieldAdmissible (large:=large) μ θ L) :
    (ComplementAllAtomless (large:=large) μ θ ↔ ComplementLargeParts (large:=large) μ θ) ∧
    (ComplementLargeParts (large:=large) μ θ →
      (ComplementAllGenerating (large:=large) μ θ ↔ ComplementHomogeneousAbove (large:=large) μ θ) ∧
        (ComplementHomogeneousAbove (large:=large) μ θ→ComplementAllLiteral (large:=large) μ θ)) := by
  constructor
  · constructor
    · intro h A mA pA
      by_contra! hi
      obtain ⟨L,hL⟩ := hn
      obtain ⟨U,hU,aU,_⟩ := h L hL
      have ha := complement_atomless_upwards (large:=large) μ hU aU
      obtain ⟨L',adm,ob⟩ := complement_small_positive_part_blocks (large:=large) μ hθ ha mA pA hi
      obtain ⟨U',hu',a',i'⟩ := h L' adm
      exact ob U' hu' i' a'
    · intro h L hL
      obtain ⟨hs,⟨F,hF,eF⟩,_,_⟩ := hL
      exact complement_fair_independent_field (large:=large) μ L hs
        (complement_relative_atomless_of_large_parts (large:=large) μ L hs F eF hF h)
  · intro h
    have lit : ComplementHomogeneousAbove (large:=large) μ θ→ComplementAllLiteral (large:=large) μ θ := by
      rintro ⟨κ,hκ,H⟩ L ⟨hs,⟨F,hF,eF⟩,_,_⟩
      exact complement_homogeneous_gives_literal_join (large:=large) μ L hs F eF hθ hκ hF H
    refine ⟨⟨complement_generating_forces_homogeneous (large:=large) μ hθ hn h,?_⟩,lit⟩
    intro ho L hL
    obtain ⟨U,hU,ind,eq⟩ := lit ho L hL
    refine ⟨U,hU,ind,⟨eq.le,?_⟩⟩
    intro A mA
    exact ⟨A,eq.symm ▸ mA,EventuallyEq.rfl⟩

#print axioms printed_independent_complements
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
