module
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.Convex.Birkhoff
public import EntropyEnvelope
public import PrintedSimultaneousImprovement
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
@[expose] public section
open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
noncomputable section

variable {U I : Type*} [MeasurableSpace U]

theorem integrable_unitBound (μ : Measure U) [IsFiniteMeasure μ]
    {f : U→ℝ} (mf : AEMeasurable f μ) (bf : ∀ x,0≤f x ∧ f x≤1) : Integrable f μ :=
  Integrable.of_bound mf.aestronglyMeasurable 1 (Eventually.of_forall fun x=>by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (bf x).1] using (bf x).2)

def dominatedPrice (μ : FiniteMeasure U) (f : U→ℝ) (b : ∀ x,0≤f x ∧ f x≤1) :
    Dominated μ := by
  have h : (μ : Measure U).withDensity (fun x=>ENNReal.ofReal (f x))≤μ := by
    have h := withDensity_mono (μ := (μ : Measure U))
      (show (fun x=>ENNReal.ofReal (f x))≤ᵐ[(μ : Measure U)] (1 : U→ℝ≥0∞) from
        Eventually.of_forall fun x=>by simpa using ENNReal.ofReal_le_ofReal (b x).2)
    simpa only [withDensity_one] using h
  exact ⟨⟨_,isFiniteMeasure_of_le _ h⟩,h⟩

theorem dominatedPrice_eval (μ : FiniteMeasure U) (f : U→ℝ) (mf : Measurable f)
    (b : ∀ x,0≤f x ∧ f x≤1) {A : Set U} (mA : MeasurableSet A) :
    ((dominatedPrice μ f b).row : Measure U).real A=∫ x in A,f x ∂(μ : Measure U) := by
  rw [Measure.real,show ((dominatedPrice μ f b).row : Measure U)=
    (μ : Measure U).withDensity (fun x=>ENNReal.ofReal (f x)) from rfl,withDensity_apply _ mA,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_unitBound ((μ : Measure U).restrict A)
      mf.aemeasurable b) (Eventually.of_forall fun x=>(b x).1),
    ENNReal.toReal_ofReal (integral_nonneg (fun x=>(b x).1))]

def unitDensity (μ : FiniteMeasure U) (ν : Dominated μ) (x : U) : ℝ :=
  min 1 (((ν.row : Measure U).rnDeriv μ x).toReal)

theorem measurable_unitDensity (μ : FiniteMeasure U) (ν : Dominated μ) :
    Measurable (unitDensity μ ν) :=
  measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem unitDensity_bound (μ : FiniteMeasure U) (ν : Dominated μ) (x : U) :
    0≤unitDensity μ ν x ∧ unitDensity μ ν x≤1 :=
  ⟨le_min (by norm_num) ENNReal.toReal_nonneg,min_le_left _ _⟩

theorem setIntegral_unitDensity (μ : FiniteMeasure U) (ν : Dominated μ)
    {A : Set U} (mA : MeasurableSet A) :
    (∫ x in A,unitDensity μ ν x ∂(μ : Measure U))=(ν.row : Measure U).real A := by
  have ac : (ν.row : Measure U)≪μ := Measure.absolutelyContinuous_of_le ν.row_le
  have eq : unitDensity μ ν=ᵐ[(μ : Measure U)] fun x=>((ν.row : Measure U).rnDeriv μ x).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le ν.row_le] with x hx
    exact min_eq_right (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx)
  rw [integral_congr_ae (ae_restrict_of_ae eq)]
  simpa only [mul_one,integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
    (setIntegral_toReal_rnDeriv_mul ac (f := fun _ : U=>(1:ℝ)) mA)

theorem transported_setIntegral (μ : FiniteMeasure U) (d : U≃ᵐ U)
    (pd : MeasurePreserving d (μ : Measure U) μ) (g : U→ℝ) (A : Set U) :
    (∫ x in A,g (d x) ∂(μ : Measure U))=∫ x in d.symm ⁻¹' A,g x ∂(μ : Measure U) := by
  have pe : d ⁻¹' (d.symm ⁻¹' A)=A := by ext x; simp
  rw [← pd.setIntegral_preimage_emb d.measurableEmbedding g (d.symm ⁻¹' A),pe]

variable [TopologicalSpace U] [T2Space U] [BorelSpace U] [CompactSpace U]
  [HasOuterApproxClosed U] [ZeroDimensionalSpace U]

/-- A.e. domination along every physical graph follows from bounded prices
on arbitrary finite subfamilies. Each graph has its own null set. -/
theorem all_graph_prices_of_finite
    (μ : FiniteMeasure U) [((μ : Measure U)).OuterRegular]
    [((μ : Measure U)).InnerRegularCompactLTTop]
    (d : I→U≃ᵐ U) (pd : ∀ i,MeasurePreserving (d i) (μ : Measure U) μ)
    (w : I→U→ℝ) (mw : ∀ i,AEMeasurable (w i) μ)
    (bw : ∀ i x,0≤w i x ∧ w i x≤1) (v : ℝ)
    (fin : ∀ (F : Finset I) (ε : ℝ),0<ε→∃ (f g : U→ℝ),Measurable f ∧ Measurable g ∧
      (∀ x,0≤f x ∧ f x≤1) ∧ (∀ x,0≤g x ∧ g x≤1) ∧
      (∀ i∈F,∀ᵐ x ∂(μ : Measure U),w i x≤f x+g (d i x)) ∧
      (∫ x,f x ∂(μ : Measure U))+(∫ x,g x ∂(μ : Measure U))≤v+ε) :
    ∃ (f g : U→ℝ),Measurable f ∧ Measurable g ∧
      (∀ x,0≤f x ∧ f x≤1) ∧ (∀ x,0≤g x ∧ g x≤1) ∧
      (∀ i,∀ᵐ x ∂(μ : Measure U),w i x≤f x+g (d i x)) ∧
      (∫ x,f x ∂(μ : Measure U))+(∫ x,g x ∂(μ : Measure U))≤v := by
  classical
  let X := Dominated μ × Dominated μ
  let J := {A : Set U // MeasurableSet A}
  let e (n : ℕ) : ℝ := 1/(n+1)
  have en (n : ℕ) : 0<e n := by dsimp [e]; positivity
  let cost (p : X) := (p.1.row : Measure U).real univ+(p.2.row : Measure U).real univ
  let S (k : Finset I × ℕ) : Set X := {p | cost p≤v+e k.2 ∧
    ∀ i ∈ k.1,∀ A : J,(∫ x in A.val,w i x ∂(μ : Measure U))≤
      (p.1.row : Measure U).real A.val+(p.2.row : Measure U).real ((d i).symm ⁻¹' A.val)}
  have cc : Continuous cost :=
    ((dominated_continuous_evalReal μ MeasurableSet.univ).comp continuous_fst).add
      ((dominated_continuous_evalReal μ MeasurableSet.univ).comp continuous_snd)
  have cs (k : Finset I×ℕ) : IsClosed (S k) := by
    have eq : S k={p | cost p≤v+e k.2} ∩
        ⋂ i∈k.1, ⋂ A : J,{p : X | (∫ x in A.val,w i x ∂(μ : Measure U)) ≤
          (p.1.row : Measure U).real A.val+(p.2.row : Measure U).real ((d i).symm ⁻¹' A.val)} := by
      ext p
      simp [S]
    rw [eq]
    apply (isClosed_le cc continuous_const).inter
    exact isClosed_iInter fun i=>isClosed_iInter fun _=>isClosed_iInter fun A=>
      isClosed_le continuous_const
        (((dominated_continuous_evalReal μ A.property).comp continuous_fst).add
          ((dominated_continuous_evalReal μ ((d i).symm.measurable A.property)).comp continuous_snd))
  have ds : Directed (· ⊇ ·) S := by
    intro i j
    refine ⟨(i.1∪j.1,max i.2 j.2),?_,?_⟩
    · intro p hp
      exact ⟨hp.1.trans (add_le_add_right (Nat.one_div_le_one_div (le_max_left _ _)) v),
        fun k hk=>hp.2 k (Finset.mem_union_left _ hk)⟩
    · intro p hp
      exact ⟨hp.1.trans (add_le_add_right (Nat.one_div_le_one_div (le_max_right _ _)) v),
        fun k hk=>hp.2 k (Finset.mem_union_right _ hk)⟩
  have ns (k : Finset I×ℕ) : (S k).Nonempty := by
    obtain ⟨f,g,mf,mg,bf,bg,cov,cst⟩ := fin k.1 (e k.2) (en k.2)
    refine ⟨(dominatedPrice μ f bf,dominatedPrice μ g bg), ?_,?_⟩
    · simpa only [cost,dominatedPrice_eval μ f mf bf MeasurableSet.univ,
        dominatedPrice_eval μ g mg bg MeasurableSet.univ,Measure.restrict_univ] using cst
    · intro i hi A
      have ig : Integrable (fun x=>g (d i x)) (μ : Measure U) :=
        integrable_unitBound (μ : Measure U) (mg.comp (d i).measurable).aemeasurable
          (fun x=>bg (d i x))
      rw [dominatedPrice_eval μ f mf bf A.property,
        dominatedPrice_eval μ g mg bg ((d i).symm.measurable A.property),
        ← transported_setIntegral μ (d i) (pd i) g A.val,
        ← integral_add (integrable_unitBound (μ : Measure U) mf.aemeasurable bf).integrableOn
          ig.integrableOn]
      exact integral_mono_ae (integrable_unitBound (μ : Measure U) (mw i) (bw i)).integrableOn
        ((integrable_unitBound (μ : Measure U) mf.aemeasurable bf).add
          (integrable_unitBound (μ : Measure U) (mg.comp (d i).measurable).aemeasurable
            (fun x=>bg (d i x)))).integrableOn (ae_restrict_of_ae (cov i hi))
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S ds ns (fun k=>(cs k).isCompact) cs
  have hp' (k : Finset I×ℕ) : p∈S k := mem_iInter.1 hp k
  let f := unitDensity μ p.1
  let g := unitDensity μ p.2
  refine ⟨f,g,measurable_unitDensity μ _,measurable_unitDensity μ _,unitDensity_bound μ _,
    unitDensity_bound μ _,?_,?_⟩
  · intro i
    apply ae_le_of_forall_setIntegral_le (integrable_unitBound (μ : Measure U) (mw i) (bw i))
    · exact (integrable_unitBound (μ : Measure U) (measurable_unitDensity μ p.1).aemeasurable
        (unitDensity_bound μ p.1)).add
        (integrable_unitBound (μ : Measure U) ((measurable_unitDensity μ p.2).comp
          (d i).measurable).aemeasurable (fun x=>unitDensity_bound μ p.2 (d i x)))
    · intro A mA _
      have ig : Integrable (fun x=>g (d i x)) (μ : Measure U) :=
        integrable_unitBound (μ : Measure U) ((measurable_unitDensity μ p.2).comp
          (d i).measurable).aemeasurable (fun x=>unitDensity_bound μ p.2 (d i x))
      have qa := (hp' ({i},0)).2 i (Finset.mem_singleton_self _) ⟨A,mA⟩
      rw [integral_add (integrable_unitBound (μ : Measure U) (measurable_unitDensity μ p.1).aemeasurable
          (unitDensity_bound μ p.1)).integrableOn ig.integrableOn,
        transported_setIntegral μ (d i) (pd i) g A,
        setIntegral_unitDensity μ p.1 mA,setIntegral_unitDensity μ p.2 ((d i).symm.measurable mA)]
      exact qa
  · have h (n : ℕ) : cost p≤v+e n := (hp' (∅,n)).1
    have ht : Tendsto (fun n=>v+e n) atTop (𝓝 v) := by
      simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add v
    have cv := ge_of_tendsto ht (Eventually.of_forall h)
    have ef : (∫ x,f x ∂(μ : Measure U))=(p.1.row : Measure U).real univ := by
      simpa only [Measure.restrict_univ] using setIntegral_unitDensity μ p.1 MeasurableSet.univ
    have eg : (∫ x,g x ∂(μ : Measure U))=(p.2.row : Measure U).real univ := by
      simpa only [Measure.restrict_univ] using setIntegral_unitDensity μ p.2 MeasurableSet.univ
    rw [ef,eg]
    exact cv

#print axioms all_graph_prices_of_finite
end
end InvariantsUniversality.Transport.FinitePermutation

@[expose] public section
open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section

abbrev Cantor := ℕ→Bool
abbrev cantorHaar := fair ℕ

@[simp] theorem shift_cancel (s x : Cantor) : shift s (shift s x)=x := by
  funext n
  simp only [shift]
  cases s n <;> cases x n <;> rfl

theorem shift_parameter_inj (x : Cantor) : Injective (fun s : Cantor=>shift s x) := by
  intro a b e
  funext n
  simpa [shift] using congrFun e n

theorem continuous_shift_pair : Continuous (fun p : Cantor×Cantor=>shift p.1 p.2) := by
  apply continuous_pi
  intro n
  have hc : Continuous (fun p : Cantor×Cantor=>(p.1 n,p.2 n)) :=
    ((continuous_apply n).comp continuous_fst).prodMk ((continuous_apply n).comp continuous_snd)
  simpa only [shift,Function.comp_def] using
    (continuous_of_discreteTopology (f:=fun p : Bool×Bool=>Bool.xor p.1 p.2)).comp hc

theorem continuous_shift (s : Cantor) : Continuous (shift s) :=
  continuous_shift_pair.comp (continuous_const.prodMk continuous_id)

def shiftMeasurableEquiv (s : Cantor) : Cantor ≃ᵐ Cantor where
  toFun := shift s
  invFun := shift s
  left_inv := shift_cancel s
  right_inv := shift_cancel s
  measurable_toFun := measurable_shift s
  measurable_invFun := measurable_shift s

theorem shift_preserves_fair (s : Cantor) : MeasurePreserving (shift s) cantorHaar cantorHaar :=
  ⟨measurable_shift s,fair_map_shift s⟩

/-- Actual homeomorphisms made of finitely many translations. The finite
equality pieces are automatically clopen (proved below). -/
structure FiniteClopenTranslation where
  map : Cantor ≃ₜ Cantor
  shifts : Finset Cantor
  law : ∀ x : Cantor,∃ s∈shifts,map x=shift s x

instance : CoeFun FiniteClopenTranslation (fun _=>Cantor→Cantor) :=
  ⟨fun t=>t.map⟩

def finiteClopenIdentity : FiniteClopenTranslation := by
  classical
  exact ⟨Homeomorph.refl _,{fun _=>false},fun x=>⟨_,Finset.mem_singleton_self _,by
    funext n
    simp [shift]⟩⟩

def translationCell (φ : FiniteClopenTranslation) (s : Cantor) := {x | φ x=shift s x}

theorem translationCell_unique (φ : FiniteClopenTranslation) {s t x : Cantor}
    (a : x∈translationCell φ s) (b : x∈translationCell φ t) : s=t :=
  shift_parameter_inj x (a.symm.trans b)

theorem translationCell_closed (φ : FiniteClopenTranslation) (s : Cantor) :
    IsClosed (translationCell φ s) :=
  isClosed_eq φ.map.continuous_toFun (continuous_shift s)

theorem translationCell_clopen (φ : FiniteClopenTranslation) (s : Cantor) :
    IsClopen (translationCell φ s) := by
  classical
  refine ⟨translationCell_closed φ s,?_⟩
  have ee : (translationCell φ s)ᶜ=⋃ t : {t : Cantor // t∈φ.shifts.erase s},
      translationCell φ t.val := by
    ext x
    simp only [mem_compl_iff,mem_iUnion]
    constructor
    · intro xh
      obtain ⟨t,ht,xt⟩ := φ.law x
      have ne : t≠s := fun h=>xh (h ▸ xt)
      exact ⟨⟨t,Finset.mem_erase.2 ⟨ne,ht⟩⟩,xt⟩
    · rintro ⟨t,ht⟩ hx
      exact (Finset.mem_erase.1 t.property).1 (translationCell_unique φ ht hx)
  exact isClosed_compl_iff.mp (ee ▸ isClosed_iUnion_of_finite fun t=>translationCell_closed φ t.val)

/-- The physical finite clopen cover is also recovered from the finite
translation-range definition. Disjointness is pointwise elsewhere above. -/
theorem finiteClopenTranslation_exact (φ : Cantor ≃ₜ Cantor) :
    (∃ t : FiniteClopenTranslation,t.map=φ) ↔
    ∃ (F : Finset Cantor) (C : Cantor→Set Cantor),
      (∀ s∈F,IsClopen (C s)) ∧ (∀ s∈F,∀ q∈F,s≠q→Disjoint (C s) (C q)) ∧
      (∀ x,∃ s∈F,x∈C s) ∧ (∀ s∈F,∀ x∈C s,φ x=shift s x) := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨t.shifts,translationCell t,fun s _=>translationCell_clopen t s,?_,t.law,?_⟩
    · intro s _ q _ ne
      exact disjoint_left.2 fun x a b=>ne (translationCell_unique t a b)
    · exact fun _ _ _ h=>h
  · rintro ⟨F,C,_,_,cover,eq⟩
    exact ⟨⟨φ,F,fun x=>by
      obtain ⟨s,hs,hx⟩ := cover x
      exact ⟨s,hs,eq s hs x hx⟩⟩,rfl⟩

theorem preserves_fair_of_finiteClopenTranslation (φ : FiniteClopenTranslation) :
    MeasurePreserving φ cantorHaar cantorHaar := by
  have mf : Measurable φ := φ.map.continuous_toFun.measurable
  refine ⟨mf,?_⟩
  ext A mA
  rw [Measure.map_apply mf mA]
  let J := {s : Cantor // s∈φ.shifts}
  let E (j : J) := translationCell φ j.val ∩ φ ⁻¹' A
  let F (j : J) := φ.map.symm ⁻¹' translationCell φ j.val ∩ A
  have mE (j : J) : MeasurableSet (E j) :=
    (translationCell_closed φ j.val).measurableSet.inter (mf mA)
  have mF (j : J) : MeasurableSet (F j) :=
    (φ.map.continuous_invFun.measurable (translationCell_closed φ j.val).measurableSet).inter mA
  have dE : Pairwise (Disjoint on E) := by
    intro i j h
    exact Set.disjoint_left.2 fun x ex ey=>h (Subtype.ext (translationCell_unique φ ex.1 ey.1))
  have dF : Pairwise (Disjoint on F) := by
    intro i j h
    exact Set.disjoint_left.2 fun x ex ey=>h (Subtype.ext (translationCell_unique φ ex.1 ey.1))
  have uE : (⋃ j,E j)=φ ⁻¹' A := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_,h⟩=>h.2,fun h=>by
      obtain ⟨j,hj,sj⟩ := φ.law x
      exact ⟨⟨j,hj⟩,sj,h⟩⟩
  have uF : (⋃ j,F j)=A := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_,h⟩=>h.2,fun h=>by
      obtain ⟨j,hj,sj⟩ := φ.law (φ.map.symm x)
      exact ⟨⟨j,hj⟩,sj,h⟩⟩
  have same (j : J) : cantorHaar (E j)=cantorHaar (F j) := by
    have ee : shift j.val ⁻¹' F j=E j := by
      ext x
      constructor
      · intro h
        have h₁ : φ (φ.map.symm (shift j.val x))=shift j.val (φ.map.symm (shift j.val x)) := h.1
        have h₂ : φ.map.symm (shift j.val x)=x := by
          have h3 : shift j.val (φ.map.symm (shift j.val x))=shift j.val x := h₁.symm.trans (φ.map.apply_symm_apply _)
          simpa only [shift_cancel] using congrArg (shift j.val) h3
        have hx : φ x=shift j.val x := (congrArg φ h₂).symm.trans (φ.map.apply_symm_apply _)
        refine ⟨hx,?_⟩
        change φ x∈A
        rw [hx]
        exact h.2
      · intro h
        have hx : φ x=shift j.val x := h.1
        have hs : φ.map.symm (shift j.val x)=x := hx ▸ φ.map.symm_apply_apply x
        refine ⟨by simpa only [mem_preimage,hs] using h.1,?_⟩
        change shift j.val x∈A
        rw [← hx]
        exact h.2
    rw [← ee,(shift_preserves_fair j.val).measure_preimage (mF j).nullMeasurableSet]
  rw [← uE,← uF,measure_iUnion dE mE,measure_iUnion dF mF]
  exact tsum_congr same

/-- Prefix words and literal clopen translations with an exact prescribed
permutation of their cells. The shifts need not vanish off the prefix. -/
theorem tapePrefix_shift (n : ℕ) (s x : Cantor) :
    tapePrefix n (shift s x)=shift (tapePrefix n s) (tapePrefix n x) := by
  ext j
  unfold tapePrefix shift
  rfl

theorem physical_prefix_permutation (n : ℕ) (σ : Equiv.Perm (Fin n→Bool))
    (s : (Fin n→Bool)→Cantor)
    (fit : ∀ a,shift (tapePrefix n (s a)) a=σ a) :
    ∃ φ : FiniteClopenTranslation,∀ x,φ x=shift (s (tapePrefix n x)) x := by
  classical
  have hτ : Continuous (tapePrefix n) :=
    continuous_pi fun i=>by simpa only [tapePrefix] using (continuous_apply (A:=fun _ : ℕ=>Bool) i.val)
  let F (x : Cantor) := shift (s (tapePrefix n x)) x
  let G (x : Cantor) := shift (s (σ.symm (tapePrefix n x))) x
  have fP (x : Cantor) : tapePrefix n (F x)=σ (tapePrefix n x) := by
    simpa only [F,tapePrefix_shift] using fit (tapePrefix n x)
  have gP (x : Cantor) : tapePrefix n (G x)=σ.symm (tapePrefix n x) := by
    let a := σ.symm (tapePrefix n x)
    have eh : shift (tapePrefix n (s a)) a=tapePrefix n x :=
      (fit a).trans (σ.apply_symm_apply _)
    have ep : shift (tapePrefix n (s a)) (tapePrefix n x)=a := by
      rw [← eh]
      ext i
      simp only [shift,tapePrefix]
      cases s a i.val <;> cases a i <;> rfl
    simpa only [G,a,tapePrefix_shift] using ep
  have cf : Continuous F :=
    continuous_shift_pair.comp (((continuous_of_discreteTopology (f:=s)).comp hτ).prodMk continuous_id)
  have cg : Continuous G :=
    continuous_shift_pair.comp (((continuous_of_discreteTopology (f:=s∘σ.symm)).comp hτ).prodMk continuous_id)
  let φ : Cantor ≃ₜ Cantor := {
    toFun := F
    invFun := G
    left_inv := fun x=>by
      have ee : σ.symm (tapePrefix n (F x))=tapePrefix n x := by rw [fP,Equiv.symm_apply_apply]
      change shift (s (σ.symm (tapePrefix n (F x)))) (F x)=x
      rw [ee]
      exact shift_cancel _ _
    right_inv := fun x=>by
      change shift (s (tapePrefix n (G x))) (G x)=x
      rw [gP]
      exact shift_cancel _ _
    continuous_toFun := cf
    continuous_invFun := cg }
  exact ⟨⟨φ,Finset.univ.image s,fun x=>⟨s (tapePrefix n x),Finset.mem_image.2 ⟨_,Finset.mem_univ _,rfl⟩,rfl⟩⟩,
    fun _=>rfl⟩

theorem finite_translation_graph_aeMeasurable (φ : FiniteClopenTranslation) (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar) :
    AEMeasurable (fun x=>b x (φ x)) cantorHaar := by
  let J := {s : Cantor // s∈φ.shifts}
  have he : ∀ᵐ x ∂cantorHaar,∀ j : J,(m j.val).mk _ x=b x (shift j.val x) :=
    ae_all_iff.2 fun j=>(m j.val).ae_eq_mk.symm
  let S (x : Cantor) : ℝ := ∑ j : J, (translationCell φ j.val).indicator ((m j.val).mk _) x
  have ms : Measurable S := Finset.measurable_sum _ fun j _=>
    (m j.val).measurable_mk.indicator (translationCell_closed φ j.val).measurableSet
  apply ms.aemeasurable.congr
  filter_upwards [he] with x hx
  obtain ⟨j,hj,eq⟩ := φ.law x
  let k : J := ⟨j,hj⟩
  have mx : x∈translationCell φ k.val := eq
  rw [show S x=∑ j : J,(translationCell φ j.val).indicator ((m j.val).mk _) x from rfl,
    Finset.sum_eq_single k,indicator_of_mem mx,hx k,← eq]
  · intro i _ ik
    apply indicator_of_notMem
    exact fun h=>ik (Subtype.ext (translationCell_unique φ h mx))
  · intro nk
    exfalso
    exact nk (Finset.mem_univ _)

#print axioms preserves_fair_of_finiteClopenTranslation
#print axioms physical_prefix_permutation
#print axioms finite_translation_graph_aeMeasurable
end
end InvariantsUniversality.Transport.FinitePermutation

@[expose] public section
open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.EntropyEnvelope
noncomputable section

theorem measurable_tapePrefix_perm (n : ℕ) : Measurable (tapePrefix n) := by
  unfold tapePrefix
  exact measurable_pi_iff.2 fun i=>measurable_pi_apply i.val

theorem finite_distinguished_prefix (F : Finset Cantor) :
    ∃ N : ℕ,∀ n≥N,Set.InjOn (tapePrefix n) (F : Set Cantor) := by
  classical
  have hd (a b : Cantor) (h : a≠b) : ∃ k,a k≠b k := by
    by_contra! hh
    exact h (funext hh)
  let k (p : Cantor×Cantor) : ℕ := if h : p.1≠p.2 then (hd _ _ h).choose else 0
  let N := (F.product F).sup k+1
  refine ⟨N,fun n hn a ha b hb e=>?_⟩
  by_contra ne
  have hk : k (a,b)<n := (Nat.lt_succ_of_le
    (Finset.le_sup (f:=k) (Finset.mem_product.2 ⟨ha,hb⟩))).trans_le hn
  have es : k (a,b)=(hd a b ne).choose := dite_eq_left ne
  have ep := congrFun e ⟨k (a,b),hk⟩
  simp only [tapePrefix,es] at ep
  exact (hd a b ne).choose_spec ep

def tapePrefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace Cantor) where
  seq n := MeasurableSpace.comap (tapePrefix n) inferInstance
  mono' := by
    intro m n h
    let f (z : Fin n→Bool) : Fin m→Bool := fun i=>z (Fin.castLE h i)
    have e : tapePrefix m=f∘tapePrefix n := by
      funext x i
      simp [f,tapePrefix]
    change MeasurableSpace.comap (tapePrefix m) inferInstance ≤
      MeasurableSpace.comap (tapePrefix n) inferInstance
    rw [e,←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable f).comap_le
  le' n := (measurable_tapePrefix_perm n).comap_le

theorem tapePrefixFiltration_generates :
    (⨆ n,tapePrefixFiltration n)=(inferInstance : MeasurableSpace Cantor) := by
  refine le_antisymm (iSup_le tapePrefixFiltration.le) ?_
  have hm (n : ℕ) : @Measurable Cantor (Fin n→Bool) (⨆ k,tapePrefixFiltration k) _ (tapePrefix n) :=
    Measurable.of_comap_le (le_iSup tapePrefixFiltration n)
  have hx (k : ℕ) : @Measurable Cantor Bool (⨆ n,tapePrefixFiltration n) _ (fun x=>x k) := by
    simpa only [tapePrefix,Function.comp_def] using
      (measurable_pi_apply (⟨k,Nat.lt_succ_self k⟩ : Fin (k+1))).comp (hm (k+1))
  change (⨆ i : ℕ,MeasurableSpace.comap (fun (x : Cantor)=>x i) (inferInstance : MeasurableSpace Bool))≤_
  exact iSup_le fun i=>(hx i).comap_le

theorem tapePrefix_avg_L1 (v : Cantor→ℝ) (mv : Measurable v)
    (bv : ∀ x,0≤v x ∧ v x≤1) :
    Tendsto (fun n=>∫ x,|v x-finiteCellAverage cantorHaar (tapePrefix n) v (tapePrefix n x)| ∂cantorHaar)
      atTop (𝓝 0) := by
  let F := tapePrefixFiltration
  have hv := integrable_unitBound cantorHaar mv.aemeasurable bv
  have hm : StronglyMeasurable[⨆ n, F n] v :=
    tapePrefixFiltration_generates.symm ▸ mv.stronglyMeasurable
  have hc := hv.tendsto_ae_condExp (ℱ:=F) hm
  let a (n : ℕ) (x : Cantor) := finiteCellAverage cantorHaar (tapePrefix n) v (tapePrefix n x)
  have e (n : ℕ) : a n=ᵐ[cantorHaar] cantorHaar[v | F n] :=
    finiteCellAverage_eq_condExp cantorHaar (tapePrefix n) (measurable_tapePrefix_perm n)
      v mv 1 zero_le_one bv
  have ae : ∀ᵐ x ∂cantorHaar,Tendsto (fun n=>a n x) atTop (𝓝 (v x)) := by
    filter_upwards [hc,ae_all_iff.2 e] with x hx he
    rwa [show (fun n=>a n x)=(fun n=>cantorHaar[v | F n] x) from funext he]
  have ba (n : ℕ) (x : Cantor) : 0≤a n x ∧ a n x≤1 :=
    finiteCellAverage_bound cantorHaar (tapePrefix n) v 1 zero_le_one bv (tapePrefix n x)
  have ma (n : ℕ) : Measurable (a n) :=
    (measurable_of_countable _).comp (measurable_tapePrefix_perm n)
  have bound (n : ℕ) : ∀ᵐ x ∂cantorHaar, ‖|v x-a n x|‖≤1 := Eventually.of_forall fun x=>by
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.2 ⟨by linarith [(bv x).1,(ba n x).2],by linarith [(bv x).2,(ba n x).1]⟩
  have ha : ∀ᵐ x ∂cantorHaar,Tendsto (fun n=>|v x-a n x|) atTop (𝓝 ((0:ℝ))) := by
    filter_upwards [ae] with x h
    simpa only [sub_self,abs_zero] using ((tendsto_const_nhds (x:=v x)).sub h).abs
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ:=cantorHaar)
      (bound:=fun _=>1) (F:=fun n x=>|v x-a n x|) (f:=fun _=>0)
      (Eventually.of_forall fun n=>(continuous_abs.measurable.comp (mv.sub (ma n))).aestronglyMeasurable)
      (Eventually.of_forall bound) (integrable_const 1) ha)

#print axioms tapePrefix_avg_L1
end
end InvariantsUniversality.Transport.FinitePermutation

@[expose] public section
open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
noncomputable section

noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

def cantorProb : ProbabilityMeasure Cantor := ⟨cantorHaar,inferInstance⟩
def cantorFinite : FiniteMeasure Cantor := ⟨cantorHaar,inferInstance⟩

def finitePermutationScores (b : Cantor→Cantor→ℝ) : Set ℝ :=
  range (fun φ : FiniteClopenTranslation=>∫ x,b x (φ x) ∂cantorHaar)

def translation_mkScore (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar) (s : Cantor) (x : Cantor) : ℝ :=
  max 0 (min 1 ((m s).mk _ x))

theorem translation_mkScore_measurable (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar) (s : Cantor) :
    Measurable (translation_mkScore b m s) :=
  measurable_const.max (measurable_const.min (m s).measurable_mk)

theorem translation_mkScore_bounds (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar) (s x : Cantor) :
    0≤translation_mkScore b m s x ∧ translation_mkScore b m s x≤1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem translation_mkScore_ae (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar)
    (hb : ∀ x y,0≤b x y ∧ b x y≤1) (s : Cantor) :
    translation_mkScore b m s=ᵐ[cantorHaar] fun x=>b x (shift s x) := by
  filter_upwards [(m s).ae_eq_mk] with x hx
  simp only [translation_mkScore,←hx,min_eq_right (hb x (shift s x)).2,max_eq_right (hb x (shift s x)).1]

def finiteWindowScore (F : Finset Cantor) (q : Cantor→Cantor→ℝ) (z : Cantor×Cantor) : ℝ := by
  classical
  exact if xorDifference z∈F then q (xorDifference z) z.1 else 0

theorem finiteWindowScore_measurable (F : Finset Cantor) (q : Cantor→Cantor→ℝ)
    (m : ∀ s,Measurable (q s)) : Measurable (finiteWindowScore F q) := by
  classical
  have eq (z : Cantor×Cantor) : finiteWindowScore F q z=
      ∑ s∈F,({z : Cantor×Cantor | xorDifference z=s} : Set (Cantor×Cantor)).indicator
        (fun z=>q s z.1) z := by
    by_cases h : xorDifference z∈F
    · rw [finiteWindowScore,ite_eq_left h,Finset.sum_eq_single_of_mem (xorDifference z) h]
      · simp
      · intro s hs hn
        exact indicator_of_notMem (show z∉{p : Cantor×Cantor | xorDifference p=s} from fun e=>hn e.symm) _
    · rw [finiteWindowScore,ite_eq_right h,Finset.sum_eq_zero]
      intro s hs
      exact indicator_of_notMem (show z∉{p : Cantor×Cantor | xorDifference p=s} from fun e=>h (e.symm ▸ hs)) _
  rw [show finiteWindowScore F q=(fun z=>_) from funext eq]
  exact Finset.measurable_sum _ fun s _=>(m s).comp measurable_fst |>.indicator
    (measurable_xorDifference (measurableSet_singleton s))

theorem finiteWindowScore_bounds (F : Finset Cantor) (q : Cantor→Cantor→ℝ)
    (b : ∀ s x,0≤q s x ∧ q s x≤1) (z : Cantor×Cantor) :
    0≤finiteWindowScore F q z ∧ finiteWindowScore F q z≤1 := by
  unfold finiteWindowScore
  split <;> simp_all

theorem finiteWindowScore_on_shift (F : Finset Cantor) {s : Cantor} (h : s∈F)
    (q : Cantor→Cantor→ℝ) (x : Cantor) : finiteWindowScore F q (x,shift s x)=q s x := by
  have e : xorDifference (x,shift s x)=s := xorDifference_replayShift (s,x)
  simp only [finiteWindowScore,e,h,ite_true]

theorem clipped_majorants_of_bounded_window
    (c : Cantor×Cantor→ℝ) (mc : Measurable c) (bc : ∀ z,0≤c z ∧ c z≤1)
    (v ε : ℝ) (he : 0<ε)
    (cap : ∀ p : CompactQuotaLaw cantorProb cantorProb,∫ z,c z ∂p.measure≤v) :
    ∃ (f g : Cantor→ℝ),Measurable f ∧ Measurable g ∧
      (∀ x,0≤f x ∧ f x≤1) ∧ (∀ x,0≤g x ∧ g x≤1) ∧
      (∀ x y,c (x,y)≤f x+g y) ∧
      (∫ x,f x ∂cantorHaar)+(∫ y,g y ∂cantorHaar)≤v+ε := by
  obtain ⟨u,hu,hl⟩ := compact_bounded_borel_marginal_majorant_dual cantorProb cantorProb c mc 1
    (fun z=>by rw [abs_of_nonneg (bc z).1]; exact (bc z).2)
  have uv : u≤v := hu.2 (by rintro _ ⟨p,rfl⟩; exact cap p)
  have H : ∃ r∈realMarginalMajorantCosts cantorProb cantorProb c,r≤v+ε := by
    by_contra! h
    have bad := hl.2 (fun r hr=>(h r hr).le)
    linarith
  obtain ⟨r,⟨f,g,mf,mg,fi,gi,hc,eq⟩,hr⟩ := H
  have fi' : Integrable f cantorHaar := fi
  have gi' : Integrable g cantorHaar := gi
  let w : Cantor := fun _=>false
  have bF : BddBelow (range f) := ⟨-g w,by
    rintro _ ⟨x,rfl⟩
    linarith [hc x w,(bc (x,w)).1]⟩
  let l := sInf (range f)
  let F (x : Cantor) := min 1 (f x-l)
  let G (y : Cantor) := min 1 (g y+l)
  have pf (x : Cantor) : 0≤f x-l := sub_nonneg.mpr (csInf_le bF (mem_range_self _))
  have pg (y : Cantor) : 0≤g y+l := by
    have l0 : -g y≤l := le_csInf (range_nonempty _) (by
      rintro _ ⟨x,rfl⟩
      linarith [hc x y,(bc (x,y)).1])
    linarith
  have mF : Measurable F := measurable_const.min (mf.sub measurable_const)
  have mG : Measurable G := measurable_const.min (mg.add measurable_const)
  have bFn (x : Cantor) : 0≤F x ∧ F x≤1 := ⟨le_min (by norm_num) (pf x),min_le_left _ _⟩
  have bGn (x : Cantor) : 0≤G x ∧ G x≤1 := ⟨le_min (by norm_num) (pg x),min_le_left _ _⟩
  refine ⟨F,G,mF,mG,bFn,bGn,?_,?_⟩
  · intro x y
    have a := hc x y
    have bb := (bc (x,y)).2
    dsimp [F,G]
    rcases le_total (f x-l) 1 with e|e <;> rcases le_total (g y+l) 1 with d|d
    · rw [min_eq_right e,min_eq_right d]; linarith
    · rw [min_eq_right e,min_eq_left d]; linarith [pf x]
    · rw [min_eq_left e,min_eq_right d]; linarith [pg y]
    · rw [min_eq_left e,min_eq_left d]; linarith
  · have b1 := integral_mono (integrable_unitBound cantorHaar mF.aemeasurable bFn)
      (fi'.sub (integrable_const l)) (fun x=>min_le_right 1 (f x-l))
    have b2 := integral_mono (integrable_unitBound cantorHaar mG.aemeasurable bGn)
      (gi'.add (integrable_const l)) (fun x=>min_le_right 1 (g x+l))
    rw [integral_sub' fi' (integrable_const l),integral_const,probReal_univ,one_smul] at b1
    rw [integral_add' gi' (integrable_const l),integral_const,probReal_univ,one_smul] at b2
    change (∫ x,f x ∂cantorHaar)+(∫ y,g y ∂cantorHaar)=r at eq
    linarith

theorem every_section_cover_bounds_each_permutation
    (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar)
    (hb : ∀ x y,0≤b x y ∧ b x y≤1)
    {f g : Cantor→ℝ} (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ x,0≤f x ∧ f x≤1) (bg : ∀ x,0≤g x ∧ g x≤1)
    (cov : ∀ s,∀ᵐ x ∂cantorHaar,b x (shift s x)≤f x+g (shift s x))
    (φ : FiniteClopenTranslation) :
    (∫ x,b x (φ x) ∂cantorHaar)≤(∫ x,f x ∂cantorHaar)+(∫ y,g y ∂cantorHaar) := by
  let J := {s : Cantor // s∈φ.shifts}
  have hc : ∀ᵐ x ∂cantorHaar,∀ j : J,b x (shift j.val x)≤f x+g (shift j.val x) :=
    ae_all_iff.2 fun j=>cov j.val
  have hp : ∀ᵐ x ∂cantorHaar,b x (φ x)≤f x+g (φ x) := by
    filter_upwards [hc] with x hx
    obtain ⟨s,hs,eq⟩ := φ.law x
    rw [eq]
    exact hx ⟨s,hs⟩
  have ig : Integrable (fun x=>g (φ x)) cantorHaar :=
    integrable_unitBound _ (mg.comp φ.map.continuous_toFun.measurable).aemeasurable (fun x=>bg (φ x))
  have iF := integrable_unitBound cantorHaar mf.aemeasurable bf
  have h := integral_mono_ae
    (integrable_unitBound cantorHaar (finite_translation_graph_aeMeasurable φ b m) (fun x=>hb x (φ x)))
    (iF.add ig) hp
  rw [integral_add' iF ig,
    show (∫ x,g (φ x) ∂cantorHaar)=(∫ x,g x ∂cantorHaar) from
      (preserves_fair_of_finiteClopenTranslation φ).integral_comp
        (φ.map.toMeasurableEquiv.measurableEmbedding) g] at h
  exact h

#print axioms clipped_majorants_of_bounded_window
#print axioms every_section_cover_bounds_each_permutation
end
end InvariantsUniversality.Transport.FinitePermutation

@[expose] public section
open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
noncomputable section

abbrev Word (n : ℕ) := Fin n→Bool

def wordCell {n : ℕ} (w : Word n) : Set Cantor := tapePrefix n ⁻¹' {w}

theorem wordCell_measurable {n : ℕ} (w : Word n) : MeasurableSet (wordCell w) :=
  measurable_tapePrefix_perm n (measurableSet_singleton w)

theorem wordCell_disjoint (n : ℕ) : Pairwise (Disjoint on (@wordCell n)) := by
  intro a b h
  exact disjoint_left.2 fun x ha hb=>h (ha.symm.trans hb)

def shiftFillingPrefix {n : ℕ} (a b : Word n) : Cantor :=
  fun k=>if h : k<n then Bool.xor (a ⟨k,h⟩) (b ⟨k,h⟩) else false

theorem shiftFillingPrefix_fits {n : ℕ} (a b : Word n) :
    shift (tapePrefix n (shiftFillingPrefix a b)) a=b := by
  funext k
  simp only [tapePrefix,shiftFillingPrefix,shift,dite_eq_left k.isLt]
  cases a k <;> cases b k <;> rfl

theorem shiftWord_involutive {n : ℕ} (s : Word n) : Involutive (shift s) := by
  intro a
  funext k
  simp only [shift]
  cases s k <;> cases a k <;> rfl

theorem equal_wordCell_mass {n : ℕ} (a b : Word n) :
    cantorHaar.real (wordCell a)=cantorHaar.real (wordCell b) := by
  let s := shiftFillingPrefix a b
  have e : shift s ⁻¹' wordCell b=wordCell a := by
    ext x
    have H : shift (tapePrefix n s) a=b := shiftFillingPrefix_fits a b
    simp only [wordCell,mem_preimage,mem_singleton_iff,tapePrefix_shift,←H]
    exact (shiftWord_involutive (tapePrefix n s)).injective.eq_iff
  exact congrArg ENNReal.toReal (by
    rw [← e,(shift_preserves_fair s).measure_preimage (wordCell_measurable b).nullMeasurableSet])

def wordCellMass (n : ℕ) : ℝ := cantorHaar.real (wordCell (fun _ : Fin n=>false))

theorem wordCell_total (n : ℕ) : (⋃ w : Word n,wordCell w)=univ := by
  ext x
  exact ⟨fun _=>mem_univ _,fun _=>mem_iUnion.2 ⟨tapePrefix n x,rfl⟩⟩

theorem wordCellMass_pos (n : ℕ) : 0<wordCellMass n := by
  have h := measureReal_iUnion_fintype (μ:=cantorHaar) (wordCell_disjoint n) wordCell_measurable
  rw [wordCell_total,probReal_univ] at h
  have eq (w : Word n) : cantorHaar.real (wordCell w)=wordCellMass n := equal_wordCell_mass _ _
  simp_rw [eq] at h
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  by_contra! hh
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(Fintype.card (Word n):ℝ)) hh]

def wordPair (n : ℕ) (z : Cantor×Cantor) : Word n×Word n :=
  (tapePrefix n z.1,tapePrefix n z.2)

theorem measurable_wordPair (n : ℕ) : Measurable (wordPair n) :=
  ((measurable_tapePrefix_perm n).comp measurable_fst).prodMk
    ((measurable_tapePrefix_perm n).comp measurable_snd)

def wordMatrix (n : ℕ) (p : CompactQuotaLaw cantorProb cantorProb) (a b : Word n) : ℝ :=
  p.measure.real (wordPair n ⁻¹' {(a,b)}) / wordCellMass n

theorem wordMatrix_nonneg (n : ℕ) (p : CompactQuotaLaw cantorProb cantorProb) (a b : Word n) :
    0≤wordMatrix n p a b :=
  div_nonneg ENNReal.toReal_nonneg (wordCellMass_pos n).le

theorem wordMatrix_row (n : ℕ) (p : CompactQuotaLaw cantorProb cantorProb) (a : Word n) :
    ∑ b,wordMatrix n p a b=1 := by
  let E (b : Word n) := wordPair n ⁻¹' {(a,b)}
  have me (b : Word n) : MeasurableSet (E b) := measurable_wordPair n (measurableSet_singleton _)
  have dj : Pairwise (Disjoint on E) := by
    intro b c h
    exact disjoint_left.2 fun x hx hy=>h (congrArg Prod.snd (hx.symm.trans hy))
  have ue : (⋃ b,E b)=Prod.fst ⁻¹' wordCell a := by
    ext x
    simp only [mem_iUnion,E,wordPair,wordCell,mem_preimage,mem_singleton_iff,Prod.mk.injEq]
    exact ⟨fun ⟨_,h,_⟩=>h,fun h=>⟨_,h,rfl⟩⟩
  have ms := measureReal_iUnion_fintype (μ:=p.measure) dj me
  have em : p.measure.real (Prod.fst ⁻¹' wordCell a)=
      (p.measure.map Prod.fst).real (wordCell a) := by
    simp only [Measure.real,Measure.map_apply measurable_fst (wordCell_measurable a)]
  rw [ue,em,compactQuotaLaw_map_fst] at ms
  change cantorHaar.real (wordCell a)=_ at ms
  rw [show cantorHaar.real (wordCell a)=wordCellMass n from equal_wordCell_mass _ _] at ms
  unfold wordMatrix
  rw [← Finset.sum_div]
  change (∑ z, p.measure.real (E z))/wordCellMass n = 1
  rw [← ms,div_self (wordCellMass_pos n).ne']

theorem wordMatrix_col (n : ℕ) (p : CompactQuotaLaw cantorProb cantorProb) (b : Word n) :
    ∑ a,wordMatrix n p a b=1 := by
  let E (a : Word n) := wordPair n ⁻¹' {(a,b)}
  have me (a : Word n) : MeasurableSet (E a) := measurable_wordPair n (measurableSet_singleton _)
  have dj : Pairwise (Disjoint on E) := by
    intro a c h
    exact disjoint_left.2 fun x hx hy=>h (congrArg Prod.fst (hx.symm.trans hy))
  have ue : (⋃ a,E a)=Prod.snd ⁻¹' wordCell b := by
    ext x
    simp only [mem_iUnion,E,wordPair,wordCell,mem_preimage,mem_singleton_iff,Prod.mk.injEq]
    exact ⟨fun ⟨_,_,h⟩=>h,fun h=>⟨_,rfl,h⟩⟩
  have ms := measureReal_iUnion_fintype (μ:=p.measure) dj me
  have em : p.measure.real (Prod.snd ⁻¹' wordCell b)=
      (p.measure.map Prod.snd).real (wordCell b) := by
    simp only [Measure.real,Measure.map_apply measurable_snd (wordCell_measurable b)]
  rw [ue,em,compactQuotaLaw_map_snd] at ms
  change cantorHaar.real (wordCell b)=_ at ms
  rw [show cantorHaar.real (wordCell b)=wordCellMass n from equal_wordCell_mass _ _] at ms
  unfold wordMatrix
  rw [← Finset.sum_div]
  change (∑ z, p.measure.real (E z))/wordCellMass n = 1
  rw [← ms,div_self (wordCellMass_pos n).ne']

#print axioms wordMatrix_row
#print axioms wordMatrix_col
end
end InvariantsUniversality.Transport.FinitePermutation

@[expose] public section
open Set Filter Function MeasureTheory Matrix Topology
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
noncomputable section

def FiniteAssignmentStatement : Prop :=
  ∀ (J : Type) [Fintype J] (M c : J→J→ℝ),
    (∀ i j,0≤M i j) → (∀ i,∑ j,M i j=1) → (∀ j,∑ i,M i j=1) →
    ∃ σ : Equiv.Perm J,∑ i,∑ j,M i j*c i j≤∑ i,c i (σ i)

theorem assignment_dominates_stochastic {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℝ) (hM : M∈doublyStochastic ℝ J) (c : J→J→ℝ) :
    ∃ σ : Equiv.Perm J,∑ i,∑ j,M i j*c i j≤∑ i,c i (σ i) := by
  classical
  obtain ⟨w,hw,h1,hM'⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  let V (σ : Equiv.Perm J) : ℝ := ∑ i,c i (σ i)
  obtain ⟨σ,_,hσ⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
  refine ⟨σ,?_⟩
  have hp (τ : Equiv.Perm J) :
      (∑ i,∑ j,τ.permMatrix ℝ i j*c i j)=V τ := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,ite_mul]
  calc
    _ = ∑ τ,w τ * V τ := by
      rw [← hM']
      simp_rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
      calc
        _ = ∑ i,∑ τ,∑ j,w τ*(τ.permMatrix ℝ i j*c i j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro τ _
          simp_rw [← hp τ,Finset.mul_sum]
    _ ≤ ∑ τ,w τ * V σ := Finset.sum_le_sum fun τ _=>
      mul_le_mul_of_nonneg_left (hσ τ (Finset.mem_univ _)) (hw τ)
    _ = _ := by rw [← Finset.sum_mul,h1,one_mul]


theorem stock_finite_assignment : FiniteAssignmentStatement := by
  classical
  intro J _ M c hn hr hc
  exact assignment_dominates_stochastic M (mem_doublyStochastic_iff_sum.2 ⟨hn,hr,hc⟩) c

def prefixChoice (F : Finset Cantor) {n : ℕ} (a b : Word n) : Cantor := by
  classical
  exact if h : ∃ s∈F, shift (tapePrefix n s) a=b then h.choose else shiftFillingPrefix a b

theorem prefixChoice_fits (F : Finset Cantor) {n : ℕ} (a b : Word n) :
    shift (tapePrefix n (prefixChoice F a b)) a=b := by
  unfold prefixChoice
  split
  · exact ‹∃ s∈F,shift (tapePrefix n s) a=b›.choose_spec.2
  · exact shiftFillingPrefix_fits a b

theorem prefixChoice_eq (F : Finset Cantor) {n : ℕ}
    (inj : Set.InjOn (tapePrefix n) (F : Set Cantor)) (a b : Word n)
    {s : Cantor} (hs : s∈F) (he : shift (tapePrefix n s) a=b) :
    prefixChoice F a b=s := by
  have h := (show ∃ t∈F, shift (tapePrefix n t) a=b from ⟨s,hs,he⟩)
  rw [prefixChoice,dite_eq_left h]
  apply inj h.choose_spec.1 hs
  have e := h.choose_spec.2.trans he.symm
  funext k
  have ek := congrFun e k
  simpa [shift] using ek

def windowWordScore (F : Finset Cantor) {n : ℕ} (r : Cantor→Word n→ℝ) (a b : Word n) : ℝ := by
  classical
  exact if prefixChoice F a b∈F then r (prefixChoice F a b) a else 0

theorem windowWordScore_nonneg (F : Finset Cantor) {n : ℕ} (r : Cantor→Word n→ℝ)
    (hr : ∀ s a,0≤r s a) (a b : Word n) : 0≤windowWordScore F r a b := by
  unfold windowWordScore
  split
  · exact hr _ _
  · exact le_rfl

theorem xorDifference_on_prefix (n : ℕ) (z : Cantor×Cantor) :
    tapePrefix n z.2=shift (tapePrefix n (xorDifference z)) (tapePrefix n z.1) := by
  funext k
  simp only [xorDifference,tapePrefix,shift]
  cases z.1 k.val <;> cases z.2 k.val <;> rfl

theorem finiteWindow_prefix_pointwise (F : Finset Cantor) {n : ℕ} (r : Cantor→Word n→ℝ)
    (inj : Set.InjOn (tapePrefix n) (F : Set Cantor)) (hr : ∀ s a,0≤r s a)
    (z : Cantor×Cantor) :
    finiteWindowScore F (fun s x=>r s (tapePrefix n x)) z≤
      windowWordScore F r (tapePrefix n z.1) (tapePrefix n z.2) := by
  classical
  by_cases h : xorDifference z∈F
  · have eq := prefixChoice_eq F inj (tapePrefix n z.1) (tapePrefix n z.2) h
      (xorDifference_on_prefix n z).symm
    simp only [finiteWindowScore,windowWordScore,eq,h,ite_true,le_refl]
  · simp only [finiteWindowScore,h,ite_false]
    exact windowWordScore_nonneg F r hr _ _

theorem physical_prefix_improves_window (assign : FiniteAssignmentStatement) (F : Finset Cantor) (n : ℕ) (r : Cantor→Word n→ℝ)
    (inj : Set.InjOn (tapePrefix n) (F : Set Cantor)) (hr : ∀ s a,0≤r s a ∧ r s a≤1)
    (p : CompactQuotaLaw cantorProb cantorProb) :
    ∃ φ : FiniteClopenTranslation,
      (∫ z,finiteWindowScore F (fun s x=>r s (tapePrefix n x)) z ∂p.measure)≤
        ∫ x,finiteWindowScore F (fun s y=>r s (tapePrefix n y)) (x,φ x) ∂cantorHaar := by
  classical
  let M := wordMatrix n p
  let w := windowWordScore F r
  obtain ⟨σ,hσ⟩ := assign (Word n) M w
    (wordMatrix_nonneg n p) (wordMatrix_row n p) (wordMatrix_col n p)
  obtain ⟨φ,hφ⟩ := physical_prefix_permutation n σ (fun a=>prefixChoice F a (σ a))
    (fun a=>prefixChoice_fits F a (σ a))
  let c : Cantor×Cantor→ℝ := finiteWindowScore F (fun s y=>r s (tapePrefix n y))
  have mc : Measurable c := finiteWindowScore_measurable F _ (fun s=>
    (measurable_of_countable (r s)).comp (measurable_tapePrefix_perm n))
  have bc : ∀ z,0≤c z ∧ c z≤1 := finiteWindowScore_bounds F _ (fun s x=>hr s (tapePrefix n x))
  have bw (a b : Word n) : 0≤w a b ∧ w a b≤1 := by
    unfold w windowWordScore
    split
    · exact hr _ _
    · exact ⟨le_rfl,zero_le_one⟩
  let d (a : Word n×Word n) := w a.1 a.2
  have md : Measurable d := measurable_of_countable _
  have dI : Integrable d (p.measure.map (wordPair n)) :=
    integrable_unitBound _ md.aemeasurable (fun z=>bw z.1 z.2)
  have comp : ∫ z,d (wordPair n z) ∂p.measure=
      wordCellMass n*(∑ a,∑ b,M a b*w a b) := by
    rw [← integral_map (measurable_wordPair n).aemeasurable dI.aestronglyMeasurable,
      integral_fintype dI,Fintype.sum_prod_type]
    simp only [smul_eq_mul,Finset.mul_sum,d,M,wordMatrix,Measure.real,
      Measure.map_apply (measurable_wordPair n) (measurableSet_singleton _)]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    field_simp [(wordCellMass_pos n).ne']
  have hφ' (x : Cantor) : c (x,φ x)=w (tapePrefix n x) (σ (tapePrefix n x)) := by
    have eq : xorDifference (x,φ x)=prefixChoice F (tapePrefix n x) (σ (tapePrefix n x)) := by
      rw [hφ]
      exact xorDifference_replayShift (_,x)
    simp only [c,w,finiteWindowScore,windowWordScore,eq]
  have hcφ : ∫ x,c (x,φ x) ∂cantorHaar=wordCellMass n*∑ a,w a (σ a) := by
    have mi : Measurable (fun a=>w a (σ a)) := measurable_of_countable _
    have ii := integrable_unitBound (cantorHaar.map (tapePrefix n)) mi.aemeasurable (fun a=>bw a (σ a))
    rw [integral_congr_ae (Eventually.of_forall hφ'),
      ← integral_map (measurable_tapePrefix_perm n).aemeasurable ii.aestronglyMeasurable,
      integral_fintype ii,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have ea : (cantorHaar.map (tapePrefix n)).real {a}=wordCellMass n := by
      rw [Measure.real,Measure.map_apply (measurable_tapePrefix_perm n) (measurableSet_singleton a)]
      exact equal_wordCell_mass a _
    rw [ea,smul_eq_mul]
  refine ⟨φ,?_⟩
  change (∫ z,c z ∂p.measure)≤∫ x,c (x,φ x) ∂cantorHaar
  rw [hcφ,← show wordCellMass n * ∑ a,w a (σ a)=_ from rfl]
  have weak : (∫ z,c z ∂p.measure)≤∫ z,d (wordPair n z) ∂p.measure :=
    integral_mono (integrable_unitBound _ mc.aemeasurable bc)
      (integrable_unitBound _ (md.comp (measurable_wordPair n)).aemeasurable (fun z=>bw _ _))
      (finiteWindow_prefix_pointwise F r inj (fun s a=>(hr s a).1))
  rw [comp] at weak
  exact weak.trans (mul_le_mul_of_nonneg_left hσ (wordCellMass_pos n).le)

#print axioms physical_prefix_improves_window
end
end InvariantsUniversality.Transport.FinitePermutation

@[expose] public section
open Set Filter Function MeasureTheory Matrix Topology ProbabilityTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.EntropyEnvelope
noncomputable section

/-- Uniform error against every law with the prescribed first marginal,
also for all physical permutation laws. -/
theorem finiteWindow_integral_difference (F : Finset Cantor) (a b : Cantor→Cantor→ℝ)
    (ma : ∀ s,Measurable (a s)) (mb : ∀ s,Measurable (b s))
    (ba : ∀ s x,0≤a s x ∧ a s x≤1) (bb : ∀ s x,0≤b s x ∧ b s x≤1)
    (μ : Measure (Cantor×Cantor)) [IsProbabilityMeasure μ] (fst : μ.map Prod.fst=cantorHaar) :
    |(∫ z,finiteWindowScore F a z ∂μ)-(∫ z,finiteWindowScore F b z ∂μ)|≤
      ∑ s∈F,∫ x,|a s x-b s x| ∂cantorHaar := by
  classical
  let u := finiteWindowScore F a
  let v := finiteWindowScore F b
  have ui := integrable_unitBound μ (finiteWindowScore_measurable F a ma).aemeasurable
    (finiteWindowScore_bounds F a ba)
  have vi := integrable_unitBound μ (finiteWindowScore_measurable F b mb).aemeasurable
    (finiteWindowScore_bounds F b bb)
  let t (s : Cantor) (x : Cantor) := |a s x-b s x|
  have mt (s : Cantor) : Measurable (t s) := continuous_abs.measurable.comp ((ma s).sub (mb s))
  have bt (s x : Cantor) : 0≤t s x ∧ t s x≤1 :=
    ⟨abs_nonneg _,abs_le.2 ⟨by linarith [(ba s x).1,(bb s x).2],by linarith [(ba s x).2,(bb s x).1]⟩⟩
  have ti (s : Cantor) : Integrable (fun z : Cantor×Cantor=>t s z.1) μ :=
    integrable_unitBound μ ((mt s).comp measurable_fst).aemeasurable (fun z=>bt s z.1)
  have hp (z : Cantor×Cantor) : |u z-v z|≤∑ s∈F,t s z.1 := by
    by_cases hs : xorDifference z∈F
    · simp only [u,v,finiteWindowScore,hs,ite_true]
      exact Finset.single_le_sum (fun s _=>(bt s z.1).1) hs
    · simp only [u,v,finiteWindowScore,hs,ite_false,sub_self,abs_zero]
      exact Finset.sum_nonneg fun s _=>(bt s z.1).1
  calc
    _ = |∫ z,u z-v z ∂μ| := by rw [integral_sub ui vi]
    _ ≤ ∫ z,|u z-v z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z,∑ s∈F,t s z.1 ∂μ := integral_mono ((ui.sub vi).abs)
      (integrable_finsetSum _ fun s _=>ti s) hp
    _ = _ := by
      rw [integral_finsetSum F (fun s _=>ti s)]
      apply Finset.sum_congr rfl
      intro s _
      rw [← integral_map measurable_fst.aemeasurable
        (integrable_unitBound (μ.map Prod.fst) (mt s).aemeasurable (bt s)).aestronglyMeasurable, fst]

theorem finiteWindow_le_actual (F : Finset Cantor) (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar) (hb : ∀ x y,0≤b x y ∧ b x y≤1)
    (φ : FiniteClopenTranslation) :
    (∫ x,finiteWindowScore F (translation_mkScore b m) (x,φ x) ∂cantorHaar)≤
      ∫ x,b x (φ x) ∂cantorHaar := by
  let J := {s : Cantor // s∈φ.shifts}
  have he : ∀ᵐ x ∂cantorHaar,∀ j : J,translation_mkScore b m j.val x=b x (shift j.val x) :=
    ae_all_iff.2 fun j=>translation_mkScore_ae b m hb j.val
  have hh : ∀ᵐ x ∂cantorHaar,finiteWindowScore F (translation_mkScore b m) (x,φ x)≤b x (φ x) := by
    filter_upwards [he] with x hx
    obtain ⟨s,hs,eq⟩ := φ.law x
    have es : xorDifference (x,φ x)=s := eq ▸ xorDifference_replayShift (s,x)
    rw [finiteWindowScore,es]
    split
    · rw [eq,hx ⟨s,hs⟩]
    · exact (hb _ _).1
  exact integral_mono_ae
    (integrable_unitBound cantorHaar ((finiteWindowScore_measurable F _ (translation_mkScore_measurable b m)).comp
      (measurable_id.prodMk φ.map.continuous_toFun.measurable)).aemeasurable
      (fun z=>finiteWindowScore_bounds F _ (translation_mkScore_bounds b m) (z,φ z)))
    (integrable_unitBound cantorHaar (finite_translation_graph_aeMeasurable φ b m) (fun x=>hb x (φ x))) hh

theorem finiteWindow_near_physical_permutation (assign : FiniteAssignmentStatement) (F : Finset Cantor) (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar)
    (hb : ∀ x y,0≤b x y ∧ b x y≤1)
    (p : CompactQuotaLaw cantorProb cantorProb) (ε : ℝ) (he : 0<ε) :
    ∃ φ : FiniteClopenTranslation,
      (∫ z,finiteWindowScore F (translation_mkScore b m) z ∂p.measure)≤
        (∫ x,b x (φ x) ∂cantorHaar)+ε := by
  classical
  let q := translation_mkScore b m
  let r (n : ℕ) (s : Cantor) (a : Word n) := finiteCellAverage cantorHaar (tapePrefix n) (q s) a
  have hr (n : ℕ) (s : Cantor) (a : Word n) : 0≤r n s a ∧ r n s a≤1 :=
    finiteCellAverage_bound cantorHaar (tapePrefix n) (q s) 1 zero_le_one (translation_mkScore_bounds b m s) a
  let t (n : ℕ) := ∑ s∈F,∫ x,|q s x-r n s (tapePrefix n x)| ∂cantorHaar
  have ht : Tendsto t atTop (𝓝 0) := by
    have hi (s : Cantor) : Tendsto (fun n=>∫ x,|q s x-r n s (tapePrefix n x)| ∂cantorHaar)
        atTop (𝓝 0) := tapePrefix_avg_L1 (q s) (translation_mkScore_measurable b m s) (translation_mkScore_bounds b m s)
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum F (fun s _=>hi s))
  obtain ⟨N,hN⟩ := finite_distinguished_prefix F
  obtain ⟨n,hn,te⟩ := ((eventually_ge_atTop N).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity)))).exists
  obtain ⟨φ,hφ⟩ := physical_prefix_improves_window assign F n (r n) (hN n hn) (hr n) p
  let w := finiteWindowScore F q
  let v := finiteWindowScore F (fun s x=>r n s (tapePrefix n x))
  let h (x : Cantor) := (x,φ x)
  have mh : Measurable h := measurable_id.prodMk φ.map.continuous_toFun.measurable
  have hh : (cantorHaar.map h).map Prod.fst=cantorHaar := by
    rw [Measure.map_map measurable_fst mh]
    exact Measure.map_id
  have ar (s : Cantor) : Measurable (fun x=>r n s (tapePrefix n x)) :=
    (measurable_of_countable (r n s)).comp (measurable_tapePrefix_perm n)
  have q1 := finiteWindow_integral_difference F q (fun s x=>r n s (tapePrefix n x))
    (translation_mkScore_measurable b m) ar (translation_mkScore_bounds b m)
    (fun s x=>hr n s (tapePrefix n x)) p.measure (compactQuotaLaw_map_fst p)
  have q2 := finiteWindow_integral_difference F q (fun s x=>r n s (tapePrefix n x))
    (translation_mkScore_measurable b m) ar (translation_mkScore_bounds b m)
    (fun s x=>hr n s (tapePrefix n x)) (cantorHaar.map h) hh
  have mw : Measurable w := finiteWindowScore_measurable F q (translation_mkScore_measurable b m)
  have mv : Measurable v := finiteWindowScore_measurable F _ ar
  change |(∫ z,w z ∂p.measure)-(∫ z,v z ∂p.measure)|≤t n at q1
  change |(∫ z,w z ∂cantorHaar.map h)-(∫ z,v z ∂cantorHaar.map h)|≤t n at q2
  rw [integral_map mh.aemeasurable mw.aestronglyMeasurable,integral_map mh.aemeasurable mv.aestronglyMeasurable] at q2
  have k1 := (abs_le.1 q1).2
  have k2 := (abs_le.1 q2).1
  have k3 := finiteWindow_le_actual F b m hb φ
  refine ⟨φ,?_⟩
  change (∫ z,w z ∂p.measure)≤(∫ x,b x (φ x) ∂cantorHaar)+ε
  change (∫ z,v z ∂p.measure) ≤ ∫ x,v (h x) ∂cantorHaar at hφ
  change (∫ x,w (h x) ∂cantorHaar)≤_ at k3
  linarith

#print axioms finiteWindow_near_physical_permutation
end
end InvariantsUniversality.Transport.FinitePermutation

@[expose] public section
open Set Filter Function MeasureTheory Matrix Topology ProbabilityTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
noncomputable section

def translationPriceCosts (W : ℝ) (b : Cantor→Cantor→ℝ) : Set ℝ :=
  {v | ∃ (f g : Cantor→ℝ),Measurable f ∧ Measurable g ∧
    (∀ x,0≤f x ∧ f x≤W) ∧ (∀ x,0≤g x ∧ g x≤W) ∧
    (∀ s,∀ᵐ x ∂cantorHaar,b x (shift s x)≤f x+g (shift s x)) ∧
    (∫ x,f x ∂cantorHaar)+(∫ y,g y ∂cantorHaar)=v}

theorem unit_testing_by_finite_permutations (assign : FiniteAssignmentStatement) (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar)
    (hb : ∀ x y,0≤b x y ∧ b x y≤1) :
    ∃ v : ℝ,IsLUB (finitePermutationScores b) v ∧ IsLeast (translationPriceCosts 1 b) v := by
  have hd : (finitePermutationScores b).Nonempty := ⟨_,mem_range_self finiteClopenIdentity⟩
  have bd : BddAbove (finitePermutationScores b) := by
    refine ⟨1,?_⟩
    rintro _ ⟨φ,rfl⟩
    have e := integral_mono
      (integrable_unitBound cantorHaar (finite_translation_graph_aeMeasurable φ b m) (fun x=>hb x (φ x)))
      (integrable_const (1:ℝ)) (fun x=>(hb x (φ x)).2)
    rwa [integral_const,probReal_univ,one_smul] at e
  let v := sSup (finitePermutationScores b)
  have hv : IsLUB (finitePermutationScores b) v := isLUB_csSup hd bd
  have fin (F : Finset Cantor) (ε : ℝ) (he : 0<ε) :
      ∃ (f g : Cantor→ℝ),Measurable f ∧ Measurable g ∧
        (∀ x,0≤f x ∧ f x≤1) ∧ (∀ x,0≤g x ∧ g x≤1) ∧
        (∀ i∈F,∀ᵐ x ∂cantorHaar,b x (shift i x)≤f x+g (shift i x)) ∧
        (∫ x,f x ∂cantorHaar)+(∫ x,g x ∂cantorHaar)≤v+ε := by
    let c := finiteWindowScore F (translation_mkScore b m)
    have cp (p : CompactQuotaLaw cantorProb cantorProb) : (∫ z,c z ∂p.measure)≤v := by
      apply le_of_forall_pos_le_add
      intro e ep
      obtain ⟨φ,hφ⟩ := finiteWindow_near_physical_permutation assign F b m hb p e ep
      exact hφ.trans (add_le_add_left (hv.1 (mem_range_self φ)) e)
    obtain ⟨f,g,mf,mg,bf,bg,cov,cst⟩ := clipped_majorants_of_bounded_window c
      (finiteWindowScore_measurable F _ (translation_mkScore_measurable b m))
      (finiteWindowScore_bounds F _ (translation_mkScore_bounds b m)) v ε he cp
    refine ⟨f,g,mf,mg,bf,bg,?_ ,cst⟩
    intro s hs
    filter_upwards [translation_mkScore_ae b m hb s] with x hx
    have a := cov x (shift s x)
    change finiteWindowScore F (translation_mkScore b m) (x,shift s x)≤_ at a
    rw [finiteWindowScore_on_shift F hs,hx] at a
    exact a
  obtain ⟨f,g,mf,mg,bf,bg,cov,cv⟩ := all_graph_prices_of_finite cantorFinite
    shiftMeasurableEquiv shift_preserves_fair (fun s x=>b x (shift s x)) m (fun s x=>hb x (shift s x)) v fin
  have aux (f g : Cantor→ℝ) (mf : Measurable f) (mg : Measurable g)
      (bf : ∀ x,0≤f x ∧ f x≤1) (bg : ∀ x,0≤g x ∧ g x≤1)
      (cov : ∀ s,∀ᵐ x ∂cantorHaar,b x (shift s x)≤f x+g (shift s x)) :
      v≤(∫ x,f x ∂cantorHaar)+(∫ y,g y ∂cantorHaar) :=
    hv.2 (by rintro _ ⟨φ,rfl⟩; exact every_section_cover_bounds_each_permutation b m hb mf mg bf bg cov φ)
  refine ⟨v,hv,⟨⟨f,g,mf,mg,bf,bg,cov,le_antisymm cv (aux f g mf mg bf bg cov)⟩,?_⟩⟩
  rintro e ⟨F,G,mF,mG,bF,bG,cg,rfl⟩
  exact aux F G mF mG bF bG cg

/-- The literal 7.5.1 endpoint: the payoff need not be jointly Borel.
All price bounds are pointwise; coverage is Haar-a.e. on each translation
separately, and the common dual minimum is attained by Borel prices. -/
theorem testing_by_finite_permutations_from_assignment (assign : FiniteAssignmentStatement) (W : ℝ) (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar)
    (hb : ∀ x y,0≤b x y ∧ b x y≤W) :
    ∃ v : ℝ,IsLUB (finitePermutationScores b) v ∧ IsLeast (translationPriceCosts W b) v := by
  have w0 : 0≤W := (hb (fun _=>false) (fun _=>false)).1.trans
    (hb (fun _=>false) (fun _=>false)).2
  rcases w0.eq_or_lt with hz|wp
  · have he : ∀ x y,b x y=0 := fun x y=>le_antisymm (hz ▸ (hb x y).2) (hb x y).1
    refine ⟨0,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rintro _ ⟨φ,rfl⟩
      simp [he]
    · intro c hc
      have q : (∫ x,b x (finiteClopenIdentity x) ∂cantorHaar)≤c :=
        hc (mem_range_self finiteClopenIdentity)
      simpa only [he,integral_zero] using q
    · exact ⟨0,0,measurable_const,measurable_const,fun _=>⟨le_rfl,w0⟩,fun _=>⟨le_rfl,w0⟩,
        fun _=>Eventually.of_forall fun x=>by simp [he],by simp⟩
    · rintro c ⟨f,g,mf,mg,bf,bg,_,rfl⟩
      exact add_nonneg (integral_nonneg (fun x=>(bf x).1)) (integral_nonneg (fun x=>(bg x).1))
  · let u (x y : Cantor) := b x y/W
    have bu (x y : Cantor) : 0≤u x y ∧ u x y≤1 :=
      ⟨div_nonneg (hb x y).1 wp.le,(div_le_one wp).2 (hb x y).2⟩
    obtain ⟨v,hv,hl⟩ := unit_testing_by_finite_permutations assign u
      (fun s=>(m s).div aemeasurable_const) bu
    have eφ (φ : FiniteClopenTranslation) :
        (∫ x,b x (φ x) ∂cantorHaar)=W*(∫ x,u x (φ x) ∂cantorHaar) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by dsimp [u]; field_simp [wp.ne']
    refine ⟨W*v,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rintro _ ⟨φ,rfl⟩
      change (∫ x,b x (φ x) ∂cantorHaar)≤W*v
      rw [eφ]
      exact mul_le_mul_of_nonneg_left (hv.1 (mem_range_self φ)) wp.le
    · intro d hd
      have hh : v≤d/W := hv.2 (by
        rintro _ ⟨φ,rfl⟩
        have a := hd (mem_range_self φ)
        rw [eφ,mul_comm W] at a
        exact (le_div_iff₀ wp).2 a)
      simpa only [mul_comm v W] using (le_div_iff₀ wp).1 hh
    · obtain ⟨f,g,mf,mg,bf,bg,cov,cst⟩ := hl.1
      refine ⟨fun x=>W*f x,fun y=>W*g y,mf.const_mul W,mg.const_mul W,
        fun x=>⟨mul_nonneg wp.le (bf x).1,(mul_le_mul_of_nonneg_left (bf x).2 wp.le).trans_eq (mul_one _)⟩,
        fun y=>⟨mul_nonneg wp.le (bg y).1,(mul_le_mul_of_nonneg_left (bg y).2 wp.le).trans_eq (mul_one _)⟩,
        ?_,?_⟩
      · intro s
        filter_upwards [cov s] with x hx
        have y := mul_le_mul_of_nonneg_left hx wp.le
        have p : W*u x (shift s x)=b x (shift s x) := by dsimp [u]; field_simp [wp.ne']
        rwa [p,mul_add] at y
      · simp only [integral_const_mul,← mul_add,cst]
    · rintro d ⟨f,g,mf,mg,bf,bg,cov,rfl⟩
      have hs : ((∫ x,f x ∂cantorHaar)+(∫ y,g y ∂cantorHaar))/W∈translationPriceCosts 1 u := by
        refine ⟨fun x=>f x/W,fun y=>g y/W,mf.div measurable_const,mg.div measurable_const,
          fun x=>⟨div_nonneg (bf x).1 wp.le,(div_le_one wp).2 (bf x).2⟩,
          fun y=>⟨div_nonneg (bg y).1 wp.le,(div_le_one wp).2 (bg y).2⟩,?_,?_⟩
        · intro s
          filter_upwards [cov s] with x hx
          exact (div_le_div_of_nonneg_right hx wp.le).trans_eq (add_div _ _ _)
        · simp only [integral_div,add_div]
      simpa only [mul_comm v W] using (le_div_iff₀ wp).1 (hl.2 hs)

theorem printed_7_5_1_testing_by_finite_permutations (W : ℝ) (b : Cantor→Cantor→ℝ)
    (m : ∀ s,AEMeasurable (fun x=>b x (shift s x)) cantorHaar)
    (hb : ∀ x y,0≤b x y ∧ b x y≤W) :
    ∃ v : ℝ,IsLUB (finitePermutationScores b) v ∧ IsLeast (translationPriceCosts W b) v :=
  testing_by_finite_permutations_from_assignment stock_finite_assignment W b m hb

#print axioms printed_7_5_1_testing_by_finite_permutations
end
end InvariantsUniversality.Transport.FinitePermutation
