import PrintedGraphAlternativesLiteral
import PrintedComparison1142

open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open scoped ENNReal Cardinal ProbabilityTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.Transfer
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Any signed base is avoided here: uniqueness is merely that of the same actual positive rectangles.
The first coordinate need not have countably generated measurable sets. -/
theorem conditionalReal_eq_input_kernel (μ : Measure X) [IsFiniteMeasure μ]
    (K : Kernel X ℝ) [IsMarkovKernel K] :
    conditionalReal (μ ⊗ₘ K) =ᵐ[μ] fun x=>K x := by
  let ρ := μ ⊗ₘ K
  have hfst : ρ.fst=μ := Measure.fst_compProd μ K
  have atRat (q : ℚ) :
      (fun x=>conditionalReal ρ x (Iic (q:ℝ))) =ᵐ[μ] fun x=>K x (Iic (q:ℝ)) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((Measure.measurable_coe measurableSet_Iic).comp (measurable_conditionalReal ρ))
      (K.measurable_coe measurableSet_Iic)
    intro B mB _
    change (∫⁻ x in B,conditionalReal ρ x (Iic (q:ℝ)) ∂μ)=_
    have h := conditionalReal_rect ρ mB (measurableSet_Iic (a:=(q:ℝ)))
    rw [hfst] at h
    exact h.trans (Measure.compProd_apply_prod (μ:=μ) (κ:=K) mB measurableSet_Iic)
  filter_upwards [ae_all_iff.2 atRat] with x hx
  apply Measure.ext_of_Iic
  intro t
  let S' (r : {q : ℚ // t<(q:ℝ)}) := Iic (r.1:ℝ)
  have S_mono : Monotone S' := fun a b h=>Iic_subset_Iic.mpr (by exact_mod_cast h)
  have exist : Nonempty {q : ℚ // t<(q:ℝ)} := by
    obtain ⟨q,hq,_⟩ := exists_rat_btwn (lt_add_one t)
    exact ⟨⟨q,hq⟩⟩
  have hS : (⋂ r,S' r)=Iic t := by
    ext a
    simp only [S',mem_iInter,mem_Iic]
    refine ⟨?_,fun h r=>h.trans r.2.le⟩
    intro h
    by_contra! hn
    obtain ⟨q,hq,ha⟩ := exists_rat_btwn hn
    exact ha.not_ge (h ⟨q,hq⟩)
  have eq (ν : Measure ℝ) [IsFiniteMeasure ν] : ν (Iic t)=⨅ i, ν (S' i) := by
    rw [← hS,S_mono.measure_iInter (fun _=>measurableSet_Iic.nullMeasurableSet)
      ⟨Classical.choice exist,measure_ne_top _ _⟩]
  rw [eq,eq]
  exact iInf_congr fun i=>hx i.1

theorem real_quantile_hits_each_point_atom (ρ : Measure (X×ℝ)) {x : X} {y : ℝ}
    (h : 0<conditionalReal ρ x {y}) :
    ∃ q : ℚ, quantile (cdf ρ) (x,(q:ℝ))=y := by
  let K := fun u : ℝ=>quantile (cdf ρ) (x,u)
  have mK : Measurable K := (measurable_cdf_quantile ρ).comp measurable_prodMk_left
  let P : Set ℝ := K⁻¹' {y}∩Ioo 0 1
  have hP : 0<volume P := by
    rw [←uniformReal_map_quantile ρ x,Measure.map_apply mK (MeasurableSet.singleton y)] at h
    unfold uniformReal at h
    rw [Measure.restrict_apply (mK (MeasurableSet.singleton y))] at h
    exact h
  have hN : ¬P.Subsingleton := fun hS=>(not_lt_of_ge
    (le_of_eq (hS.countable.measure_zero volume))) hP
  have hp : ∃ p∈P,∃ r∈P,p<r := by
    by_contra! H
    exact hN (fun p mp r mr=>le_antisymm (H r mr p mp) (H p mp r mr))
  obtain ⟨p,mp,r,mr,hpr⟩ := hp
  obtain ⟨q,hpq,hqr⟩ := exists_rat_btwn hpr
  refine ⟨q,?_⟩
  have mono : MonotoneOn K (Ioo 0 1) := by
    intro a ma b mb hab
    exact (quantile_le_iff _ x ma (cdf_top _ _) (cdf_bot _ _) _).2
      (hab.trans ((quantile_le_iff _ x mb (cdf_top _ _) (cdf_bot _ _) _).1 le_rfl))
  have hq : (q:ℝ)∈Ioo 0 1 := ⟨mp.2.1.trans hpq,hqr.trans mr.2.2⟩
  have hp' : K p=y := mp.1
  have hr' : K r=y := mr.1
  exact le_antisymm ((mono hq mr.2 hqr.le).trans_eq hr')
    (hp'.symm.trans_le (mono mp.2 hq hpq.le))

theorem measurable_atom_candidates [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsFiniteMeasure μ] (γ : Kernel X Y) [IsMarkovKernel γ] :
    ∃ f : ℕ→X→Y, (∀ n,Measurable (f n)) ∧
      ∀ᵐ x∂μ,∀ y,0<γ x {y}→∃ n,f n x=y := by
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  let K := γ.map e
  let _ : IsMarkovKernel K := ⟨fun x=>by
    rw [show K x=(γ x).map e from Kernel.map_apply γ he.measurable x]
    exact ⟨by rw [Measure.map_apply he.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩
  let ρ := μ ⊗ₘ K
  let f : ℕ→X→Y := fun n x=>he.invFun (quantile (cdf ρ) (x,((Encodable.decode (α:=ℚ) n).getD 0 : ℝ)))
  have mf (n : ℕ) : Measurable (f n) :=
    he.measurable_invFun.comp ((measurable_cdf_quantile ρ).comp (measurable_id.prodMk measurable_const))
  refine ⟨f,mf,?_⟩
  filter_upwards [conditionalReal_eq_input_kernel μ K] with x hx
  intro y hy
  have hp : 0<conditionalReal ρ x {e y} := by
    rw [show conditionalReal ρ x=K x from hx,show K x=(γ x).map e from Kernel.map_apply γ he.measurable x,
      Measure.map_apply he.measurable (MeasurableSet.singleton _)]
    convert hy using 2
    ext z
    exact he.injective.eq_iff
  obtain ⟨q,hq⟩ := real_quantile_hits_each_point_atom ρ hp
  refine ⟨Encodable.encode q,?_⟩
  dsimp [f]
  rw [Encodable.encodek,Option.getD_some,hq]
  exact he.leftInverse_invFun y

#print axioms measurable_atom_candidates
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open scoped ENNReal Cardinal ProbabilityTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableEq Y]

/-- Deduplicated actual atoms. A slot is used exactly at the first occurrence
of a positive atom; unavailable positions carry no graph. -/
structure StandardObservationAtoms (μ : Measure X) (γ : Kernel X Y) where
  read : ℕ→X→Y
  domain : ℕ→Set X
  readable : ∀ n,Measurable (read n)
  measurable_domain : ∀ n,MeasurableSet (domain n)
  positive : ∀ n x,x∈domain n→0<γ x {read n x}
  no_repeat : ∀ x,Set.InjOn (fun n=>read n x) {n | x∈domain n}
  covers : ∀ᵐ x∂μ,∀ y,0<γ x {y}→∃ n,x∈domain n ∧ read n x=y

variable {μ : Measure X} {γ : Kernel X Y}

def StandardObservationAtoms.graph (R : StandardObservationAtoms μ γ) (n : ℕ) : Set (X×Y) :=
  {z | z.1∈R.domain n ∧ z.2=R.read n z.1}

theorem StandardObservationAtoms.measurable_graph (R : StandardObservationAtoms μ γ) (n : ℕ) :
    MeasurableSet (R.graph n) :=
  (measurable_fst (R.measurable_domain n)).inter
    (measurableSet_eq_fun measurable_snd ((R.readable n).comp measurable_fst))

omit [MeasurableEq Y] in
theorem StandardObservationAtoms.graphs_disjoint (R : StandardObservationAtoms μ γ) :
    Pairwise (Disjoint on R.graph) := by
  intro n m h
  apply Set.disjoint_left.mpr
  rintro ⟨x,y⟩ ⟨hn,hny⟩ ⟨hm,hmy⟩
  exact h (R.no_repeat x hn hm (hny.symm.trans hmy))

def StandardObservationAtoms.diffuseCarrier (R : StandardObservationAtoms μ γ) : Set (X×Y) :=
  (⋃ n,R.graph n)ᶜ

theorem StandardObservationAtoms.measurable_diffuseCarrier (R : StandardObservationAtoms μ γ) :
    MeasurableSet R.diffuseCarrier :=
  (MeasurableSet.iUnion R.measurable_graph).compl

omit [MeasurableEq Y] in
theorem StandardObservationAtoms.diffuseCarrier_fibre (R : StandardObservationAtoms μ γ) :
    ∀ᵐ x∂μ,Prod.mk x ⁻¹' R.diffuseCarrier={y | γ x {y}=0} := by
  filter_upwards [R.covers] with x hx
  ext y
  simp only [StandardObservationAtoms.diffuseCarrier,StandardObservationAtoms.graph,mem_preimage,mem_compl_iff,mem_iUnion,mem_ofPred_eq]
  constructor
  · intro hn
    by_contra h
    obtain ⟨n,hn',e⟩ := hx y (pos_iff_ne_zero.mpr h)
    exact hn ⟨n,hn',e.symm⟩
  · rintro h ⟨n,hn',e⟩
    exact (R.positive n x hn').ne' (e ▸ h)

theorem measurable_pointMass_of_read [IsSFiniteKernel γ] {f : X→Y} (mf : Measurable f) :
    Measurable (fun x=>γ x {f x}) := by
  let C : Set (X×Y) := {z | z.2=f z.1}
  have mC : MeasurableSet C := measurableSet_eq_fun measurable_snd (mf.comp measurable_fst)
  convert Kernel.measurable_kernel_prodMk_left (κ:=γ) mC using 1
  funext x
  congr 1

theorem standard_observation_atoms_exists [StandardBorelSpace Y] [Nonempty Y]
    [IsFiniteMeasure μ] [IsMarkovKernel γ] :
    Nonempty (StandardObservationAtoms μ γ) := by
  classical
  obtain ⟨r,mr,hr⟩ := measurable_atom_candidates μ γ
  let U (n : ℕ) : Set X :=
    {x | 0<γ x {r n x} ∧ ∀ i∈Finset.range n,r i x≠r n x}
  have mU (n : ℕ) : MeasurableSet (U n) := by
    have eq : U n={x | 0<γ x {r n x}} ∩ ⋂ i∈Finset.range n,{x | r i x≠r n x} := by
      ext x
      simp [U]
    rw [eq]
    exact (measurableSet_lt measurable_const (measurable_pointMass_of_read (mr n))).inter
      (MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>
        (measurableSet_eq_fun (mr i) (mr n)).compl)
  refine ⟨⟨r,U,mr,mU,fun _ _ h=>h.1,?_,?_⟩⟩
  · intro x i hi j hj e
    by_contra h
    rcases lt_or_gt_of_ne h with l|l
    · exact hj.2 i (Finset.mem_range.mpr l) e
    · exact hi.2 j (Finset.mem_range.mpr l) e.symm
  · filter_upwards [hr] with x hx
    intro y hy
    let n := Nat.find (hx y hy)
    have hn : r n x=y := Nat.find_spec (hx y hy)
    refine ⟨n,⟨hn.symm ▸ hy,?_⟩,hn⟩
    intro i hi eq
    exact Nat.find_min (hx y hy) (Finset.mem_range.mp hi) (eq.trans hn)

def StandardObservationAtoms.atomNumber (R : StandardObservationAtoms μ γ) (x : X) : Cardinal :=
  #{n : ℕ // x∈R.domain n}

def StandardObservationAtoms.diffuseMass (R : StandardObservationAtoms μ γ) (x : X) : ℝ≥0∞ :=
  γ x (Prod.mk x ⁻¹' R.diffuseCarrier)

theorem StandardObservationAtoms.measurable_diffuseMass [IsSFiniteKernel γ]
    (R : StandardObservationAtoms μ γ) : Measurable R.diffuseMass :=
  Kernel.measurable_kernel_prodMk_left R.measurable_diffuseCarrier

omit [MeasurableEq Y] in
theorem StandardObservationAtoms.atomNumber_correct (R : StandardObservationAtoms μ γ) :
    ∀ᵐ x∂μ,Cardinal.lift (R.atomNumber x)=Cardinal.mk {y : Y // 0<γ x {y}} := by
  filter_upwards [R.covers] with x hx
  let f : {n : ℕ // x∈R.domain n}→{y : Y // 0<γ x {y}} :=
    fun n=>⟨R.read n x,R.positive n x n.2⟩
  have inj : Injective f := fun i j e=>Subtype.ext (R.no_repeat x i.2 j.2 (Subtype.ext_iff.mp e))
  have surj : Surjective f := by
    intro y
    obtain ⟨n,hn,e⟩ := hx y y.2
    exact ⟨⟨n,hn⟩,Subtype.ext e⟩
  simpa only [StandardObservationAtoms.atomNumber,Cardinal.lift_uzero] using
    (Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective f ⟨inj,surj⟩⟩)

omit [MeasurableEq Y] in
theorem StandardObservationAtoms.diffuseMass_correct (R : StandardObservationAtoms μ γ) :
    ∀ᵐ x∂μ,R.diffuseMass x=γ x {y | γ x {y}=0} :=
  R.diffuseCarrier_fibre.mono fun x h=>congrArg (γ x) h

#print axioms standard_observation_atoms_exists
#print axioms StandardObservationAtoms.atomNumber_correct
#print axioms StandardObservationAtoms.diffuseMass_correct
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open scoped ENNReal Cardinal ProbabilityTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) [IsFiniteMeasure μ] (γ : Kernel X Y) [IsMarkovKernel γ]

theorem template_marginal_carrier {C : Set (X×Y)} (mC : MeasurableSet C) :
    (((μ ⊗ₘ γ).restrict C).map Prod.fst)=
      μ.withDensity (fun x=>γ x (Prod.mk x ⁻¹' C)) := by
  apply Measure.ext
  intro A mA
  rw [Measure.map_apply measurable_fst mA,Measure.restrict_apply (measurable_fst mA),
    Measure.compProd_apply ((measurable_fst mA).inter mC),withDensity_apply _ mA]
  rw [← lintegral_indicator mA]
  apply lintegral_congr
  intro x
  by_cases h : x∈A
  · have eq : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ C)=Prod.mk x ⁻¹' C := by ext y; simp [h]
    rw [eq,indicator_of_mem h]
  · have eq : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ C)=∅ := by ext y; simp [h]
    rw [eq,indicator_of_notMem h,measure_empty]

omit [IsFiniteMeasure μ] in
theorem template_withDensity_same_support {w : X→ℝ≥0∞} (mw : Measurable w) :
    μ.withDensity w≪μ.restrict {x | 0<w x} ∧ μ.restrict {x | 0<w x}≪μ.withDensity w := by
  have e (p : X→Prop) : (∀ᵐ x∂μ.withDensity w,p x)↔∀ᵐ x∂μ.restrict {x | 0<w x},p x := by
    simpa only [pos_iff_ne_zero] using (ae_withDensity_iff_ae_restrict (μ:=μ) mw (p:=p))
  exact ⟨Measure.AbsolutelyContinuous.mk fun A _ hA=>by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using (e (·∉A)).mpr
      (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hA),
    Measure.AbsolutelyContinuous.mk fun A _ hA=>by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using (e (·∉A)).mp
      (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hA)⟩

theorem template_normalized_carrier {C : Set (X×Y)} (mC : MeasurableSet C) :
    ∃ r : Measure (X×Y),IsFiniteMeasure r ∧
      r≪(μ ⊗ₘ γ).restrict C ∧ (μ ⊗ₘ γ).restrict C≪r ∧
      r.map Prod.fst=μ.restrict {x | 0<γ x (Prod.mk x ⁻¹' C)} := by
  let ν₀ := (μ ⊗ₘ γ).restrict C
  let B := {x | 0<γ x (Prod.mk x ⁻¹' C)}
  have hr : ν₀.map Prod.fst=μ.withDensity (fun x=>γ x (Prod.mk x ⁻¹' C)) :=
    template_marginal_carrier μ γ mC
  have con := template_withDensity_same_support μ (Kernel.measurable_kernel_prodMk_left (κ:=γ) mC)
  let r := physicalFactorLift Prod.fst ν₀ (μ.restrict B)
  have mr : r.map Prod.fst=μ.restrict B :=
    physicalFactorLift_readback measurable_fst ν₀ _ (hr.symm ▸ con.2)
  have eq : ν₀.map Prod.fst≪μ.restrict B := hr.symm ▸ con.1
  have hpos : ∀ᵐ z∂ν₀,0<(μ.restrict B).rnDeriv (ν₀.map Prod.fst) z.1 := by
    exact ae_of_ae_map (μ:=ν₀) (f:=Prod.fst) (p:=fun x=>0<(μ.restrict B).rnDeriv (ν₀.map Prod.fst) x)
      measurable_fst.aemeasurable (eq.ae_le (Measure.rnDeriv_pos (hr.symm ▸ con.2)))
  refine ⟨r,physicalFactorLift_finite measurable_fst ν₀ _ (hr.symm ▸ con.2),
      physicalFactorLift_ac _ _ _,?_,mr⟩
  exact withDensity_absolutelyContinuous'
    ((Measure.measurable_rnDeriv _ _).comp measurable_fst).aemeasurable
    (hpos.mono fun _ h=>h.ne')

variable {μ γ}
variable [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]

omit [IsFiniteMeasure μ] [IsMarkovKernel γ] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y] in
theorem template_atom_graph_section (R : StandardObservationAtoms μ γ) (n : ℕ) (x : X) :
    Prod.mk x ⁻¹' R.graph n=@ite _ (x∈R.domain n) (Classical.propDecidable _) {R.read n x} ∅ := by
  classical
  by_cases h : x∈R.domain n <;> ext y <;> simp [StandardObservationAtoms.graph,h]

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem template_atom_normalized (R : StandardObservationAtoms μ γ) (n : ℕ) :
    ∃ r : Measure (X×Y),IsFiniteMeasure r ∧
      r≪(μ ⊗ₘ γ).restrict (R.graph n) ∧ (μ ⊗ₘ γ).restrict (R.graph n)≪r ∧
      r.map Prod.fst=μ.restrict (R.domain n) := by
  obtain ⟨r,hf,h1,h2,hm⟩ := template_normalized_carrier μ γ (R.measurable_graph n)
  have eq : {x | 0<γ x (Prod.mk x ⁻¹' R.graph n)}=R.domain n := by
    classical
    ext x
    rw [mem_ofPred_eq,template_atom_graph_section R n x]
    by_cases h : x∈R.domain n
    · simp [h,R.positive n x h]
    · simp [h]
  exact ⟨r,hf,h1,h2,hm.trans (congrArg (fun s=>μ.restrict s) eq)⟩

omit [IsFiniteMeasure μ] [IsMarkovKernel γ] [StandardBorelSpace Y] [Nonempty Y] in
theorem template_atom_relative_zero (R : StandardObservationAtoms μ γ) (n : ℕ)
    (r : Measure (X×Y)) (h : r≪(μ ⊗ₘ γ).restrict (R.graph n)) (hp : r≠0) :
    RelativelyHomogeneous r (OriginalObservableSpace Prod.fst) univ 0 := by
  have hC : ∀ᵐ z∂r,z∈R.graph n := h.ae_le (ae_restrict_mem (R.measurable_graph n))
  refine ⟨MeasurableSet.univ,fun e=>hp (Measure.measure_univ_eq_zero.mp e),?_⟩
  intro E _ _ _
  apply le_antisymm _ bot_le
  apply (relativeMeasuredType_min r (OriginalObservableSpace Prod.fst) E).2
  refine ⟨∅,⟨fun _ h=>False.elim h,?_⟩,Cardinal.mk_eq_zero _⟩
  intro B mB hB
  let A := (fun x=>(x,R.read n x))⁻¹' B
  have mA : MeasurableSet A := (measurable_id.prodMk (R.readable n)) mB
  refine ⟨Prod.fst⁻¹' A,bankField_empty _ ▸ ⟨A,mA,rfl⟩,?_⟩
  filter_upwards [hC] with z hz
  have e : (z.1,R.read n z.1)=z := Prod.ext rfl hz.2.symm
  change z∈B↔z∈E∧(z.1,R.read n z.1)∈B
  rw [e]
  exact ⟨fun h=>⟨hB h,h⟩,And.right⟩

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem template_diffuse_no_graph (R : StandardObservationAtoms μ γ)
    {g : X→Y} (mg : Measurable g) :
    ((μ ⊗ₘ γ).restrict R.diffuseCarrier) (rawGraph g)=0 := by
  have mG : MeasurableSet (rawGraph g) :=
    (rawGraphMeasurableEmbedding mg).measurableSet_range
  rw [Measure.restrict_apply mG,Measure.compProd_apply (mG.inter R.measurable_diffuseCarrier)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [R.diffuseCarrier_fibre] with x hx
  have e : Prod.mk x ⁻¹' rawGraph g={g x} := by
    ext y
    exact ⟨fun ⟨a,h⟩=>by
      have ha : a=x := congrArg Prod.fst h
      subst a
      exact (congrArg Prod.snd h).symm,
      fun h=>⟨x,Prod.ext rfl (mem_singleton_iff.mp h).symm⟩⟩
  rw [preimage_inter,e,hx]
  by_cases h : γ x {g x}=0
  · exact measure_mono_null inter_subset_left h
  · have e : {g x}∩{y | γ x {y}=0}=∅ := by ext y; simp only [mem_inter_iff,mem_singleton_iff,
      mem_ofPred_eq,mem_empty_iff_false,iff_false]; rintro ⟨rfl,hn⟩; exact h hn
    rw [e,measure_empty]
    rfl

omit [IsFiniteMeasure μ] [IsMarkovKernel γ] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y] in
theorem template_relative_zero_implies_trace {r : Measure (X×Y)}
    (H : relativeMeasuredType r (OriginalObservableSpace Prod.fst) univ=0) :
    EventTrace Prod.fst r := by
  obtain ⟨S,hS,hs⟩ := (relativeMeasuredType_min r (OriginalObservableSpace Prod.fst) univ).1
  rw [H] at hs
  have hEmpty : S=∅ := Set.isEmpty_coe_sort.mp (Cardinal.mk_eq_zero_iff.mp hs)
  subst S
  intro A mA
  obtain ⟨V,mV,hV⟩ := relativeComplete_from_generators hS A mA
  rw [bankField_empty] at mV
  obtain ⟨B,mB,rfl⟩ := mV
  exact ⟨B,mB,hV.mono fun _ h=>propext h.symm⟩

omit [IsFiniteMeasure μ] [IsMarkovKernel γ] [Nonempty Y] [MeasurableEq Y] in
theorem template_relative_type_at_most_countable (r : Measure (X×Y)) (E : Set (X×Y)) :
    relativeMeasuredType r (OriginalObservableSpace Prod.fst) E≤ℵ₀ := by
  let g := natGeneratingSequence Y
  let S : Set (Set (X×Y)) := range (fun n=>Prod.snd⁻¹' g n)
  have hg (n : ℕ) : MeasurableSet (g n) := measurableSet_natGeneratingSequence n
  have hS : #S≤ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _)
  have meq : BankField (OriginalObservableSpace (Prod.fst : X×Y→X)) S=(inferInstance : MeasurableSpace (X×Y)) := by
    apply le_antisymm (bankField_le _ (actualBase_le _ measurable_fst) _ ?_) ?_
    · rintro _ ⟨n,rfl⟩
      exact measurable_snd (hg n)
    change MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _ ≤ _
    refine sup_le ?_ ?_
    · exact fun A h=>MeasurableSpace.measurableSet_generateFrom (Or.inl h)
    · rw [← generateFrom_natGeneratingSequence Y,MeasurableSpace.comap_generateFrom]
      apply MeasurableSpace.generateFrom_le
      rintro A ⟨B,⟨n,rfl⟩,rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨n,rfl⟩)
  have least := (relativeMeasuredType_min r (OriginalObservableSpace Prod.fst) E).2
  refine (least (show #S∈relativeGeneratingTypes r (OriginalObservableSpace Prod.fst) E from ?_)).trans hS
  refine ⟨S,⟨?_,?_⟩,rfl⟩
  · rintro _ ⟨n,rfl⟩
    exact measurable_snd (hg n)
  · intro B mB hB
    exact ⟨B,meq.symm ▸ mB,Eventually.of_forall fun _=>⟨fun h=>⟨hB h,h⟩,And.right⟩⟩

theorem template_diffuse_relative_countable (R : StandardObservationAtoms μ γ)
    (r : Measure (X×Y)) [IsFiniteMeasure r] (hr : r≪(μ ⊗ₘ γ).restrict R.diffuseCarrier)
    (hp : r≠0) :
    RelativelyHomogeneous r (OriginalObservableSpace Prod.fst) univ ℵ₀ := by
  refine ⟨MeasurableSet.univ,fun e=>hp (Measure.measure_univ_eq_zero.mp e),?_⟩
  intro A _ mA hA
  apply le_antisymm (template_relative_type_at_most_countable r A)
  by_contra! b
  obtain ⟨S,hS,hs⟩ := (relativeMeasuredType_min r (OriginalObservableSpace Prod.fst) A).1
  have fin : S.Finite := @Set.toFinite _ _ (Cardinal.mk_lt_aleph0_iff.mp (hs.symm ▸ b))
  obtain ⟨D,_,mD,hD,z⟩ := finite_relative_generators_have_zero_patch r
    (OriginalObservableSpace Prod.fst) mA hA fin hS
  have e : relativeMeasuredType (r.restrict D) (OriginalObservableSpace Prod.fst) univ=0 :=
    (relativeMeasuredType_restrict _ _ mD).trans z
  have tr := template_relative_zero_implies_trace e
  obtain ⟨g,mg,hg⟩ := (rawGraphEventTrace_iff_borel_graph (r.restrict D)).mp tr
  have mG : MeasurableSet (rawGraph g) := (rawGraphMeasurableEmbedding mg).measurableSet_range
  have hz : (r.restrict D) (rawGraph g)=0 :=
    (Measure.restrict_le_self.absolutelyContinuous.trans hr) (template_diffuse_no_graph R mg)
  rw [hg,Measure.map_apply (show Measurable (fun x=>(x,g x)) from measurable_id.prodMk mg) mG,show (fun x=>(x,g x))⁻¹' rawGraph g=univ by
    ext x; simp only [rawGraph,mem_preimage,mem_range,mem_univ,iff_true]; exact ⟨x,rfl⟩,
    Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ] at hz
  exact hD hz

#print axioms template_atom_normalized
#print axioms template_atom_relative_zero
#print axioms template_diffuse_relative_countable
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open scoped ENNReal Cardinal ProbabilityTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} [IsFiniteMeasure μ] {γ : Kernel X Y} [IsMarkovKernel γ]
variable [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]

def StandardObservationAtoms.diffuseDomain (R : StandardObservationAtoms μ γ) : Set X :=
  {x | 0<R.diffuseMass x}

omit [IsFiniteMeasure μ] [StandardBorelSpace Y] [Nonempty Y] in
theorem StandardObservationAtoms.measurable_diffuseDomain (R : StandardObservationAtoms μ γ) :
    MeasurableSet R.diffuseDomain :=
  measurableSet_lt measurable_const R.measurable_diffuseMass

theorem standard_observation_diffuse_replicas (R : StandardObservationAtoms μ γ) :
    ∃ r : ℕ→Measure (X×Y),
      (∀ j,IsFiniteMeasure (r j) ∧ r j≪(μ ⊗ₘ γ).restrict R.diffuseCarrier ∧
        (r j).map Prod.fst=μ.restrict R.diffuseDomain ∧
        (μ R.diffuseDomain≠0→RelativelyHomogeneous (r j) (OriginalObservableSpace Prod.fst) univ ℵ₀)) ∧
      Pairwise (fun i j=>(r i).MutuallySingular (r j)) ∧
      (μ ⊗ₘ γ).restrict R.diffuseCarrier≪Measure.sum r := by
  obtain ⟨r,fin,hr,back,hm⟩ := template_normalized_carrier μ γ R.measurable_diffuseCarrier
  let _ := fin
  by_cases hd : μ R.diffuseDomain=0
  · have z : μ.restrict R.diffuseDomain=0 := Measure.restrict_eq_zero.mpr hd
    have r0 : r=0 := (Measure.map_eq_zero_iff measurable_fst.aemeasurable).mp (hm.trans z)
    refine ⟨fun _=>0,fun _=>⟨inferInstance,Measure.AbsolutelyContinuous.zero _,z.symm ▸ ?_,
      fun h=>False.elim (h hd)⟩,fun _ _ _=>Measure.MutuallySingular.zero_left,?_⟩
    · exact Measure.map_zero _
    · rw [r0] at back
      exact back.trans (Measure.AbsolutelyContinuous.zero _)
  · have hp : r≠0 := by
      intro e
      exact hd (Measure.restrict_eq_zero.mp (hm.symm.trans (by rw [e,Measure.map_zero])))
    have H := template_diffuse_relative_countable R r hr hp
    let p : X×Y→X := Prod.fst
    have mp : Measurable p := measurable_fst
    obtain ⟨T,hT,ds,cov⟩ := physical_replicate_positive_type_recovered r (OriginalObservableSpace p)
      (actualBase_le p mp) ℵ₀ Cardinal.aleph0_pos H
    have hmarked (n : ℕ) : (T n).map p=r.map p :=
      (actualBase_map_observable p mp (T n)).symm.trans
        ((congrArg (Measure.map (actualMarkFromView p)) (hT n).2.2.1).trans (actualBase_map_observable p mp r))
    exact ⟨T,fun n=>⟨(hT n).1,(hT n).2.1.trans hr,(hmarked n).trans hm,fun _=>(hT n).2.2.2⟩,ds,back.trans cov⟩

def StandardObservationAtoms.slotDomain (R : StandardObservationAtoms μ γ) (i : ℕ ⊕ ℕ) : Set X :=
  Sum.elim R.domain (fun _=>R.diffuseDomain) i

abbrev StandardObservationAtoms.slots (R : StandardObservationAtoms μ γ) :=
  ULift.{max u v} {i : ℕ ⊕ ℕ // μ (R.slotDomain i)≠0}

def standardObservationSlotType.{w} (i : ℕ ⊕ ℕ) : Cardinal.{w} :=
  Sum.elim (fun _=>0) (fun _=>ℵ₀) i

omit [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y] [IsFiniteMeasure μ] in
theorem CountablyGeneratedAC_const_iff (η τ : Measure (X×Y)) :
    CountablyGeneratedAC (fun _ : Unit=>η) τ↔τ≪η := by
  constructor
  · rintro ⟨A,_,h⟩
    exact h.trans (Measure.absolutelyContinuous_sum_left fun _=>Measure.AbsolutelyContinuous.rfl)
  · intro h
    exact (CountablyGeneratedAC.generator (fun _ : Unit=>η) ()).trans_ac h

omit [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y] in
theorem template_restrict_singular_of_disjoint {M : Measure (X×Y)} {C D : Set (X×Y)}
    (mC : MeasurableSet C) (disc : Disjoint C D) :
    (M.restrict C).MutuallySingular (M.restrict D) := by
  refine ⟨Cᶜ,mC.compl,?_,?_⟩
  · rw [Measure.restrict_apply mC.compl,compl_inter_self,measure_empty]
  · rw [compl_compl,Measure.restrict_apply mC,disjoint_iff_inter_eq_empty.mp disc,measure_empty]

theorem standard_observation_exact_source_bank (R : StandardObservationAtoms μ γ) :
    ∃ P : OriginalFibreBank (Prod.fst : X×Y→X) measurable_fst μ,
      ∃ e : P.slots≃R.slots,
        (∀ i,P.domain i=R.slotDomain (e i).down.1 ∧ P.type i=standardObservationSlotType (e i).down.1) ∧
        ∀ r : Measure (X×Y),CountablyGeneratedAC P.row r↔r≪μ ⊗ₘ γ := by
  classical
  let η := μ ⊗ₘ γ
  choose atom fa aa ba ma using fun n=>template_atom_normalized R n
  obtain ⟨diff,hd,ds,bd⟩ := standard_observation_diffuse_replicas R
  let A (i : R.slots) := Sum.elim atom diff i.down.1
  have oAC (i : R.slots) : A i≪η := by
    rcases e : i.down.1 with n|n
    · exact (by simpa only [A,e,Sum.elim_inl] using (aa n).trans Measure.restrict_le_self.absolutelyContinuous)
    · exact (by simpa only [A,e,Sum.elim_inr] using (hd n).2.1.trans Measure.restrict_le_self.absolutelyContinuous)
  have fin (i : R.slots) : IsFiniteMeasure (A i) := by
    rcases e : i.down.1 with n|n
    · simpa only [A,e,Sum.elim_inl] using fa n
    · simpa only [A,e,Sum.elim_inr] using (hd n).1
  have marks (i : R.slots) : (A i).map Prod.fst=μ.restrict (R.slotDomain i.down.1) := by
    rcases e : i.down.1 with n|n
    · simpa only [A,e,Sum.elim_inl,StandardObservationAtoms.slotDomain] using ma n
    · simpa only [A,e,Sum.elim_inr,StandardObservationAtoms.slotDomain] using (hd n).2.2.1
  have homog (i : R.slots) :
      RelativelyHomogeneous (A i) (OriginalObservableSpace Prod.fst) univ
        (standardObservationSlotType i.down.1) := by
    have neq : A i≠0 := fun t=>i.down.2 (Measure.restrict_eq_zero.mp
      ((marks i).symm.trans (by rw [t,Measure.map_zero])))
    rcases e : i.down.1 with n|n
    · simpa only [A,e,Sum.elim_inl,standardObservationSlotType] using template_atom_relative_zero R n
        (atom n) (aa n) (by simpa only [A,e,Sum.elim_inl] using neq)
    · have nz : μ R.diffuseDomain≠0 := by simpa only [StandardObservationAtoms.slotDomain,e,Sum.elim_inr] using i.down.2
      simpa only [A,e,Sum.elim_inr,standardObservationSlotType] using (hd n).2.2.2 nz
  have disj (n : ℕ) : Disjoint (R.graph n) R.diffuseCarrier :=
    disjoint_left.mpr fun x hx hy=>hy (mem_iUnion.mpr ⟨n,hx⟩)
  have inject : Function.Injective (fun i : R.slots=>i.down.1) :=
    fun _ _ e=>ULift.ext (Subtype.ext e)
  have sing : Pairwise (fun i j=>(A i).MutuallySingular (A j)) := by
    intro i j h
    rcases hi : i.down.1 with n|n <;> rcases hj : j.down.1 with m|m
    · have ne : n≠m := fun e=>h (inject (hi.trans ((by subst m; exact rfl : _ = _).trans hj.symm)))
      simpa only [A,hi,hj,Sum.elim_inl] using
        (template_restrict_singular_of_disjoint (M:=η) (R.measurable_graph n) (R.graphs_disjoint ne)).mono_ac (aa n) (aa m)
    · simpa only [A,hi,hj,Sum.elim_inl,Sum.elim_inr] using
        (template_restrict_singular_of_disjoint (M:=η) (R.measurable_graph n) (disj n)).mono_ac (aa n) (hd m).2.1
    · simpa only [A,hi,hj,Sum.elim_inl,Sum.elim_inr] using
        ((template_restrict_singular_of_disjoint (M:=η) (R.measurable_graph m) (disj m)).mono_ac (aa m) (hd n).2.1).symm
    · have ne : n≠m := fun e=>h (inject (hi.trans ((by subst m; exact rfl : _ = _).trans hj.symm)))
      simpa only [A,hi,hj,Sum.elim_inr] using ds ne
  let P : OriginalFibreBank (Prod.fst : X×Y→X) measurable_fst μ :=
    ⟨R.slots,A,fun i=>R.slotDomain i.down.1,fun i=>standardObservationSlotType i.down.1,
      fin,fun i=>by cases h : i.down.1 with
        | inl n=>simpa only [StandardObservationAtoms.slotDomain,h,Sum.elim_inl] using R.measurable_domain n
        | inr n=>simpa only [StandardObservationAtoms.slotDomain,h,Sum.elim_inr] using R.measurable_diffuseDomain,
      marks,homog,sing,?_⟩
  · have all : η≪Measure.sum A := by
      have atomAC (n : ℕ) : η.restrict (R.graph n)≪Measure.sum A := by
        by_cases e : μ (R.domain n)=0
        · have h : atom n=0 := (Measure.map_eq_zero_iff measurable_fst.aemeasurable).mp
            ((ma n).trans (Measure.restrict_eq_zero.mpr e))
          exact (ba n).trans (h.symm ▸ Measure.AbsolutelyContinuous.zero _)
        · let i : R.slots := ⟨⟨Sum.inl n,e⟩⟩
          exact (ba n).trans ((Measure.le_sum A i).absolutelyContinuous)
      have diffAC : η.restrict R.diffuseCarrier≪Measure.sum A := by
        apply bd.trans
        apply Measure.absolutelyContinuous_sum_left
        intro n
        by_cases e : μ R.diffuseDomain=0
        · have h : diff n=0 := (Measure.map_eq_zero_iff measurable_fst.aemeasurable).mp
            ((hd n).2.2.1.trans (Measure.restrict_eq_zero.mpr e))
          exact h.symm ▸ Measure.AbsolutelyContinuous.zero _
        · let i : R.slots := ⟨⟨Sum.inr n,e⟩⟩
          exact (Measure.le_sum A i).absolutelyContinuous
      rw [← Measure.restrict_add_restrict_compl (μ:=η) (MeasurableSet.iUnion R.measurable_graph),
        Measure.restrict_iUnion R.graphs_disjoint R.measurable_graph]
      exact (Measure.absolutelyContinuous_sum_left atomAC).add_left diffAC
    refine ⟨P,Equiv.refl _,fun _=>⟨rfl,rfl⟩,fun r=>?_⟩
    constructor
    · rintro ⟨K,_,hK⟩
      exact hK.trans (Measure.absolutelyContinuous_sum_left fun i=>oAC i.1)
    · intro hr
      exact ⟨univ,Set.to_countable _,(hr.trans all).trans
        (Measure.absolutelyContinuous_sum_left fun i=>
          (Measure.le_sum (fun j : (univ : Set R.slots)=>A j.1) ⟨i,mem_univ _⟩).absolutelyContinuous)⟩
  · intro i z
    rcases e : i.down.1 with n|n
    · simp [standardObservationSlotType,e] at z
    · have nz : μ R.diffuseDomain≠0 := by simpa only [StandardObservationAtoms.slotDomain,e,Sum.elim_inr] using i.down.2
      let f (n : ℕ) : R.slots := ⟨⟨Sum.inr n,nz⟩⟩
      refine ⟨⟨f,?_⟩,fun k=>?_⟩
      · intro a b e
        exact Sum.inr.inj (congrArg (fun i : R.slots=>i.down.1) e)
      · exact ⟨rfl,rfl⟩

#print axioms standard_observation_exact_source_bank
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory Set Filter Function
open scoped Cardinal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u
variable {X : Type*} [MeasurableSpace X] {I : Type u} [Countable I]
variable (μ : Measure X) (A : I→Set X) (mA : ∀ i,MeasurableSet (A i))
include mA

/-- The finite/countable model has a pointwise count; the general (possibly
uncountable) host's intrinsic local count must still be computed essentially. -/
theorem countable_stable_patch_actual_count {E : Set X} (mE : MeasurableSet E)
    (st : StableCount μ A E) :
    ∀ᵐ x∂μ.restrict E,(#{i : I // x∈A i})=patchCount μ A E := by
  classical
  let P := positiveSlots μ A E
  have hu : ∀ᵐ x∂μ.restrict E,∀ i,x∈A i→i∈P := by
    refine ae_all_iff.mpr fun i=>?_
    by_cases h : i∈P
    · exact Eventually.of_forall (fun _ _=>h)
    · have en : μ (E∩A i)=0 := not_not.mp h
      have ea : ∀ᵐ x∂μ.restrict E,x∉A i := by
        rw [ae_iff]
        simpa only [not_not,Set.ofPred_mem_eq,Measure.restrict_apply (mA i),inter_comm] using en
      exact ea.mono fun _ h=>fun hz=>False.elim (h hz)
  have hi : ∀ᵐ x∂μ.restrict E,(#{i : I // x∈A i})≤patchCount μ A E :=
    hu.mono fun _ h=>Cardinal.mk_le_mk_of_subset h
  have finiteBad (F : Finset I) (hF : (#↥(F : Set I))<patchCount μ A E) :
      ∀ᵐ x∂μ.restrict E,¬(∀ i,x∈A i→i∈F) := by
    let D : Set X := E∩⋂ i : I,if i∈F then univ else (A i)ᶜ
    have mD : MeasurableSet D := mE.inter (MeasurableSet.iInter fun i=>by
      by_cases h : i∈F
      · simp [h]
      · simpa only [ite_eq_right h] using (mA i).compl)
    have hp : positiveSlots μ A D⊆(F:Set I) := by
      intro i hi
      by_contra! z
      apply hi
      have dj : Disjoint D (A i) := disjoint_left.mpr fun x hx hy=>by
        have hx' := mem_iInter.mp hx.2 i
        have z' : i∉F := z
        exact (by simpa only [ite_eq_right z',mem_compl_iff] using hx' : x∉A i) hy
      rw [disjoint_iff_inter_eq_empty.mp dj,measure_empty]
    have hz : μ D=0 := by
      by_contra! hz
      apply hF.not_ge
      rw [← st D inter_subset_left mD hz]
      exact Cardinal.mk_le_mk_of_subset hp
    rw [ae_iff]
    have eq : {x | ¬¬(∀ i,x∈A i→i∈F)}∩E=D := by
      ext x
      simp only [not_not,mem_inter_iff,mem_ofPred_eq,D,mem_iInter]
      constructor
      · rintro ⟨hx,xe⟩
        refine ⟨xe,fun i=>?_⟩
        by_cases h : i∈F
        · simp [h]
        · exact (by simpa only [ite_eq_right h,mem_compl_iff] using fun g=>h (hx i g))
      · rintro ⟨xe,hx⟩
        refine ⟨fun i h=>?_ ,xe⟩
        by_contra! z
        exact (by simpa only [ite_eq_right z,mem_compl_iff] using hx i : x∉A i) h
    rw [Measure.restrict_apply' mE,eq]
    exact hz
  have good : ∀ᵐ x∂μ.restrict E,∀ F : Finset I,(#↥(F : Set I))<patchCount μ A E→
      ¬(∀ i,x∈A i→i∈F) := by
    apply ae_all_iff.mpr
    intro F
    by_cases h : (#↥(F : Set I))<patchCount μ A E
    · exact (finiteBad F h).mono fun _ hh _=>hh
    · exact Eventually.of_forall fun _ e=>False.elim (h e)
  filter_upwards [hi,good] with x hx hu
  refine le_antisymm hx ?_
  by_contra! h
  let V : Set I := {i | x∈A i}
  have hn : #V<ℵ₀ := h.trans_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
  have vf : V.Finite := @Set.toFinite _ _ (Cardinal.mk_lt_aleph0_iff.mp hn)
  let F := vf.toFinset
  have eq : (F : Set I)=V := vf.coe_toFinset
  exact hu F (eq.symm ▸ h) (fun i hi=>show i∈(F:Set I) from eq.symm ▸ hi)

theorem countable_slotField_pointwise (F : ℕ→Set X) (mF : ∀ n,MeasurableSet (F n))
    (dF : Pairwise (Disjoint on F)) (co : μ (⋃ n,F n)ᶜ=0) (st : ∀ n,StableCount μ A (F n)) :
    slotField μ A F=ᵐ[μ] fun x=>#{i : I // x∈A i} := by
  have bn (n : ℕ) : ∀ᵐ x∂μ, x∈F n→(#{i : I // x∈A i})=patchCount μ A (F n) :=
    (ae_restrict_iff' (mF n)).mp (countable_stable_patch_actual_count μ A mA (mF n) (st n))
  have co' : ∀ᵐ x∂μ,x∈⋃ n,F n := by rwa [ae_iff]
  filter_upwards [ae_all_iff.mpr bn,co'] with x h hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact (slotField_eq_of_mem μ A F dF hn).trans (h n hn).symm

#print axioms countable_slotField_pointwise
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {γ : Kernel X Y}

def templatePointwiseCount (R : StandardObservationAtoms μ γ) (Q : Cardinal.{max u v}→Prop) (x : X) : Cardinal.{max u v} :=
  #{i : R.slots // x∈R.slotDomain i.down.1 ∧ Q (standardObservationSlotType i.down.1)}

def templateUnrestrictedCount (R : StandardObservationAtoms μ γ) (κ : Cardinal.{max u v}) (x : X) :
    Cardinal.{max u v} := by
  classical
  exact if x∈R.diffuseDomain ∧ κ≤ℵ₀ then ℵ₀ else if κ=0 then Cardinal.lift (R.atomNumber x) else 0

theorem templatePointwiseCount_cardinal (R : StandardObservationAtoms μ γ) (Q : Cardinal.{max u v}→Prop) :
    ∀ᵐ x∂μ,templatePointwiseCount R Q x=
      if (x∈R.diffuseDomain ∧ Q ℵ₀) then ℵ₀ else if Q 0 then Cardinal.lift (R.atomNumber x) else 0 := by
  classical
  have live : ∀ᵐ x∂μ,∀ i : ℕ⊕ℕ,x∈R.slotDomain i→μ (R.slotDomain i)≠0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : μ (R.slotDomain i)=0
    · have a : ∀ᵐ x∂μ,x∉R.slotDomain i := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h
      exact a.mono fun _ hx hy=>False.elim (hx hy)
    · exact Eventually.of_forall fun _ _=>h
  filter_upwards [live] with x hx
  let J := {i : R.slots // x∈R.slotDomain i.down.1 ∧ Q (standardObservationSlotType i.down.1)}
  change #J=_
  by_cases hd : x∈R.diffuseDomain ∧ Q ℵ₀
  · rw [ite_eq_left hd]
    have liveD : μ R.diffuseDomain≠0 := hx (Sum.inr 0) hd.1
    let f : ULift.{max u v} ℕ ↪ J :=
      ⟨fun n=>⟨⟨⟨Sum.inr n.down,liveD⟩⟩,hd.1,hd.2⟩,fun a b e=>ULift.ext
        (Sum.inr.inj (congrArg (fun j : J=>j.1.down.1) e))⟩
    have hl : ℵ₀≤#J := by simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0]
      using Cardinal.mk_le_of_injective f.injective
    exact le_antisymm Cardinal.mk_le_aleph0 hl
  · rw [ite_eq_right hd]
    have onlyAtom (i : J) : ∃ n,i.1.down.1=Sum.inl n := by
      rcases e : i.1.down.1 with n|n
      · exact ⟨n,rfl⟩
      · have h : x∈R.diffuseDomain ∧ Q ℵ₀ := by
          simpa only [StandardObservationAtoms.slotDomain,standardObservationSlotType,e,Sum.elim_inr] using i.2
        exact False.elim (hd h)
    by_cases h0 : Q 0
    · rw [ite_eq_left h0]
      let K := ULift.{max u v} {n : ℕ // x∈R.domain n}
      let f : K→J := fun n=>⟨⟨⟨Sum.inl n.down.1,hx (Sum.inl n.down.1) n.down.2⟩⟩,n.down.2,h0⟩
      have bi : Bijective f := by
        constructor
        · intro a b e
          exact ULift.ext (Subtype.ext (Sum.inl.inj (congrArg (fun j : J=>j.1.down.1) e)))
        · intro i
          obtain ⟨n,e⟩ := onlyAtom i
          have hin : x∈R.domain n := by
            simpa only [StandardObservationAtoms.slotDomain,e,Sum.elim_inl] using i.2.1
          refine ⟨⟨⟨n,hin⟩⟩,Subtype.ext (ULift.ext (Subtype.ext e.symm))⟩
      exact (Cardinal.mk_congr (Equiv.ofBijective f bi)).symm.trans (Cardinal.mk_uLift _)
    · rw [ite_eq_right h0]
      let _ : IsEmpty J := ⟨fun i=>by
        obtain ⟨n,e⟩ := onlyAtom i
        exact h0 (by simpa only [standardObservationSlotType,e,Sum.elim_inl] using i.2.2)⟩
      exact Cardinal.mk_eq_zero _

theorem template_source_intrinsic_profile
    {G : Unit→Measure (X×Y)}
    (R : StandardObservationAtoms μ γ) [IsFiniteMeasure μ]
    (P : OriginalFibreBank (Prod.fst : X×Y→X) measurable_fst μ)
    (e : P.slots≃R.slots)
    (he : ∀ i,P.domain i=R.slotDomain (e i).down.1 ∧ P.type i=standardObservationSlotType (e i).down.1)
    (hP : ∀ w : Measure (X×Y),IsFiniteMeasure w→(CountablyGeneratedAC G w↔CountablyGeneratedAC P.row w))
    (Q : Cardinal.{max u v}→Prop) :
    ∃ b : X→Cardinal.{max u v},
      PrintedLocalCardinalField Prod.fst μ (fun j : IntrinsicGeneratedTypeFamily Prod.fst G Q=>j.1) b ∧
      b=ᵐ[μ] (fun x=>if x∈R.diffuseDomain ∧ Q ℵ₀ then ℵ₀ else if Q 0 then Cardinal.lift (R.atomNumber x) else 0) := by
  classical
  obtain ⟨D⟩ := original_bank_has_fibre_deck P
  let J := {i : P.slots // Q (P.type i)}
  let _ : Countable P.slots := e.injective.countable
  let A (i : J) := P.domain i.1
  have mA : ∀ i,MeasurableSet (A i) := fun i=>P.measurable_domain i.1
  obtain ⟨F,mF,_,dF,cF,sF⟩ := stable_count_partition μ A univ MeasurableSet.univ
  have cov : μ (⋃ n,F n)ᶜ=0 := (compl_eq_univ_sdiff _).symm ▸ cF
  have cert := original_intrinsic_field_of_partition G P D hP Q F mF dF cov sF
  refine ⟨slotField μ A F,mkPrintedLocalCardinalField _ _ cert.1 cert.2.1 cert.2.2.1 cert.2.2.2.1,?_⟩
  apply (countable_slotField_pointwise μ A mA F mF dF cov sF).trans
  apply EventuallyEq.trans _ (templatePointwiseCount_cardinal R Q)
  apply Eventually.of_forall
  intro x
  let L := {i : J // x∈A i}
  let K := {i : R.slots // x∈R.slotDomain i.down.1 ∧ Q (standardObservationSlotType i.down.1)}
  change #L=#K
  let f : L→K := fun i=>⟨e i.1.1,(he i.1.1).1 ▸ i.2,(he i.1.1).2 ▸ i.1.2⟩
  have bi : Bijective f := by
    constructor
    · intro a b v
      exact Subtype.ext (Subtype.ext (e.injective (Subtype.ext_iff.mp v)))
    · intro k
      let i := e.symm k.1
      have pos : Q (P.type i) := by rw [(he i).2,e.apply_symm_apply]; exact k.2.2
      have avail : x∈P.domain i := by rw [(he i).1,e.apply_symm_apply]; exact k.2.1
      exact ⟨⟨⟨i,pos⟩,avail⟩,Subtype.ext (e.apply_symm_apply _)⟩
  exact Cardinal.mk_congr (Equiv.ofBijective f bi)

#print axioms template_source_intrinsic_profile
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u
variable {X : Type*} {S : Type u} [MeasurableSpace X] [MeasurableSpace S]
variable {μ : Measure X} [IsFiniteMeasure μ] {K : Type*} [Nonempty K]
variable {p : S→X} {G : K→Measure S}

theorem template_host_composition (mp : Measurable p) (hm : ∀ i,(G i).map p=μ)
    (b c : Cardinal.{u}→X→Cardinal.{u}) (hb : PrintedExactTypeFields p G μ b)
    (hc : PrintedTailFields p G μ c) :
    (∀ᵐ x∂μ,b 0 x≤c 0 x ∧ (0<c ℵ₀ x→ℵ₀≤c ℵ₀ x) ∧ (c ℵ₀ x=0→c 0 x=b 0 x)) ∧
      ∀ τ κ : Cardinal.{u},τ≤κ→∀ᵐ x∂μ,c κ x≤c τ x := by
  obtain ⟨P,hP⟩ := actual_original_fibre_bank p mp μ G hm
  obtain ⟨D⟩ := original_bank_has_fibre_deck P
  let A := P.domain
  let ty := P.type
  let I := {j : P.slots // ty j=0}
  let B (j : I) := A j.1
  obtain ⟨F,mF,dF,cF,sF,hF⟩ := original_cumulative_fields_admit_common_bank P D hP c hc
  obtain ⟨E,mE,_,dE,cE,sE⟩ := stable_count_partition μ B univ MeasurableSet.univ
  have cov : μ (⋃ n,E n)ᶜ=0 := (compl_eq_univ_sdiff _).symm ▸ cE
  have cert := original_intrinsic_field_of_partition G P D hP (fun κ=>κ=0) E mE dE cov sE
  have hbE : b 0=ᵐ[μ] slotField μ B E := (hb 0).unique _ cert.1 cert.2.1 cert.2.2.1
  have ce : ∀ᵐ x∂μ,x∈⋃ n,E n := by rwa [ae_iff]
  have cf : ∀ᵐ x∂μ,x∈⋃ n,F n := by rwa [ae_iff]
  constructor
  · have pos : ∀ᵐ x∂μ,∀ n m, x∈F n∩E m→μ (F n∩E m)≠0 := by
      refine ae_all_iff.mpr fun n=>ae_all_iff.mpr fun m=>?_
      by_cases h : μ (F n∩E m)=0
      · have ea : ∀ᵐ x∂μ,x∉F n∩E m := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h
        exact ea.mono fun _ hx h'=>False.elim (hx h')
      · exact Eventually.of_forall fun _ _=>h
    filter_upwards [hF 0,hF ℵ₀,hbE,ce,cf,pos] with x h0 hω hB xe xf hp
    obtain ⟨n,xn⟩ := mem_iUnion.mp xf
    obtain ⟨m,xm⟩ := mem_iUnion.mp xe
    let C := F n∩E m
    have mC := (mF n).inter (mE m)
    have pC : μ C≠0 := hp n m ⟨xn,xm⟩
    have e0 : c 0 x=cumulativeCount μ A ty C 0 :=
      (h0.trans (slotField_eq_of_mem μ _ F dF xn)).trans
        ((sF n 0) C inter_subset_left mC pC).symm
    have eω : c ℵ₀ x=cumulativeCount μ A ty C ℵ₀ :=
      (hω.trans (slotField_eq_of_mem μ _ F dF xn)).trans
        ((sF n ℵ₀) C inter_subset_left mC pC).symm
    have eb : b 0 x=patchCount μ B C :=
      (hB.trans (slotField_eq_of_mem μ _ E dE xm)).trans (sE m C inter_subset_right mC pC).symm
    rw [e0,eω,eb]
    let U := positiveSlots μ B C
    let V := positiveSlots μ (fun j : CumulativeSlot ty 0=>A j.1) C
    let W := positiveSlots μ (fun j : CumulativeSlot ty ℵ₀=>A j.1) C
    let emb : U→V := fun j=>⟨⟨j.1.1,bot_le⟩,j.2⟩
    have inj : Injective emb := fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun j : V=>j.1.1) h))
    change #U≤#V ∧ (0<#W→ℵ₀≤#W) ∧ (#W=0→#V=#U)
    refine ⟨Cardinal.mk_le_of_injective inj,?_,?_⟩
    · intro h
      let _ : Nonempty W := Cardinal.mk_ne_zero_iff.mp h.ne'
      let w : W := Classical.choice inferInstance
      have pt : 0<ty w.1.1 := Cardinal.aleph0_pos.trans_le w.1.2
      obtain ⟨f,hf⟩ := P.repeated w.1.1 pt
      let g : ULift.{u} ℕ ↪ W := ⟨fun i=>⟨⟨f i.down,by change ℵ₀≤P.type (f i.down); rw [(hf i.down).2]; exact w.1.2⟩,
        by change μ (C∩P.domain (f i.down))≠0; rw [(hf i.down).1]; exact w.2⟩,fun a b e=>ULift.ext
          (f.injective (congrArg (fun j : W=>j.1.1) e))⟩
      simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0] using Cardinal.mk_le_of_injective g.injective
    · intro z
      let _ : IsEmpty W := Cardinal.mk_eq_zero_iff.mp z
      have surv : Surjective emb := by
        intro j
        have z : ty j.1.1=0 := (homogeneous_type_zero_or_infinite (P.homogeneous j.1.1)).resolve_right
          (fun h=>isEmptyElim (⟨⟨j.1.1,h⟩,j.2⟩ : W))
        exact ⟨⟨⟨j.1.1,z⟩,j.2⟩,Subtype.ext (Subtype.ext rfl)⟩
      exact (Cardinal.mk_congr (Equiv.ofBijective emb ⟨inj,surv⟩)).symm
  · intro τ κ hk
    filter_upwards [hF τ,hF κ,cf] with x hτ hκ hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    rw [hτ,hκ]
    change slotField μ (fun j : CumulativeSlot ty κ=>A j.1) F x≤slotField μ (fun j : CumulativeSlot ty τ=>A j.1) F x
    rw [slotField_eq_of_mem μ _ F dF hn,slotField_eq_of_mem μ _ F dF hn]
    exact cumulativeCount_antitone μ A ty (F n) hk

#print axioms template_host_composition
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u
variable {X Y S : Type u} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
variable {μ : Measure X} [IsFiniteMeasure μ] {γ : Kernel X Y} [IsMarkovKernel γ]
variable [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]
variable {K : Type*} [Nonempty K] {G : K→Measure S} {p : S→X}

theorem template_actual_unrestricted_source_fields (R : StandardObservationAtoms μ γ) :
    ∃ c₁ : Cardinal.{u}→X→Cardinal.{u},
      PrintedTailFields Prod.fst (fun _ : Unit=>μ ⊗ₘ γ) μ c₁ ∧
      ∀ κ,c₁ κ=ᵐ[μ] templateUnrestrictedCount R κ := by
  obtain ⟨P,e,he,hP⟩ := standard_observation_exact_source_bank R
  let G₁ : Unit→Measure (X×Y) := fun _=>μ ⊗ₘ γ
  have eq (w : Measure (X×Y)) (_ : IsFiniteMeasure w) :
      CountablyGeneratedAC G₁ w↔CountablyGeneratedAC P.row w :=
    (CountablyGeneratedAC_const_iff _ _).trans (hP w).symm
  have aux (κ : Cardinal.{u}) := template_source_intrinsic_profile R P e he eq (fun τ=>κ≤τ)
  choose c₁ hc ha using aux
  refine ⟨c₁,hc,?_⟩
  intro κ
  exact (ha κ).trans (Eventually.of_forall fun x=>by rw [templateUnrestrictedCount]; have e : (κ≤(0:Cardinal.{u}))↔κ=0 := nonpos_iff_eq_zero; rw [e]; split <;> split <;> simp_all)

omit [IsMarkovKernel γ] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y] in
theorem template_all_tail_compare_iff (R : StandardObservationAtoms μ γ)
    (mp : Measurable p) (hm : ∀ i,(G i).map p=μ)
    (b c : Cardinal.{u}→X→Cardinal.{u}) (hb : PrintedExactTypeFields p G μ b)
    (hc : PrintedTailFields p G μ c) :
    (∀ κ,∀ᵐ x∂μ,templateUnrestrictedCount R κ x≤c κ x) ↔
      ∀ᵐ x∂μ,c ℵ₀ x=0→R.diffuseMass x=0 ∧ Cardinal.lift (R.atomNumber x)≤b 0 x := by
  have H := template_host_composition mp hm b c hb hc
  constructor
  · intro h
    filter_upwards [h 0,h ℵ₀,H.1] with x h0 hω hh hc0
    have d : x∉R.diffuseDomain := by
      intro hp
      have ee : templateUnrestrictedCount R ℵ₀ x=ℵ₀ := by simp [templateUnrestrictedCount,hp]
      rw [ee,hc0] at hω
      exact Cardinal.aleph0_pos.not_ge hω
    have hd : R.diffuseMass x=0 := le_antisymm (not_lt.mp (show ¬0<R.diffuseMass x from d)) bot_le
    have n : Cardinal.lift (R.atomNumber x)≤c 0 x := by simpa [templateUnrestrictedCount,d] using h0
    exact ⟨hd,(hh.2.2 hc0) ▸ n⟩
  · intro h κ
    have aeω : ∀ᵐ x∂μ,κ≤ℵ₀→c ℵ₀ x≤c κ x := by
      by_cases e : κ≤ℵ₀
      · exact (H.2 κ ℵ₀ e).mono fun _ ux _=>ux
      · exact Eventually.of_forall fun _ h=>False.elim (e h)
    filter_upwards [h,H.1,aeω] with x hx hh hκ
    have cap : Cardinal.lift (R.atomNumber x)≤(ℵ₀ : Cardinal.{u}) := by
      simpa only [StandardObservationAtoms.atomNumber,Cardinal.lift_aleph0] using Cardinal.lift_le.mpr
        (Cardinal.mk_le_aleph0 (α:={n : ℕ // x∈R.domain n}))
    by_cases good : x∈R.diffuseDomain ∧ κ≤ℵ₀
    · rw [templateUnrestrictedCount,ite_eq_left good]
      have hp : 0<c ℵ₀ x := by
        apply pos_iff_ne_zero.mpr
        intro e
        exact (show 0<R.diffuseMass x from good.1).ne' (hx e).1
      exact (hh.2.1 hp).trans (hκ good.2)
    · rw [templateUnrestrictedCount,ite_eq_right good]
      by_cases k0 : κ=0
      · subst κ
        simp only [ite_true]
        by_cases c0 : c ℵ₀ x=0
        · exact ((hx c0).2).trans hh.1
        · exact (cap.trans (hh.2.1 (pos_iff_ne_zero.mpr c0))).trans (hκ bot_le)
      · rw [ite_eq_right k0]
        exact bot_le

theorem printed_standard_observation_unrestricted (R : StandardObservationAtoms μ γ)
    (mp : Measurable p) (hm : ∀ i,(G i).map p=μ)
    (b c : Cardinal.{u}→X→Cardinal.{u}) (hb : PrintedExactTypeFields p G μ b)
    (hc : PrintedTailFields p G μ c) :
    Nonempty (ActualMarkedPositiveSplit (fun _ : Unit=>μ ⊗ₘ γ) G Prod.fst p) ↔
      ∀ᵐ x∂μ,c ℵ₀ x=0→R.diffuseMass x=0 ∧ Cardinal.lift (R.atomNumber x)≤b 0 x := by
  obtain ⟨c₁,hc₁,he₁⟩ := template_actual_unrestricted_source_fields R
  have hm₁ (i : Unit) : ((fun _ : Unit=>μ ⊗ₘ γ) i).map Prod.fst=μ :=
    Measure.fst_compProd μ γ
  rw [← printed_11_4_2_c_iff_split measurable_fst mp μ hm₁ hm c₁ c hc₁ hc,
    ← template_all_tail_compare_iff R mp hm b c hb hc]
  exact ⟨fun h κ=> (he₁ κ).symm.le.trans (h κ),fun h κ=>(he₁ κ).le.trans (h κ)⟩

#print axioms printed_standard_observation_unrestricted
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
noncomputable section
universe u
variable {X Y S : Type u} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
variable {p : S→X}

theorem template_ledger_point_factor [StandardBorelSpace Y] [Nonempty Y]
    {α : Measure (X×Y)} {η : Measure S} [IsFiniteMeasure η]
    (L : PrincipalEventLedger α η) (mp : Measurable p)
    (base : ∀ A : Set X,MeasurableSet A→L.out (Prod.fst⁻¹' A)=η.restrict (p⁻¹' A)) :
    ∃ ψ : S→Y,Measurable ψ ∧ ∀ C : Set (X×Y),MeasurableSet C→
      L.out C=η.restrict ((fun s=>(p s,ψ s))⁻¹' C) := by
  classical
  let q := mapNatBool Y
  have mq : Measurable q := measurable_mapNatBool Y
  let Q : X×Y→X×(ℕ→Bool) := Prod.map id q
  have emb : MeasurableEmbedding Q :=
    MeasurableEmbedding.id.prodMap (mq.measurableEmbedding (injective_mapNatBool Y))
  let E (n : ℕ) : Set (X×Y) := {z | q z.2 n=true}
  have mE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_eq_fun (((measurable_pi_apply n).comp mq).comp measurable_snd) measurable_const
  choose D mD hD using fun n=>L.carried (E n) (mE n)
  let v (s : S) (n : ℕ) : Bool := decide (s∈D n)
  have mv : Measurable v := by
    rw [measurable_pi_iff]
    intro n
    apply measurable_to_bool
    have e : (fun s=>v s n) ⁻¹' {true}=D n := by ext s; simp [v]
    exact e.symm ▸ mD n
  let F : S→X×(ℕ→Bool) := fun s=>(p s,v s)
  have mF : Measurable F := mp.prodMk mv
  let C : Set (Set (X×(ℕ→Bool))) :=
    {U | ∃ A : Set X,MeasurableSet A ∧ U=Prod.fst⁻¹' A} ∪
      {U | ∃ n : ℕ,∃ B : Set Bool,U=(fun z : X×(ℕ→Bool)=>z.2 n)⁻¹' B}
  have gen : MeasurableSpace.generateFrom C=(inferInstance : MeasurableSpace (X×(ℕ→Bool))) := by
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      rintro U (⟨A,mA,rfl⟩|⟨n,B,rfl⟩)
      · exact measurable_fst mA
      · exact ((measurable_pi_apply n).comp measurable_snd) (MeasurableSet.of_discrete)
    · change MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _≤_
      apply sup_le
      · exact fun U h=>MeasurableSpace.measurableSet_generateFrom (Or.inl (by
          obtain ⟨A,mA,e⟩ := h; exact ⟨A,mA,e.symm⟩))
      · rw [MeasurableSpace.pi_eq_generateFrom_projections,MeasurableSpace.comap_generateFrom]
        apply MeasurableSpace.generateFrom_le
        rintro U ⟨V,⟨n,B,_,rfl⟩,rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨n,B,rfl⟩)
  have hpre : ∀ U : Set (X×(ℕ→Bool)),MeasurableSet U→
      L.out (Q⁻¹' U)=η.restrict (F⁻¹' U) := by
    intro U mU
    have mg (V : Set (X×(ℕ→Bool))) (mV : @MeasurableSet _ (MeasurableSpace.generateFrom C) V) :
        MeasurableSet V := by
      apply (MeasurableSpace.generateFrom_le (s:=C) ?_) _ mV
      rintro U (⟨A,mA,rfl⟩|⟨n,B,rfl⟩)
      · exact measurable_fst mA
      · exact ((measurable_pi_apply n).comp measurable_snd) MeasurableSet.of_discrete
    have hU : @MeasurableSet _ (MeasurableSpace.generateFrom C) U := gen.symm ▸ mU
    clear mU
    induction U,hU using MeasurableSpace.generateFrom_induction with
    | hC A h _ =>
      rcases h with ⟨A,hA,rfl⟩|⟨n,B,rfl⟩
      · exact base A hA
      · have t (a : Bool) :
          L.out (Q⁻¹' (fun z : X×(ℕ→Bool)=>z.2 n)⁻¹' {a})=
            η.restrict (F⁻¹' (fun z : X×(ℕ→Bool)=>z.2 n)⁻¹' {a}) := by
          cases a
          · have eQ : Q⁻¹' (fun z : X×(ℕ→Bool)=>z.2 n)⁻¹' {false}=(E n)ᶜ := by
              ext z
              cases h : q z.2 n <;> simp [Q,E,h]
            have eF : F⁻¹' (fun z : X×(ℕ→Bool)=>z.2 n)⁻¹' {false}=(D n)ᶜ := by
              ext z
              simp [F,v]
            rw [eQ,eF]
            exact L.pair_complement (mE n) (mD n) (hD n)
          · have eF : F⁻¹' (fun z : X×(ℕ→Bool)=>z.2 n)⁻¹' {true}=D n := by
              ext z
              simp [F,v]
            exact eF.symm ▸ hD n
        have e : B=∅ ∨ B={false} ∨ B={true} ∨ B=univ := by
          by_cases hf : false∈B <;> by_cases ht : true∈B
          · exact Or.inr (Or.inr (Or.inr (by ext z; cases z <;> simp [hf,ht])))
          · exact Or.inr (Or.inl (by ext z; cases z <;> simp [hf,ht]))
          · exact Or.inr (Or.inr (Or.inl (by ext z; cases z <;> simp [hf,ht])))
          · exact Or.inl (by ext z; cases z <;> simp [hf,ht])
        rcases e with rfl|rfl|rfl|rfl
        · simp [L.empty]
        · exact t false
        · exact t true
        · simp only [preimage_univ,L.top,Measure.restrict_univ]
    | empty => simp [L.empty]
    | compl U hU ih =>
      simp only [preimage_compl]
      exact L.pair_complement (emb.measurable (mg U hU)) (mF (mg U hU)) ih
    | iUnion U hU ih =>
      simp only [preimage_iUnion]
      exact L.union_image _ _ (fun n=>emb.measurable (mg (U n) (hU n))) (fun n=>mF (mg (U n) (hU n))) ih
  let ψ := (mq.measurableEmbedding (injective_mapNatBool Y)).invFun ∘ v
  have mψ := (mq.measurableEmbedding (injective_mapNatBool Y)).measurable_invFun.comp mv
  have good : ∀ᵐ s∂η, F s∈range Q := by
    have e := hpre (range Q) emb.measurableSet_range
    have s : Q⁻¹' range Q=univ := preimage_range Q
    rw [s,L.top] at e
    apply ae_iff.mpr
    change η (F⁻¹' range Q)ᶜ=0
    exact e ▸ (by rw [Measure.restrict_apply (mF emb.measurableSet_range).compl,compl_inter_self,measure_empty])
  have Fq : F=ᵐ[η] Q ∘ (fun s=>(p s,ψ s)) := by
    filter_upwards [good] with s ⟨z,e⟩
    have eh : v s=q z.2 := (congrArg Prod.snd e).symm
    exact Prod.ext rfl (by
      change v s=q ((mq.measurableEmbedding (injective_mapNatBool Y)).invFun (v s))
      rw [eh,(mq.measurableEmbedding (injective_mapNatBool Y)).leftInverse_invFun])
  refine ⟨ψ,mψ,fun C mC=>?_⟩
  have e := hpre (Q '' C) (emb.measurableSet_image.mpr mC)
  rw [emb.injective.preimage_image] at e
  rw [e]
  apply Measure.restrict_congr_set
  filter_upwards [Fq] with s hs
  change (F s∈Q '' C)=( (p s,ψ s)∈C)
  rw [hs,Function.comp_apply]
  exact propext ⟨fun ⟨z,hz,e⟩=>emb.injective e ▸ hz,fun h=>⟨_,h,rfl⟩⟩

variable {K : Type*} {G : K→Measure S}

theorem template_recovery_yields_physical [StandardBorelSpace Y] [Nonempty Y]
    (α : Measure (X×Y)) [IsFiniteMeasure α] (mp : Measurable p)
    (D : ActualMarkedPositiveSplit (fun _ : Unit=>α) G Prod.fst p) :
    ∃ η : Measure S,IsFiniteMeasure η ∧ CountablyGeneratedAC G η ∧
      ∃ ψ : S→Y,Measurable ψ ∧ η.map (fun s=>(p s,ψ s))=α := by
  let M := D.toMarkedBandLatticeArrow
  let W (_ : Unit) := α
  have aα : CountablyGeneratedAC W α := CountablyGeneratedAC.generator W ()
  let η := M.arrow.map α
  let _ : IsFiniteMeasure η := M.arrow.finite α aα
  let L := M.principalLedger measurable_fst mp α aα univ MeasurableSet.univ
  have b (A : Set X) (mA : MeasurableSet A) :
      L.out (Prod.fst⁻¹' A)=(η.restrict univ).restrict (p⁻¹' A) := by
    simpa only [L,η] using
      M.ledger_base_cut measurable_fst mp α aα univ MeasurableSet.univ A mA
  obtain ⟨ψ,mψ,hψ⟩ := template_ledger_point_factor L mp b
  refine ⟨η,inferInstance,M.arrow.mem α aα,ψ,mψ,Measure.ext fun C mC=>?_⟩
  have eq := congrArg (fun v : Measure S=>v univ) (hψ C mC)
  change ((M.arrow.map (α.restrict C)).restrict univ) univ=
    ((η.restrict univ).restrict ((fun s=>(p s,ψ s))⁻¹' C)) univ at eq
  simp only [Measure.restrict_univ] at eq
  rw [M.mass measurable_fst mp _ (aα.mono Measure.restrict_le_self),
    Measure.restrict_apply_univ,Measure.restrict_apply_univ] at eq
  rw [Measure.map_apply (show Measurable (fun s=>(p s,ψ s)) from mp.prodMk mψ) mC]
  exact eq.symm

theorem template_physical_yields_recovery [Nonempty K] [∀ k,IsFiniteMeasure (G k)]
    (α : Measure (X×Y)) [IsFiniteMeasure α] (mp : Measurable p)
    (μ : Measure X) [IsFiniteMeasure μ] (ha : α.map Prod.fst=μ) (hm : ∀ i,(G i).map p=μ)
    (η : Measure S) [IsFiniteMeasure η] (hη : CountablyGeneratedAC G η)
    (ψ : S→Y) (mψ : Measurable ψ) (he : η.map (fun s=>(p s,ψ s))=α) :
    Nonempty (ActualMarkedPositiveSplit (fun _ : Unit=>α) G Prod.fst p) := by
  let f (s : S) := (p s,ψ s)
  have mf : Measurable f := mp.prodMk mψ
  let P (_ : Unit) := α
  let T (_ : Unit) := η
  have mark (j : Unit) : (T j).map p=μ := by
    rw [show T j=η from rfl,← ha,← he,Measure.map_map measurable_fst mf]
    rfl
  let E : (ν : Measure (X×Y)) → [IsFiniteMeasure ν] → Measure S := fun ν _=>physicalFactorLift f η ν
  let D : (ν : Measure S) → [IsFiniteMeasure ν] → Measure (X×Y) := fun ν _=>ν.map f
  have hread : MarkedGlobalPositiveDecoderSpec P T Prod.fst p D := by
    refine ⟨fun ν _ _=>?_,fun ν _ h=>?_,fun _=>he,fun ν ξ _ _=>Measure.map_add _ _ mf,
      fun c ν _=>Measure.map_smul c mf.aemeasurable⟩
    · rw [show D ν=ν.map f from rfl,Measure.map_map measurable_fst mf]
      rfl
    · exact (CountablyGeneratedAC_const_iff _ _).mpr
        (he ▸ ((CountablyGeneratedAC.constant_ac (fun _=>rfl) h).map mf))
  have ac (ν : Measure (X×Y)) (h : CountablyGeneratedAC P ν) : ν≪η.map f :=
    he.symm ▸ (CountablyGeneratedAC_const_iff _ _).mp h
  have hput : MarkedGlobalLinearSectionSpec P T Prod.fst p D E := by
    refine ⟨fun ν _ h=>physicalFactorLift_finite mf _ _ (ac ν h),fun ν _ h=>?_,
      fun ν _ _=>(CountablyGeneratedAC.generator T ()).trans_ac (physicalFactorLift_ac _ _ _),
      fun ν _ h=>physicalFactorLift_readback mf _ _ (ac ν h),fun ν ξ _ _=>physicalFactorLift_add mf _ _ _,
      fun c ν _=>physicalFactorLift_smul mf _ _ _⟩
    exact physicalFactorLift_mark mf _ _ (ac ν h) Prod.fst measurable_fst
  exact marked_section_to_full_split measurable_fst mp (fun _=>ha) hm T (fun _=>hη) hread hput

#print axioms template_recovery_yields_physical
#print axioms template_physical_yields_recovery
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem template_untyped_matching {I J : Type u}
    (D : I→Set X) (A : J→Set X) (mD : ∀ i,MeasurableSet (D i)) (mA : ∀ j,MeasurableSet (A j))
    (F E : ℕ→Set X) (mF : ∀ n,MeasurableSet (F n)) (mE : ∀ n,MeasurableSet (E n))
    (dF : Pairwise (Disjoint on F)) (dE : Pairwise (Disjoint on E))
    (cF : μ (⋃ n,F n)ᶜ=0) (cE : μ (⋃ n,E n)ᶜ=0)
    (sF : ∀ n,StableCount μ D (F n)) (sE : ∀ n,StableCount μ A (E n))
    (ineq : slotField μ D F≤ᵐ[μ] slotField μ A E) :
    Nonempty (TypedCutMatrix μ D A (fun _ _=>True)) := by
  have h (J' : Type u) (B : J'→Set X) (V : Set X) (κ : Cardinal.{u}) :
      cumulativeCount μ B (fun _=>0) V κ=(if κ=0 then patchCount μ B V else 0) := by
    by_cases hh : κ=0
    · subst κ
      rw [ite_eq_left rfl]
      let e : positiveSlots μ (fun j : CumulativeSlot (fun _ : J'=>0) 0=>B j.1) V≃positiveSlots μ B V :=
        ⟨fun j=>⟨j.1.1,j.2⟩,fun j=>⟨⟨j.1,le_rfl⟩,j.2⟩,fun _=>rfl,fun _=>rfl⟩
      exact Cardinal.mk_congr e
    · rw [ite_eq_right hh]
      let _ : IsEmpty (positiveSlots μ (fun j : CumulativeSlot (fun _ : J'=>0) κ=>B j.1) V) :=
        ⟨fun j=>hh (le_antisymm j.1.2 bot_le)⟩
      exact Cardinal.mk_eq_zero _
  have st (J' : Type u) (B : J'→Set X) (V : Set X) (s : StableCount μ B V) :
      StableAllTailCounts μ B (fun _=>0) V := by
    intro κ U hU mU pU
    change cumulativeCount μ B (fun _=>0) U κ=cumulativeCount μ B (fun _=>0) V κ
    rw [h,h,s U hU mU pU]
  have hae (κ : Cardinal.{u}) : ∀ᵐ x∂μ,tailField μ D (fun _=>0) F κ x≤tailField μ A (fun _=>0) E κ x := by
    have q (J' : Type u) (B : J'→Set X) (L : ℕ→Set X) (x : X) :
        tailField μ B (fun _=>0) L κ x=if κ=0 then slotField μ B L x else 0 := by
      classical
      by_cases hi : ∃ n,x∈L n
      · simp only [tailField,slotField,dite_eq_left hi]
        exact h _ _ _ _
      · simp only [tailField,slotField,dite_eq_right hi,ite_self]
    filter_upwards [ineq] with x hx
    rw [q,q]
    split <;> first | exact hx | exact le_rfl
  obtain ⟨C⟩ := cumulative_comparison_has_actual_matching μ D mD (fun _=>0) A mA (fun _=>0)
    F E mF mE dF dE cF cE (fun n=>st _ _ _ (sF n)) (fun n=>st _ _ _ (sE n)) hae
  exact ⟨{C with eligible:=fun _ _ _=>trivial}⟩

variable {I J : Type u} {D : I→Set X} {A : J→Set X}

omit [IsFiniteMeasure μ] in
theorem template_merge_disjoint_type_matches (Q : I→Prop) (R : J→Prop)
    (C₀ : TypedCutMatrix μ (fun i : {i // Q i}=>D i.1) (fun j : {j // R j}=>A j.1) (fun _ _=>True))
    (C₁ : TypedCutMatrix μ (fun i : {i // ¬Q i}=>D i.1) (fun j : {j // ¬R j}=>A j.1) (fun _ _=>True)) :
    Nonempty (TypedCutMatrix μ D A (fun i j=>Q i↔R j)) := by
  classical
  let C (i : I) (j : J) :=
    if hi : Q i then if hj : R j then C₀.cell ⟨i,hi⟩ ⟨j,hj⟩ else ∅
    else if hj : R j then ∅ else C₁.cell ⟨i,hi⟩ ⟨j,hj⟩
  have c₀ (i j) (hi : Q i) (hj : R j) : C i j=C₀.cell ⟨i,hi⟩ ⟨j,hj⟩ := by simp [C,hi,hj]
  have c₁ (i j) (hi : ¬Q i) (hj : ¬R j) : C i j=C₁.cell ⟨i,hi⟩ ⟨j,hj⟩ := by simp [C,hi,hj]
  have z01 (i j) (hi : Q i) (hj : ¬R j) : C i j=∅ := by simp [C,hi,hj]
  have z10 (i j) (hi : ¬Q i) (hj : R j) : C i j=∅ := by simp [C,hi,hj]
  refine ⟨⟨C,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i j
    by_cases hi : Q i <;> by_cases hj : R j
    · exact (c₀ _ _ hi hj).symm ▸ C₀.meas _ _
    · exact (z01 _ _ hi hj).symm ▸ MeasurableSet.empty
    · exact (z10 _ _ hi hj).symm ▸ MeasurableSet.empty
    · exact (c₁ _ _ hi hj).symm ▸ C₁.meas _ _
  · intro i j
    by_cases hi : Q i <;> by_cases hj : R j
    · exact (c₀ _ _ hi hj).symm ▸ C₀.inside _ _
    · exact (z01 _ _ hi hj).symm ▸ empty_subset _
    · exact (z10 _ _ hi hj).symm ▸ empty_subset _
    · exact (c₁ _ _ hi hj).symm ▸ C₁.inside _ _
  · intro i j k ne
    by_cases hi : Q i <;> by_cases hj : R j <;> by_cases hk : R k
    · rw [c₀ _ _ hi hj,c₀ _ _ hi hk]
      exact C₀.row_disjoint _ (fun e=>ne (Subtype.ext_iff.mp e))
    · rw [z01 _ _ hi hk]; simp
    · rw [z01 _ _ hi hj]; simp
    · rw [z01 _ _ hi hj]; simp
    · rw [z10 _ _ hi hj]; simp
    · rw [z10 _ _ hi hj]; simp
    · rw [z10 _ _ hi hk]; simp
    · rw [c₁ _ _ hi hj,c₁ _ _ hi hk]
      exact C₁.row_disjoint _ (fun e=>ne (Subtype.ext_iff.mp e))
  · intro j i k ne
    by_cases hj : R j <;> by_cases hi : Q i <;> by_cases hk : Q k
    · rw [c₀ _ _ hi hj,c₀ _ _ hk hj]
      exact C₀.col_disjoint _ (fun e=>ne (Subtype.ext_iff.mp e))
    · rw [z10 _ _ hk hj]; simp
    · rw [z10 _ _ hi hj]; simp
    · rw [z10 _ _ hi hj]; simp
    · rw [z01 _ _ hi hj]; simp
    · rw [z01 _ _ hi hj]; simp
    · rw [z01 _ _ hk hj]; simp
    · rw [c₁ _ _ hi hj,c₁ _ _ hk hj]
      exact C₁.col_disjoint _ (fun e=>ne (Subtype.ext_iff.mp e))
  · intro i
    by_cases hi : Q i
    · refine ((C₀.row_countable ⟨i,hi⟩).image Subtype.val).mono ?_
      intro j hj
      by_cases hj' : R j
      · exact ⟨⟨j,hj'⟩,(by change (C i j).Nonempty at hj; rwa [c₀ _ _ hi hj'] at hj),rfl⟩
      · exact False.elim (Set.not_nonempty_empty (by change (C i j).Nonempty at hj; rwa [z01 _ _ hi hj'] at hj))
    · refine ((C₁.row_countable ⟨i,hi⟩).image Subtype.val).mono ?_
      intro j hj
      by_cases hj' : R j
      · exact False.elim (Set.not_nonempty_empty (by change (C i j).Nonempty at hj; rwa [z10 _ _ hi hj'] at hj))
      · exact ⟨⟨j,hj'⟩,(by change (C i j).Nonempty at hj; rwa [c₁ _ _ hi hj'] at hj),rfl⟩
  · intro j
    by_cases hj : R j
    · refine ((C₀.col_countable ⟨j,hj⟩).image Subtype.val).mono ?_
      intro i hi
      by_cases hi' : Q i
      · exact ⟨⟨i,hi'⟩,(by change (C i j).Nonempty at hi; rwa [c₀ _ _ hi' hj] at hi),rfl⟩
      · exact False.elim (Set.not_nonempty_empty (by change (C i j).Nonempty at hi; rwa [z10 _ _ hi' hj] at hi))
    · refine ((C₁.col_countable ⟨j,hj⟩).image Subtype.val).mono ?_
      intro i hi
      by_cases hi' : Q i
      · exact False.elim (Set.not_nonempty_empty (by change (C i j).Nonempty at hi; rwa [z01 _ _ hi' hj] at hi))
      · exact ⟨⟨i,hi'⟩,(by change (C i j).Nonempty at hi; rwa [c₁ _ _ hi' hj] at hi),rfl⟩
  · intro i
    by_cases hi : Q i
    · apply measure_mono_null _ (C₀.row_full ⟨i,hi⟩)
      intro x hx
      refine ⟨hx.1,fun hu=>hx.2 ?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨j.1,(c₀ _ _ hi j.2).symm ▸ hj⟩
    · apply measure_mono_null _ (C₁.row_full ⟨i,hi⟩)
      intro x hx
      refine ⟨hx.1,fun hu=>hx.2 ?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨j.1,(c₁ _ _ hi j.2).symm ▸ hj⟩
  · intro i j h
    by_cases hi : Q i <;> by_cases hj : R j
    · simp [hi,hj]
    · exact False.elim (Set.not_nonempty_empty (z01 _ _ hi hj ▸ h))
    · exact False.elim (Set.not_nonempty_empty (z10 _ _ hi hj ▸ h))
    · simp [hi,hj]

#print axioms template_untyped_matching
#print axioms template_merge_disjoint_type_matches
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u
variable {X S W : Type u} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable {K L : Type*} {G : K→Measure S} {H : L→Measure W} {p : S→X} {q : W→X}

def GeneratedTypedBand (p : S→X) (G : K→Measure S) (Q : Cardinal.{u}→Prop) (r : Measure S) : Prop :=
  CountablyGeneratedAC (fun j : IntrinsicGeneratedTypeFamily p G Q=>j.1) r

def TemplateSeparatesTypes (B : ActualMarkedPositiveSplit G H p q) : Prop :=
  (∀ r,GeneratedTypedBand p G (fun κ=>κ=0) r.1→GeneratedTypedBand q H (fun κ=>κ=0) (B.insert r).1) ∧
  (∀ r,GeneratedTypedBand p G (fun κ=>ℵ₀≤κ) r.1→GeneratedTypedBand q H (fun κ=>ℵ₀≤κ) (B.insert r).1)

omit [IsFiniteMeasure μ] in
theorem template_field_inequality_of_transport (Q : Cardinal.{u}→Prop)
    (b c : X→Cardinal.{u})
    (hb : PrintedLocalCardinalField p μ (fun j : IntrinsicGeneratedTypeFamily p G Q=>j.1) b)
    (hc : PrintedLocalCardinalField q μ (fun j : IntrinsicGeneratedTypeFamily q H Q=>j.1) c)
    (B : ActualMarkedPositiveSplit G H p q)
    (hB : ∀ r,GeneratedTypedBand p G Q r.1→GeneratedTypedBand q H Q (B.insert r).1) :
    b≤ᵐ[μ] c := by
  classical
  let V := range b
  let _ : Countable V := hb.countable.to_subtype
  have elig (k : V) : ∀ᵐ x∂μ,k.1≤b x→k.1≤c x := by
    let E := {x | k.1≤b x}
    have hE := hb.largest k.1
    obtain ⟨T,r,hT,hr,dr⟩ := hE.2.1
    let u (j : T) : SourcePositiveL1 G := ⟨r j,(hr j).1,
      (hr j).2.1.of_generators fun i=>i.2.2.1⟩
    have avail : k.1∈actualBandRowSizes q μ (fun j : IntrinsicGeneratedTypeFamily q H Q=>j.1) E :=
      ⟨T,fun j=>(B.insert (u j)).1,hT,fun j=>⟨(B.insert (u j)).2.1,hB (u j) (hr j).2.1,
        (B.insert_mark (u j)).trans (hr j).2.2⟩,fun _ _ ne=>B.insert_singular _ _ (dr ne)⟩
    have zero := (hc.threshold E hE.1 k.1).mp avail
    apply ae_iff.2
    have eq : {x | ¬(k.1≤b x→k.1≤c x)}=E\{x | k.1≤c x} := by
      ext x
      simp only [mem_ofPred_eq,Set.mem_sdiff,E,not_imp]
    exact eq.symm ▸ zero
  filter_upwards [ae_all_iff.mpr elig] with x hx
  exact hx ⟨b x,mem_range_self x⟩ le_rfl

omit [IsFiniteMeasure μ] in
theorem template_exact_coordinate_support (mp : Measurable p)
    (P : OriginalFibreBank p mp μ) (D : OriginalFibreDeck P)
    (hP : ∀ r : Measure S,IsFiniteMeasure r→(CountablyGeneratedAC G r↔CountablyGeneratedAC P.row r)) :
    ∃ M : MarkedPositiveCoordinates G
      (fun i=>productBasePiece μ (D.laws (P.type i)) (P.domain i)) p (fun _=>Prod.fst),
      ∀ (Q : Cardinal.{u}→Prop) (r : SourcePositiveL1 G),
        GeneratedTypedBand p G Q r.1 ↔ ∀ j,¬Q (P.type j)→(M.equiv r).1 j=0 := by
  let ν (i : P.slots) := productBasePiece μ (D.laws (P.type i)) (P.domain i)
  let read (i : P.slots) (x : S) := (p x,D.read (P.type i) ⟨i,rfl⟩ x)
  let C : ActualPrincipalChartBank P.row ν p (fun _=>Prod.fst) :=
    ⟨P.disjoint,read,fun j=>mp.prodMk (D.readable _ _),fun j=>D.complete _ _,fun j=>D.output _ _,
      mp,fun _=>measurable_fst,fun _=>rfl⟩
  let _ : ∀ i,IsFiniteMeasure (P.row i) := P.finite
  obtain ⟨R,eR⟩ := actual_principal_marked_coordinates P.row ν p (fun _=>Prod.fst) C
  let M := MarkedPositiveCoordinates_change_source G P.row hP ν (fun _=>Prod.fst) R
  refine ⟨M,fun Q r=>?_⟩
  let _ := r.2.1
  let A (j : {j : P.slots // Q (P.type j)}) := P.row j.1
  have eq (j : P.slots) : (M.equiv r).1 j=(principalRowPiece P.row r.1 j).map (read j) :=
    eR ((SourcePositiveL1_equiv_same_band G P.row hP) r) j
  have eqBand : CountablyGeneratedAC A r.1 ↔ GeneratedTypedBand p G Q r.1 :=
    intrinsicTypeBand_eq_selected_original_bank G P hP Q r.1
  rw [← eqBand]
  constructor
  · intro h j hj
    have s : (P.row j).MutuallySingular r.1 :=
      (h.singular_of_each (β:=P.row j) fun i=>P.disjoint (fun e : i.1=j=>hj (show Q (P.type j) by rw [← e]; exact i.2))).symm
    have t := s.mono le_rfl
      (show principalRowPiece P.row r.1 j≤r.1 from finiteBandPart_le _ _)
    have z := (Measure.MutuallySingular.self_iff _).mp
      (t.mono_ac (principalRowPiece_AC P.row r.1 j) (Measure.AbsolutelyContinuous.refl _))
    rw [eq,z,Measure.map_zero]
  · intro h
    have s := principalRowPieces_sum P.row P.disjoint r.1 ((hP r.1 r.2.1).mp r.2.2)
    have fin : IsFiniteMeasure (Measure.sum (principalRowPiece P.row r.1)) := s.symm ▸ r.2.1
    rw [← s]
    apply CountablyGeneratedAC.sum_of_finite
    intro j
    by_cases hj : Q (P.type j)
    · exact (CountablyGeneratedAC.generator A ⟨j,hj⟩).trans_ac (principalRowPiece_AC P.row r.1 j)
    · have z := (Measure.map_eq_zero_iff (C.read_measurable j).aemeasurable).1 ((eq j).symm.trans (h j hj))
      rw [z]
      exact CountablyGeneratedAC.zero _

theorem template_slice_physical_matching (mp : Measurable p) (mq : Measurable q)
    (P : OriginalFibreBank p mp μ) (R : OriginalFibreBank q mq μ)
    (PD : OriginalFibreDeck P) (RD : OriginalFibreDeck R)
    (hP : ∀ r : Measure S,IsFiniteMeasure r→(CountablyGeneratedAC G r↔CountablyGeneratedAC P.row r))
    (hR : ∀ r : Measure W,IsFiniteMeasure r→(CountablyGeneratedAC H r↔CountablyGeneratedAC R.row r))
    (Q : Cardinal.{u}→Prop) (b c : X→Cardinal.{u})
    (hb : PrintedLocalCardinalField p μ (fun j : IntrinsicGeneratedTypeFamily p G Q=>j.1) b)
    (hc : PrintedLocalCardinalField q μ (fun j : IntrinsicGeneratedTypeFamily q H Q=>j.1) c)
    (ineq : b≤ᵐ[μ] c) :
    Nonempty (TypedCutMatrix μ (fun i : {i : P.slots // Q (P.type i)}=>P.domain i.1)
      (fun j : {j : R.slots // Q (R.type j)}=>R.domain j.1) (fun _ _=>True)) := by
  let I := {i : P.slots // Q (P.type i)}
  let J := {j : R.slots // Q (R.type j)}
  let A (i : I) := P.domain i.1
  let B (j : J) := R.domain j.1
  obtain ⟨F,mF,_,dF,cF,sF⟩ := stable_count_partition μ A univ MeasurableSet.univ
  obtain ⟨E,mE,_,dE,cE,sE⟩ := stable_count_partition μ B univ MeasurableSet.univ
  have fF : μ (⋃ n,F n)ᶜ=0 := (compl_eq_univ_sdiff _).symm ▸ cF
  have fE : μ (⋃ n,E n)ᶜ=0 := (compl_eq_univ_sdiff _).symm ▸ cE
  have lf := original_intrinsic_field_of_partition G P PD hP Q F mF dF fF sF
  have rf := original_intrinsic_field_of_partition H R RD hR Q E mE dE fE sE
  have a : b=ᵐ[μ] slotField μ A F := hb.unique _ lf.1 lf.2.1 lf.2.2.1
  have b : c=ᵐ[μ] slotField μ B E := hc.unique _ rf.1 rf.2.1 rf.2.2.1
  exact template_untyped_matching A B (fun i=>P.measurable_domain i.1) (fun j=>R.measurable_domain j.1)
    F E mF mE dF dE fF fE sF sE (a.symm.le.trans (ineq.trans b.le))

#print axioms template_exact_coordinate_support
#print axioms template_slice_physical_matching
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Cardinal ENNReal NNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u
variable {X Y S : Type u} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
variable {μ : Measure X} [IsFiniteMeasure μ] {γ : Kernel X Y} [IsMarkovKernel γ]
variable [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]
variable {K : Type*} [Nonempty K] {G : K→Measure S} {p : S→X}

theorem printed_standard_observation_separate_types (R : StandardObservationAtoms μ γ)
    (mp : Measurable p) (hm : ∀ i,(G i).map p=μ)
    (b c : Cardinal.{u}→X→Cardinal.{u}) (hb : PrintedExactTypeFields p G μ b)
    (hc : PrintedTailFields p G μ c) :
    (∃ B : ActualMarkedPositiveSplit (fun _ : Unit=>μ ⊗ₘ γ) G Prod.fst p,TemplateSeparatesTypes B) ↔
      ∀ᵐ x∂μ,Cardinal.lift (R.atomNumber x)≤b 0 x ∧ (0<R.diffuseMass x→0<c ℵ₀ x) := by
  let G₁ : Unit→Measure (X×Y) := fun _=>μ ⊗ₘ γ
  obtain ⟨P,e,he,hP⟩ := standard_observation_exact_source_bank R
  have eq (w : Measure (X×Y)) (_ : IsFiniteMeasure w) :
      CountablyGeneratedAC G₁ w↔CountablyGeneratedAC P.row w :=
    (CountablyGeneratedAC_const_iff _ _).trans (hP w).symm
  obtain ⟨A,hA,ea⟩ := template_source_intrinsic_profile R P e he eq (fun κ=>κ=0)
  obtain ⟨D,hD,ed⟩ := template_source_intrinsic_profile R P e he eq (fun κ=>ℵ₀≤κ)
  have ea : A=ᵐ[μ] fun x=>Cardinal.lift (R.atomNumber x) := ea.trans
    (Eventually.of_forall fun x=>by simp [Cardinal.aleph0_ne_zero])
  have ed : D=ᵐ[μ] fun x=>if x∈R.diffuseDomain then ℵ₀ else 0 :=
    ed.trans (Eventually.of_forall fun x=>by simp [Cardinal.aleph0_pos.not_ge])
  have inferTwo (i : P.slots) : P.type i=0 ∨ P.type i=ℵ₀ := by
    rw [(he i).2]
    rcases (e i).down.1 with n|n
    · exact Or.inl rfl
    · exact Or.inr rfl
  have H := template_host_composition mp hm b c hb hc
  constructor
  · rintro ⟨B,hB⟩
    have ha := template_field_inequality_of_transport (fun κ=>κ=0) A (b 0) hA (hb 0) B hB.1
    have hd := template_field_inequality_of_transport (fun κ=>ℵ₀≤κ) D (c ℵ₀) hD (hc ℵ₀) B hB.2
    filter_upwards [ea,ed,ha,hd] with x ua ud ia id
    refine ⟨ua ▸ ia,fun h=>?_⟩
    have h' : x∈R.diffuseDomain := h
    rw [ud,ite_eq_left h'] at id
    exact Cardinal.aleph0_pos.trans_le id
  · intro h
    have ha : A≤ᵐ[μ] b 0 := by filter_upwards [ea,h] with x ex h; exact ex.symm ▸ h.1
    have hd : D≤ᵐ[μ] c ℵ₀ := by
      filter_upwards [ed,h,H.1] with x ex h hh
      rw [ex]
      by_cases d : x∈R.diffuseDomain
      · rw [ite_eq_left d]; exact hh.2.1 (h.2 d)
      · rw [ite_eq_right d]; exact bot_le
    obtain ⟨T,hT⟩ := actual_original_fibre_bank p mp μ G hm
    obtain ⟨PD⟩ := original_bank_has_fibre_deck P
    obtain ⟨TD⟩ := original_bank_has_fibre_deck T
    obtain ⟨C₀⟩ := template_slice_physical_matching measurable_fst mp P T PD TD eq hT (fun κ=>κ=0)
      A (b 0) hA (hb 0) ha
    obtain ⟨C₁⟩ := template_slice_physical_matching measurable_fst mp P T PD TD eq hT (fun κ=>ℵ₀≤κ)
      D (c ℵ₀) hD (hc ℵ₀) hd
    have test (τ : Cardinal.{u}) (ht : τ=0∨ℵ₀≤τ) : (¬τ=0)↔ℵ₀≤τ :=
      ⟨ht.resolve_left,fun h z=>Cardinal.aleph0_pos.not_ge (z ▸ h)⟩
    have inclP (i : P.slots) : (¬P.type i=0)=(ℵ₀≤P.type i) :=
      propext (test _ ((inferTwo i).imp_right fun e : P.type i=ℵ₀=>e.symm ▸ (le_rfl : (ℵ₀ : Cardinal.{u})≤ℵ₀)))
    have inclT (j : T.slots) : (¬T.type j=0)=(ℵ₀≤T.type j) :=
      propext (test _ (homogeneous_type_zero_or_infinite (T.homogeneous j)))
    have Pf : (fun i=>¬P.type i=0)=(fun i=>ℵ₀≤P.type i) := funext inclP
    have Tf : (fun j=>¬T.type j=0)=(fun j=>ℵ₀≤T.type j) := funext inclT
    have C₁' : TypedCutMatrix μ (fun i : {i : P.slots // ¬P.type i=0}=>P.domain i.1)
        (fun j : {j : T.slots // ¬T.type j=0}=>T.domain j.1) (fun _ _=>True) :=
      Pf.symm ▸ Tf.symm ▸ C₁
    obtain ⟨C⟩ := template_merge_disjoint_type_matches (fun i=>P.type i=0) (fun j=>T.type j=0) C₀ C₁'
    obtain ⟨L,ls⟩ := template_exact_coordinate_support measurable_fst P PD eq
    obtain ⟨M,ms⟩ := template_exact_coordinate_support mp T TD hT
    let ν (i : P.slots) := PD.laws (P.type i)
    let η (j : T.slots) := TD.laws (T.type j)
    let _ : ∀ i,IsProbabilityMeasure (ν i) := fun i=>PD.prob (P.type i)
    let _ : ∀ j,IsProbabilityMeasure (η j) := fun j=>TD.prob (T.type j)
    have proj (i : P.slots) (j : T.slots) (hij : P.type i=0↔T.type j=0) :
        ∃ f : FibreOfCardinal (T.type j)→FibreOfCardinal (P.type i),Measurable f ∧ (η j).map f=ν i := by
      have le : P.type i≤T.type j := by
        rcases inferTwo i with iz|iz
        · rw [iz]; exact bot_le
        · rw [iz]
          exact (test _ (homogeneous_type_zero_or_infinite (T.homogeneous j))).mp
            (fun jz=>Cardinal.aleph0_ne_zero (iz.symm.trans (hij.mpr jz)))
      exact fair_cardinal_projection le (homogeneous_type_zero_or_infinite (P.homogeneous i))
        (η j) (ν i) (TD.fair_on_type _ ⟨⟨j,rfl⟩⟩) (PD.fair_on_type _ ⟨⟨i,rfl⟩⟩)
    obtain ⟨f⟩ := typed_physical_factors_from_eligible C ν η
      (fun i=>Classical.choice (FibreOfCardinal_nonempty (P.type i))) proj
    let ν₀ : SourcePositiveL1 G₁ := ⟨μ ⊗ₘ γ,inferInstance,CountablyGeneratedAC.generator G₁ ()⟩
    obtain ⟨Z,hZ⟩ := actual_marked_positive_split_from_cuts_with_coordinates C f L M ν₀
      (Measure.fst_compProd μ γ)
    refine ⟨Z,?_⟩
    have zlift (i : P.slots) (j : T.slots) :
        physicalFactorLift (Prod.map id (f.read i j)) (productBasePiece μ (η j) (C.cell i j)) 0=0 := by
      let _ : IsFiniteMeasure (productBasePiece μ (η j) (C.cell i j)) :=
        inferInstanceAs (IsFiniteMeasure ((μ.restrict (C.cell i j)).prod (η j)))
      have h := physicalFactorLift_smul (measurable_id.prodMap (f.measurable i j))
        (productBasePiece μ (η j) (C.cell i j)) (0:ℝ≥0) 0
      simpa only [zero_smul] using h
    have support (Q : Cardinal.{u}→Prop)
        (hQ : ∀ i j,(C.cell i j).Nonempty→Q (P.type i)→Q (T.type j)) :
        ∀ r,GeneratedTypedBand Prod.fst G₁ Q r.1→GeneratedTypedBand p G Q (Z.insert r).1 := by
      intro r hr
      apply (ms Q (Z.insert r)).mpr
      intro j hj
      rw [show (M.equiv (Z.insert r)).1 j=typedFamilyInsert C f (L.equiv r).1 j from
        congrArg (fun v=>v j) (hZ r)]
      unfold typedFamilyInsert
      apply Measure.sum_eq_zero.mpr
      intro i
      by_cases hi : Q (P.type i)
      · have zz : C.cell i j=∅ := not_nonempty_iff_eq_empty.mp (fun n=>hj (hQ i j n hi))
        simpa only [zz,preimage_empty,Measure.restrict_empty] using zlift i j
      · rw [(ls Q r).mp hr i hi,Measure.restrict_zero]
        exact zlift i j
    refine ⟨support (fun κ=>κ=0) (fun i j n=>(C.eligible i j n).mp),?_⟩
    apply support (fun κ=>ℵ₀≤κ)
    intro i j n hi
    exact (test _ (homogeneous_type_zero_or_infinite (T.homogeneous j))).mp
      (fun e=>Cardinal.aleph0_pos.not_ge ((C.eligible i j n).mpr e ▸ hi))

#print axioms printed_standard_observation_separate_types
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
noncomputable section
universe u
variable {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} [IsFiniteMeasure μ] {γ : Kernel X Y} [IsMarkovKernel γ]
variable [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]

/-- Intrinsic type zero is exactly the raw atomic carrier, and the positive
type sector is exactly the complementary physically diffuse carrier. -/
theorem standard_observation_actual_parts (R : StandardObservationAtoms μ γ) (w : Measure (X×Y))
    [IsFiniteMeasure w] :
    (GeneratedTypedBand Prod.fst (fun _ : Unit=>μ ⊗ₘ γ) (fun κ=>κ=0) w ↔
      w≪(μ ⊗ₘ γ).restrict (⋃ n,R.graph n)) ∧
    (GeneratedTypedBand Prod.fst (fun _ : Unit=>μ ⊗ₘ γ) (fun κ=>ℵ₀≤κ) w ↔
      w≪(μ ⊗ₘ γ).restrict R.diffuseCarrier) := by
  let nu₀ := μ ⊗ₘ γ
  let G (_ : Unit) := nu₀
  let A := ⋃ n,R.graph n
  let C := R.diffuseCarrier
  have mA : MeasurableSet A := MeasurableSet.iUnion R.measurable_graph
  have mC : MeasurableSet C := R.measurable_diffuseCarrier
  have carried' (v : Measure (X×Y)) {D : Set (X×Y)}
      (ha : v≪nu₀) (hz : v Dᶜ=0) : v≪nu₀.restrict D := by
    have eq : v.restrict D=v := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hz)
    simpa only [eq] using ha.restrict D
  have graphTrace (g : X→Y) (mg : Measurable g) (v : Measure (X×Y))
      (hh : v=(v.map Prod.fst).map (fun x=>(x,g x))) : v (rawGraph g)ᶜ=0 := by
    have mG : MeasurableSet (rawGraph g) := (rawGraphMeasurableEmbedding mg).measurableSet_range
    rw [hh,Measure.map_apply (show Measurable (fun x=>(x,g x)) from measurable_id.prodMk mg) mG.compl]
    have h : (fun x=>(x,g x)) ⁻¹' (rawGraph g)ᶜ=∅ := by
      ext x
      exact iff_of_false (fun hx=>hx ⟨x,rfl⟩) (notMem_empty x)
    rw [h,measure_empty]
  have atom (r : Measure (X×Y)) [IsFiniteMeasure r] (ha : r≪nu₀)
      (h : RelativelyHomogeneous r (OriginalObservableSpace Prod.fst) univ 0) : r≪nu₀.restrict A := by
    have tr : EventTrace Prod.fst r := template_relative_zero_implies_trace (h.2.2 _ subset_rfl h.1 h.2.1)
    obtain ⟨g,mg,hg⟩ := (rawGraphEventTrace_iff_borel_graph r).mp tr
    have z : r C=0 := by
      have mz : MeasurableSet (rawGraph g) := (rawGraphMeasurableEmbedding mg).measurableSet_range
      apply measure_mono_null (t:=(C∩rawGraph g)∪(rawGraph g)ᶜ) ?_ (measure_union_null ?_ (graphTrace g mg r hg))
      · intro x hx
        by_cases h : x∈rawGraph g
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr h
      · apply ha
        have h₀ := template_diffuse_no_graph R mg
        rwa [Measure.restrict_apply mz,inter_comm] at h₀
    exact carried' r ha z
  have diff (r : Measure (X×Y)) [IsFiniteMeasure r] (ha : r≪nu₀) {κ : Cardinal.{u}} (hk : ℵ₀≤κ)
      (h : RelativelyHomogeneous r (OriginalObservableSpace Prod.fst) univ κ) : r≪nu₀.restrict C := by
    have z (n : ℕ) : r (R.graph n)=0 := by
      by_contra! hpos
      let a := r.restrict (R.graph n)
      have a_ac : a≪nu₀.restrict (R.graph n) := ha.restrict _
      have ht := template_atom_relative_zero R n a a_ac (fun e=>hpos (Measure.restrict_eq_zero.mp e))
      have eq := (relativeMeasuredType_restrict r (OriginalObservableSpace Prod.fst)
        (R.measurable_graph n)).trans (h.2.2 _ (subset_univ _) (R.measurable_graph n) hpos)
      exact Cardinal.aleph0_pos.not_ge ((eq.symm.trans (ht.2.2 _ subset_rfl ht.1 ht.2.1)) ▸ hk)
    exact carried' r ha (by simpa only [C,StandardObservationAtoms.diffuseCarrier,compl_compl] using measure_iUnion_null z)
  constructor
  · constructor
    · rintro ⟨J,_,hJ⟩
      apply hJ.trans
      apply Measure.absolutelyContinuous_sum_left
      intro j
      let r := j.1.1
      let _ : IsFiniteMeasure r := j.1.2.1
      obtain ⟨κ,e,h⟩ := j.1.2.2.2
      exact atom r ((CountablyGeneratedAC_const_iff _ _).mp j.1.2.2.1) (e ▸ h)
    · intro h
      have pieces := Measure.restrict_iUnion (μ:=w) R.graphs_disjoint R.measurable_graph
      have wA : w.restrict A=w := by
        apply Measure.restrict_eq_self_of_ae_mem
        apply ae_iff.mpr
        change w Aᶜ=0
        exact h (show (nu₀.restrict A) Aᶜ=0 by rw [Measure.restrict_apply mA.compl,compl_inter_self,measure_empty])
      have eq : Measure.sum (fun n=>w.restrict (R.graph n))=w := pieces.symm.trans wA
      have fin : IsFiniteMeasure (Measure.sum (fun n=>w.restrict (R.graph n))) := eq.symm ▸ inferInstance
      rw [GeneratedTypedBand,← eq]
      apply CountablyGeneratedAC.sum_of_finite
      intro n
      let r := w.restrict (R.graph n)
      change CountablyGeneratedAC (fun j : IntrinsicGeneratedTypeFamily Prod.fst G (fun κ=>κ=0)=>j.1) r
      by_cases h0 : r=0
      · rw [h0]; exact CountablyGeneratedAC.zero _
      · have ac : r≪nu₀.restrict (R.graph n) :=
          ((h.trans Measure.restrict_le_self.absolutelyContinuous).restrict _)
        let i : IntrinsicGeneratedTypeFamily Prod.fst G (fun κ=>κ=0) :=
          ⟨r,inferInstance,(CountablyGeneratedAC_const_iff _ _).mpr
            (ac.trans Measure.restrict_le_self.absolutelyContinuous),0,rfl,template_atom_relative_zero R n r ac h0⟩
        exact CountablyGeneratedAC.generator (fun j : IntrinsicGeneratedTypeFamily Prod.fst G (fun κ=>κ=0)=>j.1) i
  · constructor
    · rintro ⟨J,_,hJ⟩
      apply hJ.trans
      apply Measure.absolutelyContinuous_sum_left
      intro j
      let r := j.1.1
      let _ : IsFiniteMeasure r := j.1.2.1
      obtain ⟨κ,e,h⟩ := j.1.2.2.2
      exact diff r ((CountablyGeneratedAC_const_iff _ _).mp j.1.2.2.1) e h
    · intro h
      by_cases h0 : w=0
      · exact h0.symm ▸ CountablyGeneratedAC.zero _
      · let j : IntrinsicGeneratedTypeFamily Prod.fst G (fun κ=>ℵ₀≤κ) :=
          ⟨w,inferInstance,(CountablyGeneratedAC_const_iff _ _).mpr
            (h.trans Measure.restrict_le_self.absolutelyContinuous),ℵ₀,le_rfl,
            template_diffuse_relative_countable R w h h0⟩
        exact CountablyGeneratedAC.generator (fun j : IntrinsicGeneratedTypeFamily Prod.fst G (fun κ=>ℵ₀≤κ)=>j.1) j

#print axioms standard_observation_actual_parts
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Cardinal ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry
noncomputable section
universe u
variable {X Y S : Type u} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
variable {μ : Measure X} [IsFiniteMeasure μ] {γ : Kernel X Y} [IsMarkovKernel γ]
variable [StandardBorelSpace Y] [Nonempty Y]
variable {K : Type*} [Nonempty K] {G : K→Measure S} {p : S→X}

/-- The literal point-atom count (no chosen enumeration occurs in this definition). -/
def standardObservationAtomCount (γ : Kernel X Y) (x : X) : Cardinal.{u} :=
  #{y : Y // 0<γ x {y}}

/-- Mass of the literal non-atom part of the conditional probability. -/
def standardObservationDiffuseMass (γ : Kernel X Y) (x : X) : ℝ≥0∞ :=
  γ x {y : Y | γ x {y}=0}

/-- Corollary 11.4.4, Standard observations, label geo:c:template.
The ambient base and host carry arbitrary measurable structures. The
standard-Borel assumption is only on the nonempty outcome space. -/
theorem printed_standard_observations (mp : Measurable p)
    (hm : ∀ i,(G i).map p=μ)
    (b c : Cardinal.{u}→X→Cardinal.{u}) (hb : PrintedExactTypeFields p G μ b)
    (hc : PrintedTailFields p G μ c) :
    (Nonempty (ActualMarkedPositiveSplit (fun _ : Unit=>μ ⊗ₘ γ) G Prod.fst p) ↔
      ∀ᵐ x∂μ,c ℵ₀ x=0→standardObservationDiffuseMass γ x=0 ∧ standardObservationAtomCount γ x≤b 0 x) ∧
    ((∃ B : ActualMarkedPositiveSplit (fun _ : Unit=>μ ⊗ₘ γ) G Prod.fst p,TemplateSeparatesTypes B) ↔
      ∀ᵐ x∂μ,standardObservationAtomCount γ x≤b 0 x ∧
        (0<standardObservationDiffuseMass γ x→0<c ℵ₀ x)) ∧
    (Nonempty (ActualMarkedPositiveSplit (fun _ : Unit=>μ ⊗ₘ γ) G Prod.fst p) ↔
      ∃ η∈actualLiftSet G p μ,∃ ψ : S→Y,Measurable ψ ∧ η.map (fun s=>(p s,ψ s))=μ ⊗ₘ γ) := by
  obtain ⟨R⟩ := standard_observation_atoms_exists (μ:=μ) (γ:=γ)
  have hN : (fun x=>Cardinal.lift (R.atomNumber x))=ᵐ[μ] standardObservationAtomCount γ :=
    R.atomNumber_correct
  have hD : R.diffuseMass=ᵐ[μ] standardObservationDiffuseMass γ :=
    R.diffuseMass_correct
  have u := printed_standard_observation_unrestricted R mp hm b c hb hc
  have d := printed_standard_observation_separate_types R mp hm b c hb hc
  refine ⟨u.trans ?_,d.trans ?_,?_⟩
  · constructor <;> intro h <;> filter_upwards [h,hN,hD] with x hx hn hd
    · simpa only [← hn,← hd] using hx
    · simpa only [hn,hd] using hx
  · constructor <;> intro h <;> filter_upwards [h,hN,hD] with x hx hn hd
    · simpa only [← hn,← hd] using hx
    · simpa only [hn,hd] using hx
  · constructor
    · rintro ⟨B⟩
      obtain ⟨η,fin,mem,ψ,mψ,eq⟩ := template_recovery_yields_physical (μ ⊗ₘ γ) mp B
      have marked : η.map p=μ := by
        rw [← Measure.fst_compProd μ γ,← eq,
          show (η.map fun s=>(p s,ψ s)).fst=(η.map fun s=>(p s,ψ s)).map Prod.fst from rfl,
          Measure.map_map measurable_fst (mp.prodMk mψ)]
        rfl
      exact ⟨η,⟨fin,mem,marked⟩,ψ,mψ,eq⟩
    · rintro ⟨η,hmη,ψ,mψ,eq⟩
      let _ := hmη.1
      let _ : ∀ i,IsFiniteMeasure (G i) := fun i=>measure_solidHull_finite mp (hm i).le
      exact template_physical_yields_recovery _ mp μ (Measure.fst_compProd μ γ) hm η hmη.2.1 ψ mψ eq

#print axioms printed_standard_observations
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
