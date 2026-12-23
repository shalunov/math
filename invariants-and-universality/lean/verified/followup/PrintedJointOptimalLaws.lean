module
public import PrintedSimultaneousImprovement
import all PrintedSimultaneousImprovement
public import MeasureGeometry
public import Solution
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
@[expose] public section
open Function MeasureTheory Filter Set Topology MeasurableSpace ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory
namespace InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsAndUniversality.MeasureGeometry
noncomputable section

section EssentialBand
variable {W : Type*} [MeasurableSpace W]

theorem positive_density_carrier_controls_both
    (T q : Measure W) [IsFiniteMeasure T] [IsFiniteMeasure q] (ac : q≪T) :
    ∃ A : Set W,MeasurableSet A ∧ T.restrict A≪q ∧ q Aᶜ=0 := by
  let f := q.rnDeriv T
  have mf : Measurable f := Measure.measurable_rnDeriv _ _
  have eq : T.withDensity f=q := Measure.withDensity_rnDeriv_eq _ _ ac
  let A := {w | f w≠0}
  have mA : MeasurableSet A := (measurableSet_eq_fun mf measurable_const).compl
  refine ⟨A,mA,?_,?_⟩
  · intro s hs
    let U := toMeasurable q s
    have mU : MeasurableSet U := measurableSet_toMeasurable _ _
    have z : q U=0 := (measure_toMeasurable _).trans hs
    have ll : (∫⁻ w in U,f w ∂T)=0 := by rwa [← withDensity_apply _ mU,eq]
    have hz := (lintegral_eq_zero_iff mf).1 ll
    have zz : (T.restrict U) A=0 := ae_iff.1 hz
    apply measure_mono_null (subset_toMeasurable q s)
    rw [Measure.restrict_apply mU,inter_comm,← Measure.restrict_apply mA]
    exact zz
  · rw [← eq,withDensity_apply _ mA.compl]
    exact lintegral_eq_zero_of_ae_eq_zero
      ((ae_restrict_mem mA.compl).mono fun _ h=>not_not.1 h)

set_option maxHeartbeats 1000000 in
theorem finite_control_band_component
    (B : PositiveFiniteBand W) (p : Measure W) [IsFiniteMeasure p] (pB : p∈B.laws)
    (T : Measure W) [IsFiniteMeasure T] :
    ∃ U : Set W,MeasurableSet U ∧ T.restrict U∈B.laws ∧
      ∀ q∈B.laws,IsFiniteMeasure q → q≪T → q≪T.restrict U := by
  classical
  let I := {A : Set W // MeasurableSet A ∧ T.restrict A∈B.laws}
  have zB : (0 : Measure W)∈B.laws := B.ac p pB inferInstance 0 inferInstance (by simp)
  let z : I := ⟨∅,MeasurableSet.empty,by simpa only [Measure.restrict_empty] using zB⟩
  obtain ⟨J,hJ,hcover⟩ := finiteMeasure_countable_essential_cover T
    (fun i : I=>i.val) (fun i=>i.property.1)
  let : Countable J := hJ.to_subtype
  let : Encodable J := Encodable.ofCountable J
  let s (n : ℕ) : I := ((Encodable.decode (α:=J) n).map Subtype.val).getD z
  let L (n : ℕ) := (s n).val
  have ml (n : ℕ) : MeasurableSet (L n) := (s n).property.1
  let U := ⋃ n,L n
  have mU : MeasurableSet U := MeasurableSet.iUnion ml
  have hU : (⋃ j : J, j.val.val)⊆U := by
    intro x hx
    obtain ⟨j,hx⟩ := mem_iUnion.1 hx
    apply mem_iUnion.2
    refine ⟨Encodable.encode j,?_⟩
    simpa only [L,s,Encodable.encodek,Option.map_some,Option.getD_some] using hx
  let P (n : ℕ) := T.restrict (disjointed L n)
  have eP : Measure.sum P=T.restrict U := by
    ext V mV
    rw [Measure.sum_apply _ mV,Measure.restrict_apply mV]
    simp_rw [P,Measure.restrict_apply mV]
    rw [← measure_iUnion]
    · congr 1
      rw [← inter_iUnion, iUnion_disjointed]
    · intro i j hij
      exact (disjoint_disjointed L hij).mono inter_subset_right inter_subset_right
    · exact fun n=>mV.inter (MeasurableSet.disjointed ml n)
  have pB' (n : ℕ) : P n∈B.laws := by
    refine B.ac _ (s n).property.2 inferInstance _ inferInstance
      (Measure.absolutelyContinuous_of_le ?_)
    exact Measure.restrict_mono_set _ (disjointed_subset L n)
  have UB : T.restrict U∈B.laws :=
    eP ▸ B.sum_mem P pB' (eP.symm ▸ inferInstanceAs (IsFiniteMeasure (T.restrict U)))
  refine ⟨U,mU,UB,?_⟩
  intro q hq qf ac
  let := qf
  obtain ⟨A,mA,ta,qa⟩ := positive_density_carrier_controls_both T q ac
  let a : I := ⟨A,mA,B.ac _ hq qf _ inferInstance ta⟩
  have m0 : T (A\U)=0 := measure_mono_null (show A\U ⊆ a.val\(⋃ j : J, j.val.val) from fun _ h=>⟨h.1,fun k=>h.2 (hU k)⟩) (hcover a)
  have qu : q ((A\U)∪Aᶜ)=0 := measure_union_null (ac m0) qa
  have q0 : q Uᶜ=0 := measure_mono_null (fun x hx=>by
    by_cases hh : x∈A
    · exact Or.inl ⟨hh,hx⟩
    · exact Or.inr hh) qu
  have h := ac.restrict U
  have hh : ∀ᵐ x ∂q,x∈U := ae_iff.2 q0
  rwa [Measure.restrict_eq_self_of_ae_mem hh] at h

end EssentialBand
#print axioms finite_control_band_component
end
end InvariantsUniversality.Transport.JointOptimalLaws

@[expose] public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal
namespace InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
variable {W A Z I : Type*} [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace Z]

def finiteTrace [CountablyGenerated W] (f : Finset ℕ) : Set W :=
  ⋂ n : (f : Set ℕ), natGeneratingSequence W n.val

theorem finiteTrace_mem [CountablyGenerated W] (f : Finset ℕ) (w : W) :
    w∈finiteTrace f ↔ ∀ n∈f,w∈natGeneratingSequence W n := by
  simp only [finiteTrace,mem_iInter,Subtype.forall,Finset.mem_coe]

theorem finiteTrace_measurable [CountablyGenerated W] (f : Finset ℕ) :
    MeasurableSet (finiteTrace (W:=W) f) :=
  MeasurableSet.iInter fun n=>measurableSet_natGeneratingSequence n.val

theorem finiteTrace_determines [CountablyGenerated W] (p q : Measure W) [IsFiniteMeasure p]
    (h : ∀ f : Finset ℕ,p (finiteTrace f)=q (finiteTrace f)) : p=q := by
  classical
  let C := range (finiteTrace (W:=W))
  have ge : (‹MeasurableSpace W›)=generateFrom C := by
    apply le_antisymm
    · rw [← generateFrom_natGeneratingSequence W]
      apply generateFrom_mono
      rintro _ ⟨n,rfl⟩
      refine ⟨{n},?_⟩
      ext w
      simp [finiteTrace_mem]
    · apply generateFrom_le
      rintro _ ⟨f,rfl⟩
      exact finiteTrace_measurable _
  have hp : IsPiSystem C := by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ _
    refine ⟨f∪g,?_⟩
    ext w
    simp only [finiteTrace_mem,Finset.mem_union,mem_inter_iff]
    exact ⟨fun h=>⟨fun n hn=>h n (Or.inl hn),fun n hn=>h n (Or.inr hn)⟩,
      fun h n hn=>hn.elim (h.1 n) (h.2 n)⟩
  apply ext_of_generate_finite C ge hp
  · rintro _ ⟨f,rfl⟩
    exact h f
  · have h0 := h ∅
    have e : finiteTrace (W:=W) ∅=univ := by ext w; simp [finiteTrace_mem]
    rwa [e] at h0

structure BorelRelCopy (L : Setoid Z) (P : Setoid A) where
  run : Z→A
  b : Measurable run
  rel : ∀ x y, P.r (run x) (run y) ↔ L.r x y

def PrimeToEquality (L : Setoid Z) : Prop :=
  ∀ c : Z→FairTape,Measurable c → (∀ x y,L.r x y→c x=c y) →
    ∃ e : BorelRelCopy L L,∀ x y,c (e.run x)=c (e.run y)

section Joint
variable (Y : I→Type*) [∀ i,MeasurableSpace (Y i)] (H : ∀ i,Setoid (Y i))
variable (P : Setoid A) (L : Setoid Z)

structure Observation where
  eval : ∀ i,A→Y i
  b : ∀ i,Measurable (eval i)
  respects : ∀ i x y,P.r x y → (H i).r (eval i x) (eval i y)

def JointFiberCarries : Prop :=
  ∀ f : Observation Y H P, ∃ r : BorelRelCopy L P,
    ∀ i x y,(H i).r (f.eval i (r.run x)) (f.eval i (r.run y))

variable (W0 : I→Type*) [∀ i,MeasurableSpace (W0 i)]
  (Q : ∀ i,Set (Measure (W0 i))) (S : ∀ i,Set (A×W0 i))

def JointFixedOptimal : Prop :=
  ∃ r : BorelRelCopy L P, ∃ p : ∀ i,Measure (W0 i),
    (∀ i,p i∈Q i) ∧ ∀ i z,(p i) (JointSection (S i) (r.run z)) =
      ⨆ q : Q i,q.val (JointSection (S i) (r.run z))

section
variable [Countable I] [∀ i, CountablyGenerated (W0 i)]

/-- The actual compact-law tuple, placed on one common source copy;
requires no selections of controls across observation classes. -/
theorem fixed_optimum_of_local_invariant_optima
    (prime : PrimeToEquality L) (fiber : JointFiberCarries Y H P L)
    (f : Observation Y H P) (p0 : ∀ i,Measure (W0 i)) (p0Q : ∀ i,p0 i∈Q i)
    (pProb : ∀ i (p : Measure (W0 i)),p∈Q i → p univ=1)
    (loc : ∀ (r : BorelRelCopy L P),
      (∀ i x y,(H i).r (f.eval i (r.run x)) (f.eval i (r.run y))) →
      ∀ i,∃ k : Kernel Z (W0 i), (∀ z,k z∈Q i) ∧
        (∀ x y,L.r x y → k x=k y) ∧ ∀ z,k z (JointSection (S i) (r.run z)) =
          ⨆ q : Q i,q.val (JointSection (S i) (r.run z))) :
    JointFixedOptimal P L W0 Q S := by
  classical
  obtain ⟨r,rf⟩ := fiber f
  by_cases hz : Nonempty Z
  · obtain ⟨z0⟩ := hz
    choose k vk ik ok using loc r rf
    let M := I×Finset ℕ→ℝ≥0∞
    let obs (x : Z) : M := fun s=>(k s.1 x) (finiteTrace (W:=W0 s.1) s.2)
    have mb : Measurable obs := measurable_pi_iff.2 fun u =>
      (k u.1).measurable_coe (finiteTrace_measurable u.2)
    obtain ⟨code,mc,ic⟩ := measurable_injection_nat_bool_of_countablySeparated M
    obtain ⟨e,he⟩ := prime (code∘obs) (mc.comp mb) (fun x y h=>by
      apply congrArg code
      funext u
      change k u.1 x (finiteTrace u.2)=k u.1 y (finiteTrace u.2)
      rw [ik u.1 x y h])
    let re : BorelRelCopy L P :=
      ⟨r.run∘e.run,r.b.comp e.b,fun x y=>(r.rel _ _).trans (e.rel _ _)⟩
    let p (i : I) := k i (e.run z0)
    refine ⟨re,p,fun i=>vk i _,?_⟩
    intro i z
    have eq₁ := ic (he z0 z)
    have eq₂ (s : Finset ℕ) : (p i) (finiteTrace s)=k i (e.run z) (finiteTrace s) :=
      congrFun eq₁ (i,s)
    have pp : IsFiniteMeasure (p i) := ⟨(pProb _ _ (vk i _)).trans_lt ENNReal.one_lt_top⟩
    change p i (JointSection (S i) (r.run (e.run z)))=_
    rw [finiteTrace_determines _ _ eq₂]
    exact ok i (e.run z)
  · exact ⟨r,p0,p0Q,fun _ z=>(hz ⟨z⟩).elim⟩

end
end Joint
#print axioms fixed_optimum_of_local_invariant_optima
end
end InvariantsUniversality.Transport.JointOptimalLaws

@[expose] public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v

section LiftedControl
variable {A Z W : Type*} [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace W]
variable {P : Setoid A} {L : Setoid Z}

def pullSuccess (S : Set (A×W)) (r : BorelRelCopy L P) : Set (Z×W) :=
  (fun z : Z×W=>(r.run z.1,z.2)) ⁻¹' S

theorem pullSuccess_measurable (S : Set (A×W)) (mS : MeasurableSet S)
    (r : BorelRelCopy L P) : MeasurableSet (pullSuccess S r) :=
  ((r.b.comp measurable_fst).prodMk measurable_snd) mS

omit [MeasurableSpace W] in
theorem pullSuccess_section (S : Set (A×W)) (r : BorelRelCopy L P) (z : Z) :
    JointSection (pullSuccess S r) z=JointSection S (r.run z) := by
  ext w
  simp only [JointSection,pullSuccess,mem_ofPred_eq,mem_preimage]

omit [MeasurableSpace W] in
theorem pullSuccess_invariant (S : Set (A×W))
    (hS : ∀ ⦃a b⦄,P.r a b → JointSection S a=JointSection S b)
    (r : BorelRelCopy L P) {x y : Z} (e : L.r x y) :
    JointSection (pullSuccess S r) x=JointSection (pullSuccess S r) y :=
  by simpa only [pullSuccess_section] using hS ((r.rel _ _).2 e)

end LiftedControl

theorem section_pullback_output {A V W : Type*} (S : Set (A×W)) (d : V→W) (a : A) :
    JointSection ((fun z : A×V=>(z.1,d z.2)) ⁻¹' S) a=d ⁻¹' JointSection S a := by
  ext w
  simp [JointSection,mem_preimage]

/-- One actual experiment together with its proved local controlled
production rule; the three constructors below have the original
physical bands and marginal budgets. -/
structure LocalExperiment (A : Type u) [MeasurableSpace A] (P : Setoid A) where
  Space : Type v
  [mSpace : MeasurableSpace Space]
  [cSpace : CountablyGenerated Space]
  Q : Set (Measure Space)
  S : Set (A×Space)
  p₀ : Measure Space
  p₀Q : p₀∈Q
  prob : ∀ q∈Q,q univ=1
  localSolve : ∀ (Z : Type u) [MeasurableSpace Z] (L : Setoid Z) (r : BorelRelCopy L P)
    (T : Measure Space) [IsFiniteMeasure T],
      ∃ k : Kernel Z Space, (∀ z,k z∈Q) ∧ (∀ x y,L.r x y → k x=k y) ∧
        ∀ z q, q∈Q → q.restrict (JointSection S (r.run z)) ≪ T →
          q (JointSection S (r.run z)) ≤ k z (JointSection S (r.run z))

attribute [instance] LocalExperiment.mSpace LocalExperiment.cSpace

variable {A : Type u} [MeasurableSpace A] (P : Setoid A)
variable {X Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

@[reducible] def firstMarginalBandExperiment
    (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,P.r a b → JointSection S a=JointSection S b)
    (B : PositiveNormClosedMeasureIdeal (X×Y)) (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Measure (X×Y)) [IsFiniteMeasure p] (pB : p∈B.laws) (pμ : p.fst=μ) :
    LocalExperiment A P := by
  let BB : PositiveFiniteBand (X×Y) := ⟨B.laws,B.mem_of_ac,B.add_mem,B.mem_of_countable_sum⟩
  let Q : Set (Measure (X×Y)) := {p | p.fst=μ ∧ p∈BB.laws}
  have cb : p∈BB.laws := pB
  have isProb (q : Measure (X×Y)) (h : q∈Q) : q univ=1 := by
    change q.fst=μ ∧ q∈BB.laws at h
    rw [← Measure.fst_univ,h.1,measure_univ]
  refine {
    Space := X×Y
    mSpace := inferInstance
    cSpace := inferInstance
    Q := Q
    S := S
    p₀ := p
    p₀Q := ⟨pμ,cb⟩
    prob := isProb
    localSolve := ?_ }
  intro Z _ L r T tF
  obtain ⟨U,mU,uB,cmp⟩ := finite_control_band_component BB p cb T
  let T0 := T.restrict U
  let : IsFiniteMeasure T0 := inferInstanceAs (IsFiniteMeasure (T.restrict U))
  obtain ⟨k,kv,ki,ks⟩ := simultaneous_improvement_fixed_first_in_band L (pullSuccess S r)
    (pullSuccess_measurable S mS r) (fun {_ _} e=>pullSuccess_invariant S hS r e)
    (Kernel.const Z T0) (fun _=>inferInstance) (fun {_ _} _=>by rw [Kernel.const_apply,Kernel.const_apply]) BB (fun _=>uB) μ p cb pμ
  refine ⟨k,kv,ki,?_⟩
  intro z q qB aq
  have fq : IsFiniteMeasure q := ⟨(isProb q qB).trans_lt ENNReal.one_lt_top⟩
  let := fq
  have fb : IsFiniteMeasure (q.restrict (JointSection S (r.run z))) := inferInstance
  have mb := BB.ac _ qB.2 fq _ fb Measure.restrict_le_self.absolutelyContinuous
  have ct : q.restrict (JointSection S (r.run z))≪T0 :=
    cmp (q.restrict (JointSection S (r.run z))) mb fb aq
  simpa only [pullSuccess_section] using ks z q qB.1
    (by simpa only [pullSuccess_section,Kernel.const_apply] using ct)

def twoMarginalExperiment
    (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,P.r a b → JointSection S a=JointSection S b)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : ∀ a,physicalRepairDepth (JointSection S a)≠∞) :
    LocalExperiment A P := by
  let Q : Set (Measure (X×Y)) := {q | q.fst=μ ∧ q.snd=ν}
  have qp (q : Measure (X×Y)) (h : q∈Q) : q univ=1 := by
    change q.fst=μ ∧ q.snd=ν at h
    rw [← Measure.fst_univ,h.1,measure_univ]
  refine {
    Space := X×Y
    mSpace := inferInstance
    cSpace := inferInstance
    Q := Q
    S := S
    p₀ := μ.prod ν
    p₀Q := ⟨Measure.fst_prod,Measure.snd_prod⟩
    prob := qp
    localSolve := ?_ }
  intro Z _ L r T tF
  obtain ⟨k,kv,ki,ks⟩ := simultaneous_improvement_two_marginals L (pullSuccess S r)
    (pullSuccess_measurable S mS r) (fun {_ _} e=>pullSuccess_invariant S hS r e)
    (Kernel.const Z T) (fun _=>inferInstance) (fun {_ _} _=>by rw [Kernel.const_apply,Kernel.const_apply]) μ ν (fun a=>by simpa only [pullSuccess_section] using hd (r.run a))
  refine ⟨k,kv,ki,?_⟩
  intro z q hq ac
  simpa only [pullSuccess_section] using ks z q hq.1 hq.2
    (by simpa only [pullSuccess_section,Kernel.const_apply] using ac)

@[reducible] def fairDifferenceExperiment
    (S : Set (A×FairTape)) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,P.r a b → JointSection S a=JointSection S b) :
    LocalExperiment A P := by
  let R := (fun z : A×(FairTape×FairTape)=>(z.1,xorDifference z.2)) ⁻¹' S
  let Q : Set (Measure (FairTape×FairTape)) := {q | q.fst=fair ℕ ∧ q.snd=fair ℕ}
  have qp (q : Measure (FairTape×FairTape)) (h : q∈Q) : q univ=1 := by
    change q.fst=fair ℕ ∧ q.snd=fair ℕ at h
    rw [← Measure.fst_univ,h.1,measure_univ]
  refine {
    Space := FairTape×FairTape
    mSpace := inferInstance
    cSpace := inferInstance
    Q := Q
    S := R
    p₀ := (fair ℕ).prod (fair ℕ)
    p₀Q := ⟨Measure.fst_prod,Measure.snd_prod⟩
    prob := qp
    localSolve := ?_ }
  intro Z _ L r T tF
  obtain ⟨k,kv,ki,ks⟩ := simultaneous_improvement_fair_difference L (pullSuccess S r)
    (pullSuccess_measurable S mS r) (fun {_ _} e=>pullSuccess_invariant S hS r e)
    ((Kernel.const Z T) : Kernel Z (FairTape×FairTape)) (fun _=>inferInstance) (fun {_ _} _=>by rw [Kernel.const_apply,Kernel.const_apply])
  refine ⟨k,kv,ki,?_⟩
  intro z q hq ac
  have e : JointSection R (r.run z)=xorDifference ⁻¹' JointSection S (r.run z) :=
    section_pullback_output S xorDifference (r.run z)
  rw [e] at ac ⊢
  simpa only [pullSuccess_section] using ks z q hq.1 hq.2
    (by simpa only [pullSuccess_section,Kernel.const_apply] using ac)

end
end InvariantsUniversality.Transport.JointOptimalLaws

@[expose] public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u v w
variable {A Z : Type u} {I : Type*} [Countable I] [MeasurableSpace A] [MeasurableSpace Z]
variable (Y : I→Type w) [∀ i,MeasurableSpace (Y i)] (H : ∀ i,Setoid (Y i))
variable (P : Setoid A) (L : Setoid Z)
variable (f : Observation Y H P)

def FibreControls (tasks : I→ LocalExperiment.{u,v} A P) : Prop :=
  ∀ i (y : Y i), ∃ T : Measure (tasks i).Space, IsFiniteMeasure T ∧
    ∀ a, (H i).r (f.eval i a) y →
      let R := JointSection (tasks i).S a
      let controlled := {q : (tasks i).Q // q.val.restrict R≪T}
      Nonempty controlled ∧
      (⨆ q : (tasks i).Q,q.val R)=(⨆ q : controlled,q.val.val R)

theorem printed_joint_optimal_laws_sufficient
    (prime : PrimeToEquality L) (fibres : JointFiberCarries Y H P L)
    (tasks : I→LocalExperiment.{u,v} A P)
    (control : FibreControls Y H P f tasks) :
    JointFixedOptimal P L (fun i=>(tasks i).Space) (fun i=>(tasks i).Q) (fun i=>(tasks i).S) := by
  apply fixed_optimum_of_local_invariant_optima Y H P L (fun i=>(tasks i).Space)
    (fun i=>(tasks i).Q) (fun i=>(tasks i).S) prime fibres f
    (fun i=>(tasks i).p₀) (fun i=>(tasks i).p₀Q) (fun i=>(tasks i).prob)
  intro r hr i
  by_cases hz : Nonempty Z
  · obtain ⟨z0⟩ := hz
    obtain ⟨T,tFinite,tComparison⟩ := control i (f.eval i (r.run z0))
    let := tFinite
    obtain ⟨k,kv,ki,ks⟩ := (tasks i).localSolve Z L r T
    refine ⟨k,kv,ki,fun z=>?_⟩
    have h := (tComparison (r.run z) (hr i z z0)).2
    let R := JointSection (tasks i).S (r.run z)
    change k z R = ⨆ q : (tasks i).Q,q.val R
    refine le_antisymm (le_iSup (fun q : (tasks i).Q=>q.val R) ⟨k z,kv z⟩) ?_
    rw [h]
    exact iSup_le fun p=>ks z p.val.val p.val.property p.property
  · exact ⟨Kernel.const Z (tasks i).p₀,fun z=>(hz ⟨z⟩).elim,
      fun z _ _=>(hz ⟨z⟩).elim,fun z=>(hz ⟨z⟩).elim⟩

#print axioms printed_joint_optimal_laws_sufficient
end
end InvariantsUniversality.Transport.JointOptimalLaws

@[expose] public section
open Function MeasureTheory Filter Set Topology MeasurableSpace ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory
namespace InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v w
variable {A Z : Type u} {I : Type*} [MeasurableSpace A] [MeasurableSpace Z]
variable (Y : I→Type w) [∀ i,MeasurableSpace (Y i)] (H : ∀ i,Setoid (Y i))
variable (P : Setoid A) (L : Setoid Z)
variable (f : Observation Y H P)

theorem controls_from_class_success_one
    (tasks : I→LocalExperiment.{u,v} A P)
    (F : ∀ i (y : Y i),∃ p∈(tasks i).Q,
      ∀ a, (H i).r (f.eval i a) y → p (JointSection (tasks i).S a)=1) :
    FibreControls Y H P f tasks := by
  intro i y
  obtain ⟨p,hp,hs⟩ := F i y
  have fp : IsFiniteMeasure p := ⟨((tasks i).prob _ hp).trans_lt ENNReal.one_lt_top⟩
  refine ⟨p,fp,?_⟩
  intro a ey
  let R := JointSection (tasks i).S a
  let C := {q : (tasks i).Q // q.val.restrict R≪p}
  let d : C := ⟨⟨p,hp⟩,Measure.restrict_le_self.absolutelyContinuous⟩
  refine ⟨⟨d⟩,?_⟩
  apply le_antisymm
  · refine (show (⨆ q : (tasks i).Q,q.val R)≤1 from iSup_le fun q=>?_).trans ?_
    · exact (measure_mono (μ:=q.val) (subset_univ R)).trans_eq ((tasks i).prob _ q.property)
    · rw [← hs a ey]
      exact le_iSup (fun q : C=>q.val.val R) d
  · exact iSup_le fun q : C=>le_iSup (fun q : (tasks i).Q=>q.val R) q.val

theorem fixed_optimum_for_disjoint_class_tests_gives_fibre
    (tasks : I→LocalExperiment.{u,v} A P)
    (one : ∀ i a,∃ p∈(tasks i).Q,p (JointSection (tasks i).S a)=1)
    (sep : ∀ i a b, ¬(H i).r (f.eval i a) (f.eval i b) →
      Disjoint (JointSection (tasks i).S a) (JointSection (tasks i).S b))
    (mS : ∀ i, MeasurableSet (tasks i).S)
    (opt : JointFixedOptimal P L (fun i=>(tasks i).Space) (fun i=>(tasks i).Q)
      (fun i=>(tasks i).S)) :
    ∃ r : BorelRelCopy L P,∀ i x y,(H i).r (f.eval i (r.run x)) (f.eval i (r.run y)) := by
  obtain ⟨r,p,pQ,h⟩ := opt
  have one' (i : I) (z : Z) :
      p i (JointSection (tasks i).S (r.run z))=1 := by
    have pm := (tasks i).prob _ (pQ i)
    apply le_antisymm ((measure_mono (subset_univ _)).trans_eq pm)
    obtain ⟨q,hq,hq1⟩ := one i (r.run z)
    rw [h i z,← hq1]
    exact le_iSup (fun q : (tasks i).Q=>q.val (JointSection (tasks i).S (r.run z))) ⟨q,hq⟩
  refine ⟨r,fun i x y=>?_⟩
  by_contra n
  have hd := sep i (r.run x) (r.run y) n
  have mm := measure_union (μ:=p i) hd (measurable_jointSection (mS i) (r.run y))
  rw [one' i x,one' i y] at mm
  have hbad : p i (JointSection (tasks i).S (r.run x) ∪ JointSection (tasks i).S (r.run y))≤1 :=
    (measure_mono (μ:=p i) (subset_univ _)).trans_eq ((tasks i).prob _ (pQ i))
  rw [mm] at hbad
  exact (by norm_num : ¬ (1:ℝ≥0∞)+1≤1) hbad

section LiteralTests
variable [StandardBorelSpace A] [∀ i,StandardBorelSpace (Y i)]
variable (mH : ∀ i,MeasurableSet ({p : Y i×Y i | (H i).r p.1 p.2}))
variable (code : ∀ i,Y i→FairTape)
variable (mcode : ∀ i,Measurable (code i)) (icode : ∀ i,Injective (code i))

def codeEvent (i : I) : Set (A×FairTape) :=
  (fun p : A×Y i=>(p.1,code i p.2)) '' {p | (H i).r (f.eval i p.1) p.2}

omit [StandardBorelSpace A] [∀ i,StandardBorelSpace (Y i)] in
theorem codeEvent_mem (i : I) (a : A) (p : FairTape) :
    p∈JointSection (codeEvent Y H P f code i) a ↔
      ∃ y : Y i, (H i).r (f.eval i a) y ∧ code i y=p := by
  constructor
  · rintro ⟨⟨b,y⟩,hy,e⟩
    have eb : b=a := congrArg Prod.fst e
    subst b
    exact ⟨y,hy,congrArg Prod.snd e⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(a,y),hy,rfl⟩

include mH mcode icode in
theorem codeEvent_measurable (i : I) : MeasurableSet (codeEvent Y H P f code i) := by
  have b₁ : MeasurableSet {p : A×Y i | (H i).r (f.eval i p.1) p.2} :=
    ((f.b i).prodMap measurable_id) (mH i)
  have b₂ : Measurable (fun p : A×Y i=>(p.1,code i p.2)) :=
    measurable_id.prodMap (mcode i)
  have inj : Injective (fun p : A×Y i=>(p.1,code i p.2)) :=
    fun a b e=>Prod.ext (congrArg (Prod.fst : A×FairTape→A) e)
      (icode i (congrArg (Prod.snd : A×FairTape→FairTape) e))
  exact (b₂.measurableEmbedding inj).measurableSet_image.2 b₁

omit [StandardBorelSpace A] [∀ i,StandardBorelSpace (Y i)] in
theorem codeEvent_invariant (i : I) {a b : A} (e : P.r a b) :
    JointSection (codeEvent Y H P f code i) a=JointSection (codeEvent Y H P f code i) b := by
  ext p
  rw [codeEvent_mem,codeEvent_mem]
  exact ⟨fun ⟨y,h,hy⟩=>⟨y,(H i).trans ((H i).symm (f.respects i a b e)) h,hy⟩,
    fun ⟨y,h,hy⟩=>⟨y,(H i).trans (f.respects i a b e) h,hy⟩⟩

omit [StandardBorelSpace A] [∀ i,StandardBorelSpace (Y i)] in
include icode in
theorem codeEvent_disjoint (i : I) (a b : A) (e : ¬(H i).r (f.eval i a) (f.eval i b)) :
    Disjoint (JointSection (codeEvent Y H P f code i) a) (JointSection (codeEvent Y H P f code i) b) := by
  refine Set.disjoint_left.2 fun p ha hb=>e ?_
  obtain ⟨y,hy,hp⟩ := (codeEvent_mem Y H P f code i a p).1 ha
  obtain ⟨z,hz,hq⟩ := (codeEvent_mem Y H P f code i b p).1 hb
  have e0 := icode i (hp.trans hq.symm)
  subst z
  exact (H i).trans hy ((H i).symm hz)

include mH mcode icode in
@[reducible] def codedHaarTests (i : I) : LocalExperiment.{u,0} A P :=
  fairDifferenceExperiment P (codeEvent Y H P f code i)
    (codeEvent_measurable Y H P f mH code mcode icode i) (fun {_ _} e=>codeEvent_invariant Y H P f code i e)

def fullBand (W : Type*) [MeasurableSpace W] : PositiveNormClosedMeasureIdeal W :=
  ⟨univ,fun _ _ _ _=>mem_univ _,fun _ _ _ _ _ _=>mem_univ _,
    fun _ _ _ _=>mem_univ _,fun _ _ _ _ _ _=>mem_univ _⟩

@[reducible] def pointTestEvent (i : I) : Set (A×(Unit×FairTape)) :=
  (fun p : A×(Unit×FairTape)=>(p.1,p.2.2)) ⁻¹' codeEvent Y H P f code i

include mH mcode icode in
@[reducible] def codedPointTests (i : I) : LocalExperiment.{u,0} A P :=
  firstMarginalBandExperiment P (pointTestEvent Y H P f code i)
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      (codeEvent_measurable Y H P f mH code mcode icode i))
    (fun {a b} e=>by
      have h := codeEvent_invariant Y H P f code i e
      ext w
      have hh := Set.ext_iff.1 h w.2
      simpa only [JointSection,pointTestEvent,mem_ofPred_eq,mem_preimage] using hh)
    (fullBand (Unit×FairTape)) (Measure.dirac ()) (Measure.dirac ((),fun _ : ℕ=>false))
    (mem_univ _) (by
      rw [Measure.fst,Measure.map_dirac' measurable_fst])

end LiteralTests
end
end InvariantsUniversality.Transport.JointOptimalLaws

@[expose] public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u w
variable {A Z : Type u} {I : Type*} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace Z]
variable (Y : I→Type w) [∀ i,MeasurableSpace (Y i)] [∀ i,StandardBorelSpace (Y i)]
  (H : ∀ i,Setoid (Y i)) (mH : ∀ i,MeasurableSet ({p : Y i×Y i | (H i).r p.1 p.2}))
variable (P : Setoid A) (L : Setoid Z) (f : Observation Y H P)
variable (code : ∀ i,Y i→FairTape) (mc : ∀ i,Measurable (code i)) (ic : ∀ i,Injective (code i))

include mH mc ic in
theorem codedHaarTests_success_witness (i : I) (y : Y i) :
    let T := codedHaarTests Y H P f mH code mc ic i
    ∃ q∈T.Q,∀ a,(H i).r (f.eval i a) y→q (JointSection T.S a)=1 := by
  intro T
  let q := ((Measure.dirac (code i y)).prod (fair ℕ)).map replayShift
  have fm := replayShift_both_fair (Measure.dirac (code i y))
  refine ⟨q,fm,?_⟩
  intro a h
  let C := JointSection (codeEvent Y H P f code i) a
  let R := xorDifference ⁻¹' C
  have mC : MeasurableSet C :=
    measurable_jointSection (codeEvent_measurable Y H P f mH code mc ic i) a
  have mR : MeasurableSet R := measurable_xorDifference mC
  have m : code i y∈C := (codeEvent_mem Y H P f code i a _).2 ⟨y,h,rfl⟩
  have e : replayShift ⁻¹' R=C ×ˢ univ := by
    ext p
    change xorDifference (replayShift p)∈C ↔ _
    rw [xorDifference_replayShift]
    simp
  have eh : JointSection T.S a=R :=
    section_pullback_output (codeEvent Y H P f code i) xorDifference a
  rw [eh]
  have hq : q R=1 := by
    unfold q
    rw [Measure.map_apply measurable_replayShift mR,e,Measure.prod_prod,Measure.dirac_apply_of_mem m,
      measure_univ,mul_one]
  exact hq

include mH mc ic in
theorem codedPointTests_success_witness (i : I) (y : Y i) :
    let T := codedPointTests Y H P f mH code mc ic i
    ∃ q∈T.Q,∀ a,(H i).r (f.eval i a) y→q (JointSection T.S a)=1 := by
  intro T
  let q := Measure.dirac ((),code i y)
  have m : q.fst=Measure.dirac () := by rw [Measure.fst,Measure.map_dirac' measurable_fst]
  refine ⟨q,⟨m,mem_univ _⟩,?_⟩
  intro a h
  apply Measure.dirac_apply_of_mem
  have e := (codeEvent_mem Y H P f code i a (code i y)).2 ⟨y,h,rfl⟩
  rw [show JointSection T.S a=Prod.snd ⁻¹' JointSection (codeEvent Y H P f code i) a
    from section_pullback_output (codeEvent Y H P f code i) Prod.snd a]
  exact e

include mH mc ic in
theorem printed_joint_laws_haar_test_necessity
    (opt : let T := codedHaarTests Y H P f mH code mc ic
      FibreControls Y H P f T →
        JointFixedOptimal P L (fun i=>(T i).Space) (fun i=>(T i).Q) (fun i=>(T i).S)) :
    ∃ r : BorelRelCopy L P,∀ i x y,(H i).r (f.eval i (r.run x)) (f.eval i (r.run y)) := by
  let T := codedHaarTests Y H P f mH code mc ic
  have hs := codedHaarTests_success_witness Y H mH P f code mc ic
  have ctl : FibreControls Y H P f T := controls_from_class_success_one Y H P f T hs
  apply fixed_optimum_for_disjoint_class_tests_gives_fibre Y H P L f T
    (fun i a=>by obtain ⟨q,hq,h⟩ := hs i (f.eval i a); exact ⟨q,hq,h a ((H i).refl _)⟩)
  · intro i a b h
    rw [show JointSection (T i).S a=xorDifference ⁻¹' JointSection (codeEvent Y H P f code i) a
          from section_pullback_output (codeEvent Y H P f code i) xorDifference a,
        show JointSection (T i).S b=xorDifference ⁻¹' JointSection (codeEvent Y H P f code i) b
          from section_pullback_output (codeEvent Y H P f code i) xorDifference b]
    exact (codeEvent_disjoint Y H P f code ic i a b h).preimage xorDifference
  · intro i
    exact (measurable_fst.prodMk (measurable_xorDifference.comp measurable_snd))
      (codeEvent_measurable Y H P f mH code mc ic i)
  · exact opt ctl

include mH mc ic in
theorem printed_joint_laws_one_point_test_necessity
    (opt : let T := codedPointTests Y H P f mH code mc ic
      FibreControls Y H P f T →
        JointFixedOptimal P L (fun i=>(T i).Space) (fun i=>(T i).Q) (fun i=>(T i).S)) :
    ∃ r : BorelRelCopy L P,∀ i x y,(H i).r (f.eval i (r.run x)) (f.eval i (r.run y)) := by
  let T := codedPointTests Y H P f mH code mc ic
  have hs := codedPointTests_success_witness Y H mH P f code mc ic
  have ctl : FibreControls Y H P f T := controls_from_class_success_one Y H P f T hs
  apply fixed_optimum_for_disjoint_class_tests_gives_fibre Y H P L f T
    (fun i a=>by obtain ⟨q,hq,h⟩ := hs i (f.eval i a); exact ⟨q,hq,h a ((H i).refl _)⟩)
  · intro i a b h
    rw [show JointSection (T i).S a=Prod.snd ⁻¹' JointSection (codeEvent Y H P f code i) a
          from section_pullback_output (codeEvent Y H P f code i) Prod.snd a,
        show JointSection (T i).S b=Prod.snd ⁻¹' JointSection (codeEvent Y H P f code i) b
          from section_pullback_output (codeEvent Y H P f code i) Prod.snd b]
    exact (codeEvent_disjoint Y H P f code ic i a b h).preimage Prod.snd
  · intro i
    exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      (codeEvent_measurable Y H P f mH code mc ic i)
  · exact opt ctl

include mH in
theorem printed_joint_fibres_necessary_even_Haar
    (opt : ∀ (f : Observation Y H P)
      (code : ∀ i,Y i→FairTape) (mc : ∀ i,Measurable (code i)) (ic : ∀ i,Injective (code i)),
        let T := codedHaarTests Y H P f mH code mc ic
        FibreControls Y H P f T →
          JointFixedOptimal P L (fun i=>(T i).Space) (fun i=>(T i).Q) (fun i=>(T i).S)) :
    JointFiberCarries Y H P L := by
  intro f
  choose c mc ic using fun i => measurable_injection_nat_bool_of_countablySeparated (Y i)
  exact printed_joint_laws_haar_test_necessity Y H mH P L f c mc ic (opt f c mc ic)

include mH in
theorem printed_joint_fibres_necessary_even_one_marginal
    (opt : ∀ (f : Observation Y H P)
      (code : ∀ i,Y i→FairTape) (mc : ∀ i,Measurable (code i)) (ic : ∀ i,Injective (code i)),
        let T := codedPointTests Y H P f mH code mc ic
        FibreControls Y H P f T →
          JointFixedOptimal P L (fun i=>(T i).Space) (fun i=>(T i).Q) (fun i=>(T i).S)) :
    JointFiberCarries Y H P L := by
  intro f
  choose c mc ic using fun i => measurable_injection_nat_bool_of_countablySeparated (Y i)
  exact printed_joint_laws_one_point_test_necessity Y H mH P L f c mc ic (opt f c mc ic)

#print axioms printed_joint_fibres_necessary_even_Haar
#print axioms printed_joint_fibres_necessary_even_one_marginal
end
end InvariantsUniversality.Transport.JointOptimalLaws

@[expose] public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u w

/-- The literal tests of Theorem 7.3.1. Constructors contain only the printed
data: in particular, no presumed selector or local optimizer. -/
inductive PrintedUniformExperiment (A : Type u) [MeasurableSpace A] (P : Setoid A)
    : Type (max u 1)
  | first (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
      [StandardBorelSpace X] [StandardBorelSpace Y]
      (S : Set (A×(X×Y))) (mS : MeasurableSet S)
      (hS : ∀ ⦃a b⦄,P.r a b → JointSection S a=JointSection S b)
      (B : PositiveNormClosedMeasureIdeal (X×Y)) (μ : Measure X) [IsProbabilityMeasure μ]
      (p : Measure (X×Y)) [IsFiniteMeasure p] (pB : p∈B.laws) (pμ : p.fst=μ)
  | two (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
      [StandardBorelSpace X] [StandardBorelSpace Y]
      (S : Set (A×(X×Y))) (mS : MeasurableSet S)
      (hS : ∀ ⦃a b⦄,P.r a b → JointSection S a=JointSection S b)
      (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hd : ∀ a,physicalRepairDepth (JointSection S a)≠∞)
  | haar (S : Set (A×FairTape)) (mS : MeasurableSet S)
      (hS : ∀ ⦃a b⦄,P.r a b → JointSection S a=JointSection S b)

variable {A Z : Type u} {I : Type*} [MeasurableSpace A] [MeasurableSpace Z]
variable {P : Setoid A} {L : Setoid Z}

def PrintedUniformExperiment.toLocal (E : PrintedUniformExperiment.{u} A P) :
    LocalExperiment.{u,0} A P := by
  cases E with
  | first X Y S mS hS B μ p pB pμ =>
    exact firstMarginalBandExperiment P S mS hS B μ p pB pμ
  | two X Y S mS hS μ ν hd =>
    exact twoMarginalExperiment P S mS hS μ ν hd
  | haar S mS hS =>
    exact fairDifferenceExperiment P S mS hS

variable (Y : I→Type w) [∀ i,MeasurableSpace (Y i)] (H : ∀ i,Setoid (Y i))

/-- The original heterogeneous experiment family, with an actual fixed
feasible probability for each experiment on the same reducing copy. -/
theorem printed_7_4_1_joint_optimal_laws [Countable I]
    (prime : PrimeToEquality L) (fibres : JointFiberCarries Y H P L)
    (f : Observation Y H P) (E : I→PrintedUniformExperiment.{u} A P)
    (control : FibreControls Y H P f (fun i=>(E i).toLocal)) :
    JointFixedOptimal P L (fun i=>(E i).toLocal.Space) (fun i=>(E i).toLocal.Q)
      (fun i=>(E i).toLocal.S) :=
  printed_joint_optimal_laws_sufficient Y H P L f prime fibres _ control

#print axioms printed_7_4_1_joint_optimal_laws
end
end InvariantsUniversality.Transport.JointOptimalLaws
