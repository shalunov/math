module
public import SharpRepairMovingWitness
public import SharpRepairParametricBorelAccount
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps
public import SharpRepairBound
public import Mathlib.Analysis.SpecificLimits.Basic
public import RigidBaseRecognition
import all Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public section
open Function MeasureTheory Filter Set MeasurableSpace
open ProbabilityTheory
open scoped ENNReal
namespace InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SharpRepair
open InvariantsAndUniversality.MeasureGeometry
noncomputable section

variable {A W X Y : Type*} [MeasurableSpace A] [MeasurableSpace W]
  [MeasurableSpace X] [MeasurableSpace Y]

def JointSection (S : Set (A×W)) (a : A) : Set W := {w | (a,w)∈S}

theorem measurable_jointSection {S : Set (A×W)} (mS : MeasurableSet S) (a : A) :
    MeasurableSet (JointSection S a) := (measurable_const.prodMk measurable_id) mS

def kernelScale (K : Kernel A W) (c : A→ℝ≥0∞) (mc : Measurable c) : Kernel A W :=
  ⟨fun a=>c a • K a,Measure.measurable_of_measurable_coe _ (fun s hs => by
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mc.mul (K.measurable_coe hs))⟩

theorem kernelScale_at (K : Kernel A W) (c : A→ℝ≥0∞) (mc : Measurable c) (a : A) :
    kernelScale K c mc a=c a • K a := by simp only [kernelScale,Kernel.coe_mk]

/-- Uniformly bounded representative for pointwise-finite moving input.
The scalar varies Borelly with the actual law and is strictly positive. -/
def normalizedWitness (K : Kernel A W) : Kernel A W :=
  kernelScale K (fun a=>(1+K a univ)⁻¹) ((measurable_const.add (K.measurable_coe MeasurableSet.univ)).inv)

theorem normalizedWitness_at (K : Kernel A W) (a : A) :
    normalizedWitness K a=(1+K a univ)⁻¹ • K a := by rw [normalizedWitness,kernelScale_at]

instance normalizedWitness_finite (K : Kernel A W) : IsFiniteKernel (normalizedWitness K) where
  exists_univ_le := by
    refine ⟨1,by simp,?_⟩
    intro a
    rw [normalizedWitness_at,Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ (1+K a univ)⁻¹*(1+K a univ) := by
        gcongr
        exact le_self_add.trans_eq (add_comm _ _)
      _ ≤ 1 := ENNReal.inv_mul_le_one _

theorem normalizedWitness_same_null (K : Kernel A W) (a : A)
    (hf : IsFiniteMeasure (K a)) : K a ≪ normalizedWitness K a := by
  let := hf
  intro s hs
  rw [normalizedWitness_at,Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hs
  exact hs.resolve_left (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2
    ⟨ENNReal.one_ne_top,measure_ne_top _ _⟩))

def controlledSuccessKernel (S : Set (A×W)) (mS : MeasurableSet S) (T : Kernel A W) :
    Kernel A W :=
  physicalKernelDensity (normalizedWitness T) (S.indicator (fun _=>1))
    (measurable_const.indicator mS)

theorem controlledSuccessKernel_at (S : Set (A×W)) (mS : MeasurableSet S)
    (T : Kernel A W) (a : A) :
    controlledSuccessKernel S mS T a=(normalizedWitness T a).restrict (JointSection S a) := by
  rw [controlledSuccessKernel,physicalKernelDensity_apply]
  change (normalizedWitness T a).withDensity ((JointSection S a).indicator (fun _=>1))=_
  rw [withDensity_indicator (measurable_jointSection mS a)]
  exact withDensity_one

theorem controlledSuccessKernel_finite (S : Set (A×W)) (mS : MeasurableSet S)
    (T : Kernel A W) : IsFiniteKernel (controlledSuccessKernel S mS T) := by
  apply isFiniteKernel_of_le (ν:=normalizedWitness T)
  intro a
  rw [controlledSuccessKernel_at]
  exact Measure.restrict_le_self

theorem controlledSuccessKernel_carries (S : Set (A×W)) (mS : MeasurableSet S)
    (T : Kernel A W) (a : A) :
    ∀ᵐ w ∂controlledSuccessKernel S mS T a,(a,w)∈S := by
  rw [controlledSuccessKernel_at]
  exact ae_restrict_mem (measurable_jointSection mS a)

theorem controlledSuccessKernel_dominates (S : Set (A×W)) (mS : MeasurableSet S)
    (T : Kernel A W) (a : A) (hf : IsFiniteMeasure (T a)) (q : Measure W)
    (hq : q.restrict (JointSection S a) ≪ T a) :
    q.restrict (JointSection S a) ≪ controlledSuccessKernel S mS T a := by
  rw [controlledSuccessKernel_at]
  have h := (hq.trans (normalizedWitness_same_null T a hf)).restrict (JointSection S a)
  rwa [Measure.restrict_restrict_of_subset (subset_refl _)] at h

theorem controlledSuccessKernel_congr (S : Set (A×W)) (mS : MeasurableSet S)
    (T : Kernel A W) {a b : A} (hT : T a=T b) (hS : JointSection S a=JointSection S b) :
    controlledSuccessKernel S mS T a=controlledSuccessKernel S mS T b := by
  rw [controlledSuccessKernel_at,controlledSuccessKernel_at,normalizedWitness_at,normalizedWitness_at,hT,hS]

#print axioms controlledSuccessKernel_dominates
end
end InvariantsUniversality.Transport.SimultaneousImprovement

public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SharpRepair
noncomputable section
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

def twoBudgetFill (p : Kernel A (X×Y)) [IsFiniteKernel p]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hX : p.fst≤Kernel.const A μ) (hY : p.snd≤Kernel.const A ν) :
    Kernel A (X×Y) :=
  let L := physicalKernelSub (Kernel.const A μ) p.fst hX
  let R := physicalKernelSub (Kernel.const A ν) p.snd hY
  p + kernelScale (L ×ₖ R) (fun a=>(R a univ)⁻¹) ((R.measurable_coe MeasurableSet.univ).inv)

theorem twoBudgetFill_at (p : Kernel A (X×Y)) [IsFiniteKernel p]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hX : p.fst≤Kernel.const A μ) (hY : p.snd≤Kernel.const A ν) (a : A) :
    twoBudgetFill p μ ν hX hY a =
      p a + ((ν-(p a).snd) univ)⁻¹ • ((μ-(p a).fst).prod (ν-(p a).snd)) := by
  unfold twoBudgetFill
  rw [add_apply,kernelScale_at,Kernel.prod_apply,physicalKernelSub_apply,
    physicalKernelSub_apply,Kernel.fst_apply,Kernel.snd_apply,Kernel.const_apply,Kernel.const_apply,Measure.fst,Measure.snd]

theorem twoBudgetFill_first_second (p : Kernel A (X×Y)) [IsFiniteKernel p]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hX : p.fst≤Kernel.const A μ) (hY : p.snd≤Kernel.const A ν) (a : A) :
    (twoBudgetFill p μ ν hX hY a).fst=μ ∧ (twoBudgetFill p μ ν hX hY a).snd=ν := by
  rw [twoBudgetFill_at]
  have Xb : (p a).fst≤μ := by simpa only [Kernel.fst_apply,Kernel.const_apply,Measure.fst] using hX a
  have Yb : (p a).snd≤ν := by simpa only [Kernel.snd_apply,Kernel.const_apply,Measure.snd] using hY a
  let L := μ-(p a).fst
  let R := ν-(p a).snd
  have LR : L univ=R univ := by
    rw [show L=μ-(p a).fst from rfl,show R=ν-(p a).snd from rfl,
      Measure.sub_apply MeasurableSet.univ Xb,Measure.sub_apply MeasurableSet.univ Yb,
      Measure.fst_univ,Measure.snd_univ,measure_univ (μ:=μ),measure_univ (μ:=ν)]
  let : IsFiniteMeasure R := isFiniteMeasure_of_le _ Measure.sub_le
  let : IsFiniteMeasure L := isFiniteMeasure_of_le _ Measure.sub_le
  let F : Measure (X×Y) := (R univ)⁻¹ • (L.prod R)
  change ((p a)+F).fst=μ ∧ ((p a)+F).snd=ν
  have fx : F.fst=L := by
    ext s ms
    rw [Measure.fst_apply ms]
    change (R univ)⁻¹*((L.prod R) (Prod.fst ⁻¹' s))=L s
    rw [← prod_univ,Measure.prod_prod]
    by_cases z : R univ=0
    · have lz : L=0 := Measure.measure_univ_eq_zero.1 (LR.trans z)
      simp [z,lz]
    · rw [mul_left_comm,ENNReal.inv_mul_cancel z (measure_ne_top _ _),mul_one]
  have fy : F.snd=R := by
    ext s ms
    rw [Measure.snd_apply ms]
    change (R univ)⁻¹*((L.prod R) (Prod.snd ⁻¹' s))=R s
    rw [← univ_prod,Measure.prod_prod,LR]
    by_cases z : R univ=0
    · have rz : R=0 := Measure.measure_univ_eq_zero.1 z
      simp [rz]
    · rw [← mul_assoc,ENNReal.inv_mul_cancel z (measure_ne_top _ _),one_mul]
  constructor
  · rw [Measure.fst,Measure.map_add _ _ measurable_fst]
    change (p a).fst+F.fst=μ
    rw [fx,show L=μ-(p a).fst from rfl,add_comm,Measure.sub_add_cancel_of_le Xb]
  · rw [Measure.snd,Measure.map_add _ _ measurable_snd]
    change (p a).snd+F.snd=ν
    rw [fy,show R=ν-(p a).snd from rfl,add_comm,Measure.sub_add_cancel_of_le Yb]

variable [StandardBorelSpace X] [StandardBorelSpace Y]

theorem simultaneous_improvement_two_marginals
    (E : Setoid A) (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄, E.r a b → JointSection S a=JointSection S b)
    (T : Kernel A (X×Y)) (tfin : ∀ a,IsFiniteMeasure (T a))
    (hT : ∀ ⦃a b⦄,E.r a b → T a=T b)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : ∀ a,physicalRepairDepth (JointSection S a)≠∞) :
    ∃ H : Kernel A (X×Y),
      (∀ a,(H a).fst=μ ∧ (H a).snd=ν) ∧ (∀ ⦃a b⦄,E.r a b → H a=H b) ∧
      ∀ a (q : Measure (X×Y)), q.fst=μ → q.snd=ν →
        q.restrict (JointSection S a) ≪ T a → q (JointSection S a) ≤ H a (JointSection S a) := by
  let D := controlledSuccessKernel S mS T
  obtain ⟨pFin,P,hP⟩ := printed_repair_from_one_witness S mS D 0 (Kernel.const A μ) (Kernel.const A ν)
    (fun a=>(controlledSuccessKernel_finite S mS T).isFiniteMeasure a)
    (fun _=>inferInstance) (fun _=>inferInstance) (controlledSuccessKernel_carries S mS T)
    (fun _=>by simp) (fun _=>by simp only [zero_apply,Measure.fst_zero]; exact Measure.zero_le _) (fun _=>by simp only [zero_apply,Measure.snd_zero]; exact Measure.zero_le _) hd
  have pBound (a : A) : P.law a univ≤1 := by
    simpa only [Measure.fst_univ,Kernel.const_apply,measure_univ] using P.firstBudget a univ
  let : IsFiniteKernel P.law := ⟨1,ENNReal.one_lt_top,pBound⟩
  have bX : P.law.fst ≤ Kernel.const A μ := by intro a; simpa only [Kernel.fst_apply,Measure.fst] using P.firstBudget a
  have bY : P.law.snd ≤ Kernel.const A ν := by intro a; simpa only [Kernel.snd_apply,Measure.snd] using P.secondBudget a
  let H := twoBudgetFill P.law μ ν bX bY
  refine ⟨H,twoBudgetFill_first_second P.law μ ν bX bY,?_,?_⟩
  · intro a b eq
    have hD := controlledSuccessKernel_congr S mS T (hT eq) (hS eq)
    have hp := (P.sameData a b hD rfl rfl rfl (fun z => by
      change z∈JointSection S a ↔ z∈JointSection S b
      rw [hS eq])).1
    rw [show H=twoBudgetFill P.law μ ν bX bY from rfl,twoBudgetFill_at,twoBudgetFill_at,hp]
  · intro a q qX qY ac
    let U := JointSection S a
    have q1 : (q.restrict U).fst≤μ := (Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq qX
    have q2 : (q.restrict U).snd≤ν := (Measure.map_mono Measure.restrict_le_self measurable_snd).trans_eq qY
    have gain := hP a (q.restrict U) q1 q2 (controlledSuccessKernel_dominates S mS T a (tfin a) q ac)
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at gain
    have hs : P.law a univ=P.law a U := by
      have he : ∀ᵐ x ∂P.law a,x∈univ ↔ x∈U := (P.legal a).mono (fun _ h=>⟨fun _=>h,fun _=>trivial⟩)
      exact measure_congr (he.mono fun _ h=>propext h)
    rw [hs] at gain
    exact gain.trans (by rw [show H=twoBudgetFill P.law μ ν bX bY from rfl,twoBudgetFill_at,Measure.add_apply]; exact le_self_add)

#print axioms simultaneous_improvement_two_marginals
end
end InvariantsUniversality.Transport.SimultaneousImprovement

public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SharpRepair
open InvariantsAndUniversality.MeasureGeometry
noncomputable section
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

structure PositiveFiniteBand (W : Type*) [MeasurableSpace W] where
  laws : Set (Measure W)
  ac : ∀ p∈laws, IsFiniteMeasure p → ∀ q : Measure W, IsFiniteMeasure q → q≪p → q∈laws
  add_mem : ∀ p∈laws, ∀ q∈laws, IsFiniteMeasure p → IsFiniteMeasure q → p+q∈laws
  sum_mem : ∀ p : ℕ→Measure W, (∀ n,p n∈laws) → IsFiniteMeasure (Measure.sum p) → Measure.sum p∈laws

variable [StandardBorelSpace X]

set_option maxHeartbeats 1500000 in
theorem simultaneous_improvement_fixed_first_in_band
    (E : Setoid A) (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄, E.r a b → JointSection S a=JointSection S b)
    (T : Kernel A (X×Y)) (tfin : ∀ a,IsFiniteMeasure (T a))
    (hT : ∀ ⦃a b⦄,E.r a b → T a=T b)
    (B : PositiveFiniteBand (X×Y)) (tB : ∀ a,T a∈B.laws)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Measure (X×Y)) [IsFiniteMeasure p] (pB : p∈B.laws) (pμ : p.fst=μ) :
    ∃ H : Kernel A (X×Y), (∀ a,(H a).fst=μ ∧ H a∈B.laws) ∧
      (∀ ⦃a b⦄,E.r a b → H a=H b) ∧
      ∀ a (q : Measure (X×Y)), q.fst=μ →
        q.restrict (JointSection S a) ≪ T a → q (JointSection S a) ≤ H a (JointSection S a) := by
  classical
  let D := controlledSuccessKernel S mS T
  let : IsFiniteKernel D := controlledSuccessKernel_finite S mS T
  let M := Kernel.const A μ
  let C := M+D.fst
  have hM : M≤C := by
    intro a
    rw [show C a=M a+D.fst a from add_apply _ _ _]
    exact Measure.le_iff.2 fun s _=>by
      rw [Measure.add_apply]
      exact le_self_add
  have hD : D.fst≤C := by
    intro a
    rw [show C a=M a+D.fst a from add_apply _ _ _]
    exact Measure.le_iff.2 fun s _=>by
      rw [Measure.add_apply]
      exact le_add_self
  obtain ⟨u,mu,u1,hu⟩ := physical_kernel_acceptance C M hM
  obtain ⟨v,mv,v1,hv⟩ := physical_kernel_acceptance C D.fst hD
  have hU (a : A) : (C a).withDensity (fun x=>u (a,x))=μ := (hu a).trans (Kernel.const_apply _ _)
  have hV (a : A) : (C a).withDensity (fun x=>v (a,x))=(D a).fst := by
    rw [hv,Kernel.fst_apply,Measure.fst]
  let G (a : A) : Set X := {x | v (a,x)≠0}
  have mG (a : A) : MeasurableSet (G a) :=
    (measurableSet_eq_fun (mv.comp measurable_prodMk_left) measurable_const).compl
  let J (z : A×X) : ℝ≥0∞ := if v z=0 then 0 else u z / v z
  have mJ : Measurable J := Measurable.ite (measurableSet_eq_fun mv measurable_const)
    measurable_const (mu.div mv)
  let L := physicalKernelDensity D (fun z : A×(X×Y)=>J (z.1,z.2.1))
    (mJ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  let R := physicalKernelDensity (Kernel.const A p)
    (Set.indicator {z : A×(X×Y) | v (z.1,z.2.1)=0} (fun _=>1))
    (measurable_const.indicator (measurableSet_eq_fun
      (mv.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) measurable_const))
  have leftLaw (a : A) : L a = (D a).withDensity (fun z=>J (a,z.1)) := by
    rw [physicalKernelDensity_apply]
  have rightLaw (a : A) : R a = p.restrict (Prod.fst ⁻¹' (G a)ᶜ) := by
    rw [physicalKernelDensity_apply,Kernel.const_apply]
    have e : (fun z=>({z : A×(X×Y) | v (z.1,z.2.1)=0}).indicator (fun _=>(1:ℝ≥0∞)) (a,z)) =
        (Prod.fst ⁻¹' (G a)ᶜ).indicator (fun _=>1) := by
      funext z
      by_cases h : v (a,z.1)=0 <;> simp [G,h]
    calc
      _ = p.withDensity ((Prod.fst ⁻¹' (G a)ᶜ).indicator (fun _=>1)) := congrArg (p.withDensity) e
      _ = _ := by rw [withDensity_indicator (measurable_fst (mG a).compl)]; exact withDensity_one
  have lfst (a : A) : (L a).fst=μ.restrict (G a) := by
    rw [leftLaw,Measure.fst]
    change Measure.map Prod.fst ((D a).withDensity ((fun x=>J (a,x)) ∘ Prod.fst))=μ.restrict (G a)
    have h0 : Measurable (fun x=>J (a,x)) := mJ.comp measurable_prodMk_left
    have h1 : Measurable (fun x=>v (a,x)) := mv.comp measurable_prodMk_left
    rw [map_withDensity_pullback_exact measurable_fst (D a) h0,← Measure.fst,← hV a,
      ← withDensity_mul (C a) h1 h0]
    change (C a).withDensity (fun x=> v (a,x)*J (a,x))=μ.restrict (G a)
    have e : (fun x=> v (a,x)*J (a,x))=(G a).indicator (fun x=>u (a,x)) := by
      funext x
      by_cases h : v (a,x)=0
      · simp [G,h]
      · have hx : x∈G a := h
        simp only [J,ite_eq_right h,indicator_of_mem hx]
        rw [mul_comm,ENNReal.div_mul_cancel h (ne_of_lt ((v1 a x).trans_lt ENNReal.one_lt_top))]
    rw [show (fun x=>v (a,x)*J (a,x)) = _ from e,withDensity_indicator (mG a),
      ← restrict_withDensity (mG a),hU]
  have rfst (a : A) : (R a).fst=μ.restrict (G a)ᶜ := by
    rw [rightLaw,Measure.fst,← Measure.restrict_map measurable_fst (mG a).compl,← Measure.fst,pμ]
  have lfin (a : A) : IsFiniteMeasure (L a) := by
    constructor
    rw [← Measure.fst_univ,lfst]
    exact lt_top_iff_ne_top.2 (measure_ne_top _ _)
  have lAc (a : A) : L a≪D a := by
    rw [leftLaw]
    exact withDensity_absolutelyContinuous _ _
  have Hv (a : A) : (D a).fst ((G a)ᶜ)=0 := by
    rw [← hV a,withDensity_apply _ (mG a).compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact (ae_restrict_mem (mG a).compl).mono (fun _ h=>not_not.1 h)
  let H := L+R
  refine ⟨H,?_,?_,?_⟩
  · intro a
    have tac : D a≪T a := by
      rw [controlledSuccessKernel_at,normalizedWitness_at]
      exact Measure.restrict_le_self.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
    have pL := B.ac _ (tB a) (tfin a) _ (lfin a) ((lAc a).trans tac)
    have pR := B.ac p pB inferInstance (R a) (by rw [rightLaw]; infer_instance)
      (by rw [rightLaw]; exact Measure.restrict_le_self.absolutelyContinuous)
    constructor
    · rw [show H a=L a+R a from add_apply _ _ _,Measure.fst,Measure.map_add _ _ measurable_fst]
      change (L a).fst+(R a).fst=μ
      rw [lfst,rfst]
      exact Measure.restrict_add_restrict_compl (mG a)
    · exact B.add_mem _ pL _ pR (lfin a) (by rw [rightLaw]; infer_instance)
  · intro a b e
    have eD : D a=D b := controlledSuccessKernel_congr S mS T (hT e) (hS e)
    have eF : (D a).fst=(D b).fst := congrArg Measure.fst eD
    have eC : C a=C b := by
      rw [show C a=M a+D.fst a from add_apply _ _ _,show C b=M b+D.fst b from add_apply _ _ _,
        Kernel.const_apply,Kernel.const_apply,Kernel.fst_apply,Kernel.fst_apply,← Measure.fst,← Measure.fst,eF]
    have uu : (fun x=>u (a,x))=ᵐ[C a](fun x=>u (b,x)) := by
      apply (withDensity_eq_iff_of_sigmaFinite (mu.comp measurable_prodMk_left).aemeasurable
        (mu.comp measurable_prodMk_left).aemeasurable).1
      change (C a).withDensity (fun x=>u (a,x))=(C a).withDensity (fun x=>u (b,x))
      rw [hU a,eC,hU b]
    have vv : (fun x=>v (a,x))=ᵐ[C a](fun x=>v (b,x)) := by
      apply (withDensity_eq_iff_of_sigmaFinite (mv.comp measurable_prodMk_left).aemeasurable
        (mv.comp measurable_prodMk_left).aemeasurable).1
      change (C a).withDensity (fun x=>v (a,x))=(C a).withDensity (fun x=>v (b,x))
      rw [hV a,eC,hV b,eF]
    have gg : G a=ᵐ[C a]G b := vv.mono (fun _ h=>propext (by simp only [G,mem_ofPred_eq,h]))
    have eL : L a=L b := by
      have jr : (fun x=>J (a,x))=ᵐ[C a](fun x=>J (b,x)) := by
        filter_upwards [uu,vv] with x hu0 hv0
        simp only [J,hu0,hv0]
      have jD : (fun x=>J (a,x))=ᵐ[(D a).fst](fun x=>J (b,x)) := by
        rw [← hV a]
        exact (withDensity_absolutelyContinuous _ _).ae_le jr
      rw [leftLaw,leftLaw,← eD]
      exact withDensity_congr_ae (ae_of_ae_map measurable_fst.aemeasurable jD)
    have eR : R a=R b := by
      have h0 : G a=ᵐ[μ]G b := by
        rw [← hU a]
        exact (withDensity_absolutelyContinuous _ _).ae_le gg
      rw [rightLaw,rightLaw]
      apply Measure.restrict_congr_set
      exact ae_of_ae_map measurable_fst.aemeasurable (by unfold Measure.fst at pμ; rw [pμ]; exact ae_eq_set_compl_compl.2 h0)
    rw [show H a=L a+R a from add_apply _ _ _,show H b=L b+R b from add_apply _ _ _,eL,eR]
  · intro a q qμ hq
    let U := JointSection S a
    let W := (q.restrict U).fst
    have wLe : W≤μ := (Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq qμ
    have wAC : W≪(D a).fst :=
      (controlledSuccessKernel_dominates S mS T a (tfin a) q hq).map measurable_fst
    have hs : W ((G a)ᶜ)=0 := wAC (Hv a)
    have same : q U=W univ := by rw [Measure.fst_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    have wl : W univ ≤ μ (G a) := by
      rw [← measure_add_measure_compl (μ:=W) (mG a),hs,add_zero]
      exact wLe _
    have ll : μ (G a) = L a univ := by
      rw [← Measure.fst_univ,lfst,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    have ca : ∀ᵐ z ∂L a,z∈U := (lAc a).ae_le (controlledSuccessKernel_carries S mS T a)
    have lc : L a univ=L a U :=
      measure_congr (ca.mono (fun _ h=>propext ⟨fun _=>h,fun _=>trivial⟩))
    rw [same]
    rw [ll,lc] at wl
    exact wl.trans (by
      rw [show H a=L a+R a from add_apply _ _ _,Measure.add_apply]
      exact le_self_add)

#print axioms simultaneous_improvement_fixed_first_in_band
end
end InvariantsUniversality.Transport.SimultaneousImprovement

public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair
noncomputable section
variable {A W : Type*} [MeasurableSpace A] [MeasurableSpace W]

def normalizeOr (K : Kernel A W) (fallback : Measure W) : Kernel A W :=
  Kernel.piecewise (measurableSet_eq_fun (K.measurable_coe MeasurableSet.univ) (measurable_const (a:=(0:ℝ≥0∞))))
    (Kernel.const A fallback)
    (kernelScale K (fun a=>(K a univ)⁻¹) ((K.measurable_coe MeasurableSet.univ).inv))

theorem normalizeOr_at (K : Kernel A W) (fallback : Measure W) (a : A) :
    normalizeOr K fallback a=if K a univ=0 then fallback else (K a univ)⁻¹ • K a := by
  classical
  rw [normalizeOr,Kernel.piecewise_apply,Kernel.const_apply,kernelScale_at]
  rfl

instance normalizeOr_markov (K : Kernel A W) [IsFiniteKernel K]
    (fallback : Measure W) [IsProbabilityMeasure fallback] :
    IsMarkovKernel (normalizeOr K fallback) := by
  classical
  constructor
  intro a
  constructor
  rw [normalizeOr_at]
  split
  · exact measure_univ
  · rename_i h
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

abbrev FairTape := ℕ→Bool

@[expose] def xorDifference (z : FairTape×FairTape) : FairTape := shift z.1 z.2

@[expose] def replayShift (z : FairTape×FairTape) : FairTape×FairTape := (z.2,shift z.1 z.2)

theorem measurable_xorDifference : Measurable xorDifference := by
  apply measurable_pi_iff.2
  intro n
  change Measurable (fun z : FairTape×FairTape=>Bool.xor (z.1 n) (z.2 n))
  have m : Measurable (fun z : FairTape×FairTape=>(z.1 n,z.2 n)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  exact (Measurable.of_discrete (f:=fun p : Bool×Bool=>Bool.xor p.1 p.2)).comp m

theorem measurable_replayShift : Measurable replayShift :=
  measurable_snd.prodMk measurable_xorDifference

theorem xorDifference_replayShift (z : FairTape×FairTape) : xorDifference (replayShift z)=z.1 := by
  funext n
  simp only [xorDifference,replayShift,shift]
  cases z.1 n <;> cases z.2 n <;> rfl

theorem replayShift_both_fair (p : Measure FairTape) [IsProbabilityMeasure p] :
    (((p.prod (fair ℕ)).map replayShift).fst=(fair ℕ)) ∧
    (((p.prod (fair ℕ)).map replayShift).snd=(fair ℕ)) := by
  constructor
  · rw [Measure.fst,Measure.map_map measurable_fst measurable_replayShift]
    change (p.prod (fair ℕ)).snd=fair ℕ
    exact Measure.snd_prod
  · rw [Measure.snd,Measure.map_map measurable_snd measurable_replayShift]
    ext t mt
    change (Measure.map xorDifference (p.prod (fair ℕ))) t=(fair ℕ) t
    rw [Measure.map_apply measurable_xorDifference mt,Measure.prod_apply (measurable_xorDifference mt)]
    have e : (fun w : FairTape=>fair ℕ (Prod.mk w ⁻¹' (xorDifference ⁻¹' t)))=
        (fun _=>fair ℕ t) := by
      funext w
      change fair ℕ (shift w ⁻¹' t)=fair ℕ t
      rw [← Measure.map_apply (measurable_shift w) mt,fair_map_shift]
    rw [e,lintegral_const,measure_univ,mul_one]

set_option maxHeartbeats 1500000 in
theorem simultaneous_improvement_fair_difference
    (E : Setoid A) (S : Set (A×FairTape)) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,E.r a b → JointSection S a=JointSection S b)
    (T : Kernel A (FairTape×FairTape)) (tfin : ∀ a,IsFiniteMeasure (T a))
    (hT : ∀ ⦃a b⦄,E.r a b → T a=T b) :
    let R (a : A) := xorDifference ⁻¹' JointSection S a
    ∃ H : Kernel A (FairTape×FairTape),
      (∀ a,(H a).fst=fair ℕ ∧ (H a).snd=fair ℕ) ∧
      (∀ ⦃a b⦄,E.r a b → H a=H b) ∧
      ∀ a (q : Measure (FairTape×FairTape)), q.fst=fair ℕ → q.snd=fair ℕ →
        q.restrict (R a) ≪ T a → q (R a) ≤ H a (R a) := by
  classical
  intro R
  let RS := (fun z : A×(FairTape×FairTape)=>(z.1,xorDifference z.2)) ⁻¹' S
  have mRS := (measurable_fst.prodMk (measurable_xorDifference.comp measurable_snd)) mS
  let D := controlledSuccessKernel RS mRS T
  let : IsFiniteKernel D := controlledSuccessKernel_finite RS mRS T
  let W := D.map xorDifference
  let F := normalizeOr W (Measure.dirac (fun _ : ℕ=>false))
  let H := (F ×ₖ Kernel.const A (fair ℕ)).map replayShift
  have hH (a : A) : H a=((F a).prod (fair ℕ)).map replayShift := by
    rw [Kernel.map_apply _ measurable_replayShift,Kernel.prod_apply,Kernel.const_apply]
  have hW (a : A) : W a=(D a).map xorDifference := Kernel.map_apply _ measurable_xorDifference _
  have mass (a : A) : W a univ=D a univ := by
    rw [hW,Measure.map_apply measurable_xorDifference MeasurableSet.univ,preimage_univ]
  refine ⟨H,fun a=>?_ ,?_,?_⟩
  · rw [hH]
    exact replayShift_both_fair (F a)
  · intro a b eq
    have eD : D a=D b := controlledSuccessKernel_congr RS mRS T (hT eq) (by
      ext z
      change xorDifference z∈JointSection S a ↔ xorDifference z∈JointSection S b
      rw [hS eq])
    have eW : W a=W b := by rw [hW,hW,eD]
    rw [hH,hH,show F a=F b by
      rw [show F = normalizeOr W _ from rfl,normalizeOr_at,normalizeOr_at,eW]]
  · intro a q qx _ hq
    have hAC : q.restrict (R a)≪D a := controlledSuccessKernel_dominates RS mRS T a (tfin a) q hq
    by_cases w0 : W a univ=0
    · have d0 : D a univ=0 := (mass a).symm.trans w0
      have q0 : q (R a)=0 := by
        have h := hAC d0
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
        exact h
      rw [q0]
      exact bot_le
    · have carr : ∀ᵐ v ∂W a,v∈JointSection S a := by
        rw [hW]
        change ∀ᵐ v ∂(D a).map xorDifference,(a,v)∈S
        exact (ae_map_iff measurable_xorDifference.aemeasurable
          (measurable_jointSection mS a)).2 (controlledSuccessKernel_carries RS mRS T a)
      have wc : (W a) (JointSection S a)ᶜ=0 := ae_iff.1 carr
      have f0 : F a (JointSection S a)ᶜ=0 := by
        rw [show F=normalizeOr W _ from rfl,normalizeOr_at,ite_eq_right w0,
          Measure.smul_apply,smul_eq_mul,wc,mul_zero]
      have pri : H a (R a)=1 := by
        have ed : replayShift ⁻¹' (R a)=JointSection S a ×ˢ univ := by
          ext w
          change xorDifference (replayShift w)∈JointSection S a ↔ w.1∈JointSection S a ∧ True
          rw [xorDifference_replayShift]
          simp
        rw [hH,Measure.map_apply measurable_replayShift
          (measurable_xorDifference (measurable_jointSection mS a)),ed,Measure.prod_prod,measure_univ,mul_one]
        simpa only [f0,add_zero,measure_univ] using measure_add_measure_compl
          (μ:=F a) (measurable_jointSection mS a)
      rw [pri]
      have qmass : q univ=1 := by rw [← Measure.fst_univ,qx,measure_univ]
      exact (measure_mono (subset_univ _)).trans_eq qmass

#print axioms simultaneous_improvement_fair_difference
end
end InvariantsUniversality.Transport.SimultaneousImprovement

public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SharpRepair
noncomputable section
variable {A W X Y : Type*} [MeasurableSpace A] [MeasurableSpace W]
  [MeasurableSpace X] [MeasurableSpace Y]

def positiveMixWeight (n : ℕ) : ℝ≥0∞ := 2⁻¹*(2⁻¹)^n

theorem positiveMixWeight_ne_zero (n : ℕ) : positiveMixWeight n≠0 := by
  unfold positiveMixWeight
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

theorem positiveMixWeight_total : (∑' n,positiveMixWeight n)=1 := by
  simp only [positiveMixWeight,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def positiveMixture (K : ℕ→Kernel A W) : Kernel A W :=
  Kernel.sum (fun n => kernelScale (K n) (fun _=>positiveMixWeight n) measurable_const)

theorem positiveMixture_at (K : ℕ→Kernel A W) (a : A) :
    positiveMixture K a=Measure.sum (fun n=>positiveMixWeight n • K n a) := by
  simp only [positiveMixture,Kernel.sum_apply,kernelScale_at]

theorem positiveMixture_absolutelyContinuous (K : ℕ→Kernel A W) (a : A) (n : ℕ) :
    K n a≪positiveMixture K a := by
  rw [positiveMixture_at]
  exact Measure.absolutelyContinuous_sum_right n
    (Measure.absolutelyContinuous_smul (positiveMixWeight_ne_zero n))

theorem positiveMixture_mass (K : ℕ→Kernel A W) (a : A)
    (h : ∀ n,K n a univ=1) : positiveMixture K a univ=1 := by
  rw [positiveMixture_at,Measure.sum_apply _ MeasurableSet.univ]
  simpa only [Measure.smul_apply,smul_eq_mul,h,mul_one] using positiveMixWeight_total

theorem positiveMixture_fst (K : ℕ→Kernel A (X×Y)) (a : A) (μ : Measure X)
    (h : ∀ n,(K n a).fst=μ) : (positiveMixture K a).fst=μ := by
  ext s hs
  rw [Measure.fst_apply hs,positiveMixture_at,Measure.sum_apply _ (measurable_fst hs)]
  simp_rw [Measure.smul_apply,smul_eq_mul,← Measure.fst_apply hs,h,
    ENNReal.tsum_mul_right,positiveMixWeight_total,one_mul]

theorem positiveMixture_snd (K : ℕ→Kernel A (X×Y)) (a : A) (ν : Measure Y)
    (h : ∀ n,(K n a).snd=ν) : (positiveMixture K a).snd=ν := by
  ext s hs
  rw [Measure.snd_apply hs,positiveMixture_at,Measure.sum_apply _ (measurable_snd hs)]
  simp_rw [Measure.smul_apply,smul_eq_mul,← Measure.snd_apply hs,h,
    ENNReal.tsum_mul_right,positiveMixWeight_total,one_mul]

theorem positiveMixture_invariant (K : ℕ→Kernel A W) {a b : A}
    (h : ∀ n,K n a=K n b) : positiveMixture K a=positiveMixture K b := by
  simp only [positiveMixture_at,h]

structure Assignment (E : Setoid A) (Q : Set (Measure W)) where
  law : Kernel A W
  valid : ∀ a,law a∈Q
  invariant : ∀ ⦃a b⦄,E.r a b → law a=law b

def score (S : Set (A×W)) (E : Setoid A) (Q : Set (Measure W))
    (c : Assignment E Q) (a : A) : ℝ≥0∞ :=
  c.law a (JointSection S a)

def uniformScore (S : Set (A×W)) (E : Setoid A) (Q : Set (Measure W))
    (c : Assignment E Q) : ℝ≥0∞ :=
  min 1 (⨅ a,score S E Q c a)

/-- The exact consequences of one physical controlled improvement:
pointwise domination of any specified assignment sequence, attainment
of the best uniform guarantee, and common optimization from one
sequence which approaches all individual optima pointwise. -/
theorem simultaneous_improvement_limit_consequences
    (E : Setoid A) (S : Set (A×W)) (Q B : Set (Measure W))
    (p : Measure W) (pQ : p∈Q) (qprob : ∀ q∈Q,q univ=1)
    (mixB : ∀ (f : ℕ→Measure W), (∀ n,f n∈Q) →
      Measure.sum (fun n=>positiveMixWeight n • f n)∈B)
    (solve : ∀ (T : Kernel A W), (∀ a,IsFiniteMeasure (T a)) →
      (∀ a,T a∈B) → (∀ ⦃a b⦄,E.r a b → T a=T b) →
      ∃ c : Assignment E Q, ∀ a q, q∈Q → q.restrict (JointSection S a) ≪ T a →
        q (JointSection S a) ≤ score S E Q c a) :
    (∀ f : ℕ→Assignment E Q, ∃ c : Assignment E Q,∀ n a,
      score S E Q (f n) a ≤ score S E Q c a) ∧
    (∃ c : Assignment E Q,uniformScore S E Q c=⨆ f : Assignment E Q,uniformScore S E Q f) ∧
    (∀ f : ℕ→Assignment E Q,
      (∀ a, (⨆ q : Q,q.val (JointSection S a))≤⨆ n,score S E Q (f n) a) →
      ∃ c : Assignment E Q,∀ a,score S E Q c a=⨆ q : Q,q.val (JointSection S a)) := by
  classical
  let c0 : Assignment E Q := ⟨Kernel.const A p,fun _=>pQ,fun {_ _} _=>by rw [Kernel.const_apply,Kernel.const_apply]⟩
  have dom (f : ℕ→Assignment E Q) : ∃ c : Assignment E Q,∀ n a,
      score S E Q (f n) a≤score S E Q c a := by
    let K n := (f n).law
    let T := positiveMixture K
    have fin (a : A) : IsFiniteMeasure (T a) := ⟨(positiveMixture_mass K a
      (fun n=>qprob _ ((f n).valid a))).trans_lt ENNReal.one_lt_top⟩
    have mem (a : A) : T a∈B := by
      rw [show T a=Measure.sum (fun n=>positiveMixWeight n • K n a) from positiveMixture_at K a]
      exact mixB _ (fun n=>(f n).valid a)
    obtain ⟨c,hc⟩ := solve T fin mem
      (fun {_ _} e=>positiveMixture_invariant K (fun n=>(f n).invariant e))
    exact ⟨c,fun n a=>hc a (K n a) ((f n).valid a)
      (Measure.restrict_le_self.absolutelyContinuous.trans (positiveMixture_absolutelyContinuous K a n))⟩
  refine ⟨dom,?_,?_⟩
  · have v1 : (⨆ f : Assignment E Q,uniformScore S E Q f)≤1 :=
      iSup_le fun _=>min_le_left _ _
    obtain ⟨f,hf⟩ := exists_cofinal_ennreal_list c0 (uniformScore S E Q)
      (ne_of_lt (v1.trans_lt ENNReal.one_lt_top))
    obtain ⟨c,hc⟩ := dom f
    refine ⟨c,le_antisymm (le_iSup _ c) ?_⟩
    rw [← hf]
    exact iSup_le fun n=>min_le_min_left _ (iInf_mono (hc n))
  · intro f hf
    obtain ⟨c,hc⟩ := dom f
    exact ⟨c,fun a=>le_antisymm (le_iSup (fun q : Q=>q.val (JointSection S a)) ⟨c.law a,c.valid a⟩)
      ((hf a).trans (iSup_le (fun n=>hc n a)))⟩

#print axioms simultaneous_improvement_limit_consequences
end
end InvariantsUniversality.Transport.SimultaneousImprovement

public section
open Function MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair
noncomputable section
variable {A W X Y : Type*} [MeasurableSpace A] [MeasurableSpace W]
  [MeasurableSpace X] [MeasurableSpace Y]

structure ImprovementResult (E : Setoid A) (S : Set (A×W)) (Q B : Set (Measure W)) : Prop where
  controlled : ∀ (T : Kernel A W), (∀ a,IsFiniteMeasure (T a)) →
    (∀ a,T a∈B) → (∀ ⦃a b⦄,E.r a b → T a=T b) →
    ∃ c : Assignment E Q, ∀ a q, q∈Q → q.restrict (JointSection S a) ≪ T a →
      q (JointSection S a) ≤ score S E Q c a
  sequence : ∀ f : ℕ→Assignment E Q, ∃ c : Assignment E Q,∀ n a,
    score S E Q (f n) a ≤ score S E Q c a
  uniform : ∃ c : Assignment E Q,uniformScore S E Q c=⨆ f : Assignment E Q,uniformScore S E Q f
  pointwise : ∀ f : ℕ→Assignment E Q,
    (∀ a, (⨆ q : Q,q.val (JointSection S a))≤⨆ n,score S E Q (f n) a) →
    ∃ c : Assignment E Q,∀ a,score S E Q c a=⨆ q : Q,q.val (JointSection S a)

theorem improvementResult_of_controlled
    (E : Setoid A) (S : Set (A×W)) (Q B : Set (Measure W))
    (p : Measure W) (pQ : p∈Q) (qprob : ∀ q∈Q,q univ=1)
    (mixB : ∀ (f : ℕ→Measure W), (∀ n,f n∈Q) →
      Measure.sum (fun n=>positiveMixWeight n • f n)∈B)
    (solve : ∀ (T : Kernel A W), (∀ a,IsFiniteMeasure (T a)) →
      (∀ a,T a∈B) → (∀ ⦃a b⦄,E.r a b → T a=T b) →
      ∃ c : Assignment E Q, ∀ a q, q∈Q → q.restrict (JointSection S a) ≪ T a →
        q (JointSection S a) ≤ score S E Q c a) :
    ImprovementResult E S Q B := by
  obtain ⟨x,y,z⟩ := simultaneous_improvement_limit_consequences E S Q B p pQ qprob mixB solve
  exact ⟨solve,x,y,z⟩

theorem printed_simultaneous_improvement_fixed_first_in_band [StandardBorelSpace X]
    (E : Setoid A) (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄, E.r a b → JointSection S a=JointSection S b)
    (B : PositiveFiniteBand (X×Y)) (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Measure (X×Y)) [IsFiniteMeasure p] (pB : p∈B.laws) (pμ : p.fst=μ) :
    ImprovementResult E S {p | p.fst=μ ∧ p∈B.laws} B.laws := by
  let Q : Set (Measure (X×Y)) := {p | p.fst=μ ∧ p∈B.laws}
  change ImprovementResult E S Q B.laws
  have qp : ∀ q∈Q,q univ=1 := by
    intro q hq
    change q.fst=μ ∧ q∈B.laws at hq
    rw [← Measure.fst_univ,hq.1,measure_univ]
  apply improvementResult_of_controlled E S Q B.laws p ⟨pμ,pB⟩ qp
  · intro f hf
    let U : ℕ→Measure (X×Y) := fun n=>positiveMixWeight n • f n
    have u1 : (Measure.sum U) univ=1 := by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simpa only [U,Measure.smul_apply,smul_eq_mul,qp _ (hf _),mul_one] using positiveMixWeight_total
    have ufin : IsFiniteMeasure (Measure.sum U) := ⟨u1.trans_lt ENNReal.one_lt_top⟩
    apply B.sum_mem U _ ufin
    intro n
    have ff : IsFiniteMeasure (f n) := ⟨(qp _ (hf n)).trans_lt ENNReal.one_lt_top⟩
    exact B.ac (f n) (hf n).2 ff (U n) (isFiniteMeasure_of_le _ (Measure.le_sum U n))
      Measure.smul_absolutelyContinuous
  · intro T tf tB ti
    obtain ⟨H,hH,hi,hs⟩ := simultaneous_improvement_fixed_first_in_band E S mS hS T tf ti B tB μ p pB pμ
    exact ⟨⟨H,hH,hi⟩,fun a q hq hac=>hs a q hq.1 hac⟩

theorem printed_simultaneous_improvement_two_marginals [StandardBorelSpace X] [StandardBorelSpace Y]
    (E : Setoid A) (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄, E.r a b → JointSection S a=JointSection S b)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : ∀ a,physicalRepairDepth (JointSection S a)≠∞) :
    ImprovementResult E S {p | p.fst=μ ∧ p.snd=ν} univ := by
  let Q : Set (Measure (X×Y)) := {p | p.fst=μ ∧ p.snd=ν}
  have qp : ∀ q∈Q,q univ=1 := by
    intro q hq
    change q.fst=μ ∧ q.snd=ν at hq
    rw [← Measure.fst_univ,hq.1,measure_univ]
  apply improvementResult_of_controlled E S Q univ (μ.prod ν) ⟨Measure.fst_prod,Measure.snd_prod⟩ qp
    (fun _ _=>mem_univ _)
  intro T tf _ ti
  obtain ⟨H,hH,hi,hs⟩ := simultaneous_improvement_two_marginals E S mS hS T tf ti μ ν hd
  exact ⟨⟨H,hH,hi⟩,fun a q hq hac=>hs a q hq.1 hq.2 hac⟩

theorem printed_simultaneous_improvement_fair_difference
    (E : Setoid A) (S : Set (A×FairTape)) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄, E.r a b → JointSection S a=JointSection S b) :
    let R := (fun z : A×(FairTape×FairTape)=>(z.1,xorDifference z.2)) ⁻¹' S
    ImprovementResult E R {p | p.fst=fair ℕ ∧ p.snd=fair ℕ} univ := by
  intro R
  let Q : Set (Measure (FairTape×FairTape)) := {p | p.fst=fair ℕ ∧ p.snd=fair ℕ}
  have qp : ∀ q∈Q,q univ=1 := by
    intro q hq
    change q.fst=fair ℕ ∧ q.snd=fair ℕ at hq
    rw [← Measure.fst_univ,hq.1,measure_univ]
  apply improvementResult_of_controlled E R Q univ ((fair ℕ).prod (fair ℕ))
    ⟨Measure.fst_prod,Measure.snd_prod⟩ qp (fun _ _=>mem_univ _)
  intro T tf _ ti
  obtain ⟨H,hH,hi,hs⟩ := simultaneous_improvement_fair_difference E S mS hS T tf ti
  exact ⟨⟨H,hH,hi⟩,fun a q hq hac=>hs a q hq.1 hq.2 hac⟩

#print axioms printed_simultaneous_improvement_fixed_first_in_band
#print axioms printed_simultaneous_improvement_two_marginals
#print axioms printed_simultaneous_improvement_fair_difference
end
end InvariantsUniversality.Transport.SimultaneousImprovement

public section
open Function MeasureTheory Filter Set Topology
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
variable {W : Type*} [MeasurableSpace W]

def finiteMeasureVariationGap (p q : Measure W)
    (hp : IsFiniteMeasure p) (hq : IsFiniteMeasure q) : ℝ≥0∞ :=
  let := hp
  let := hq
  (p.toSignedMeasure-q.toSignedMeasure).totalVariation univ

theorem finiteMeasureVariationGap_of_le (p q : Measure W)
    (hp : IsFiniteMeasure p) (hq : IsFiniteMeasure q) (h : q≤p) :
    finiteMeasureVariationGap p q hp hq = p univ-q univ := by
  let := hp
  let := hq
  change (p.toSignedMeasure-q.toSignedMeasure).totalVariation univ = _
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart,
    Measure.sub_eq_zero_of_le h,add_zero,Measure.sub_apply MeasurableSet.univ h]

/-- The positive part of a total-variation norm-closed order ideal.
The limit premise uses full signed total variation, not narrow or
setwise convergence. Natural scaling is part of the ideal law. -/
structure PositiveNormClosedMeasureIdeal (W : Type*) [MeasurableSpace W] where
  laws : Set (Measure W)
  solid : ∀ p∈laws, ∀ q : Measure W, q≤p → q∈laws
  add_mem : ∀ p∈laws, ∀ q∈laws, IsFiniteMeasure p → IsFiniteMeasure q → p+q∈laws
  nat_mul_mem : ∀ p∈laws, IsFiniteMeasure p → ∀ n : ℕ, (n : ℝ≥0∞) • p∈laws
  closed : ∀ (p : ℕ→Measure W) (q : Measure W),
    ∀ (hp : ∀ n,IsFiniteMeasure (p n)) (hq : IsFiniteMeasure q),
      (∀ n,p n∈laws) →
      Tendsto (fun n=>finiteMeasureVariationGap q (p n) hq (hp n)) atTop (𝓝 0) → q∈laws

theorem PositiveNormClosedMeasureIdeal.mem_of_increasing_masses
    (B : PositiveNormClosedMeasureIdeal W) (p : ℕ→Measure W) (q : Measure W)
    (hq : IsFiniteMeasure q) (h : ∀ n,p n≤q) (hm : Monotone (fun n=>p n univ))
    (hMass : (⨆ n,p n univ)=q univ) (hB : ∀ n,p n∈B.laws) :
    q∈B.laws := by
  let := hq
  let pfin (n : ℕ) : IsFiniteMeasure (p n) := isFiniteMeasure_of_le _ (h n)
  apply B.closed p q pfin hq hB
  have ht : Tendsto (fun n=>p n univ) atTop (𝓝 (q univ)) :=
    hMass ▸ tendsto_atTop_iSup hm
  have hz := (ENNReal.continuous_sub_left (measure_ne_top q univ)).continuousAt.tendsto.comp ht
  convert hz using 1
  · funext n
    exact finiteMeasureVariationGap_of_le q (p n) hq (pfin n) (h n)
  · simp

theorem PositiveNormClosedMeasureIdeal.mem_of_ac
    (B : PositiveNormClosedMeasureIdeal W) (ρ : Measure W) (ρB : ρ∈B.laws)
    (ρf : IsFiniteMeasure ρ) (q : Measure W) (qf : IsFiniteMeasure q) (hq : q≪ρ) :
    q∈B.laws := by
  let := ρf
  let := qf
  let f := q.rnDeriv ρ
  let d (n : ℕ) (x : W) := min (f x) n
  let p (n : ℕ) := ρ.withDensity (d n)
  have mf : Measurable f := Measure.measurable_rnDeriv _ _
  have md (n : ℕ) : Measurable (d n) := mf.min measurable_const
  have dq : ρ.withDensity f=q := Measure.withDensity_rnDeriv_eq _ _ hq
  have dm : Monotone d := fun _ _ h x=>min_le_min_left _ (Nat.cast_le.2 h)
  apply B.mem_of_increasing_masses p q qf
  · intro n
    rw [← dq]
    exact withDensity_mono (Eventually.of_forall (fun _=>min_le_left _ _))
  · intro i j hij
    exact (withDensity_mono (Eventually.of_forall (dm hij))) univ
  · rw [← dq,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simp_rw [p,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [← lintegral_iSup md dm]
    congr 1
    funext x
    change (⨆ n : ℕ,min (f x) n)=f x
    rw [show (fun n : ℕ=>min (f x) n)=(fun n : ℕ=>f x⊓(n:ℝ≥0∞)) from rfl,
      ← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  · intro n
    apply B.solid _ (B.nat_mul_mem ρ ρB ρf n)
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun _=>min_le_right _ _)

theorem PositiveNormClosedMeasureIdeal.mem_of_countable_sum
    (B : PositiveNormClosedMeasureIdeal W) (p : ℕ→Measure W)
    (hB : ∀ n,p n∈B.laws) (h : IsFiniteMeasure (Measure.sum p)) :
    Measure.sum p∈B.laws := by
  let f (n : ℕ) := ∑ i ∈ Finset.range n,p i
  have hf (n : ℕ) : f n≤Measure.sum p := by
    apply Measure.le_iff.2
    intro s ms
    rw [show f n=∑ i ∈ Finset.range n,p i from rfl,Measure.finsetSum_apply _ _ s,Measure.sum_apply _ ms]
    exact ENNReal.sum_le_tsum _
  apply B.mem_of_increasing_masses f (Measure.sum p) h hf
  · apply monotone_nat_of_le_succ
    intro n
    rw [show f (n+1)=f n+p n from Finset.sum_range_succ p n,Measure.add_apply]
    exact le_self_add
  · simp only [f,Measure.finsetSum_apply _ _ univ,Measure.sum_apply _ MeasurableSet.univ]
    exact ENNReal.tsum_eq_iSup_nat.symm
  · intro n
    induction n with
    | zero =>
      exact B.solid (p 0) (hB 0) 0 (Measure.zero_le _)
    | succ n ih =>
      rw [show f (n+1)=f n+p n from Finset.sum_range_succ p n]
      exact B.add_mem _ ih _ (hB n)
        (isFiniteMeasure_of_le _ (hf n)) (isFiniteMeasure_of_le _ (Measure.le_sum p n))

def PositiveNormClosedMeasureIdeal.toBand (B : PositiveNormClosedMeasureIdeal W) : PositiveFiniteBand W :=
  ⟨B.laws,B.mem_of_ac,B.add_mem,B.mem_of_countable_sum⟩

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X]

theorem printed_simultaneous_improvement_fixed_first_normClosedIdeal
    (E : Setoid A) (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,E.r a b → JointSection S a=JointSection S b)
    (B : PositiveNormClosedMeasureIdeal (X×Y)) (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Measure (X×Y)) [IsFiniteMeasure p] (pB : p∈B.laws) (pμ : p.fst=μ) :
    ImprovementResult E S {p | p.fst=μ ∧ p∈B.laws} B.laws := by
  simpa only [PositiveNormClosedMeasureIdeal.toBand] using
    printed_simultaneous_improvement_fixed_first_in_band E S mS hS B.toBand μ p
      (show p∈B.toBand.laws by simpa only [PositiveNormClosedMeasureIdeal.toBand] using pB) pμ

#print axioms printed_simultaneous_improvement_fixed_first_normClosedIdeal
end
end InvariantsUniversality.Transport.SimultaneousImprovement
