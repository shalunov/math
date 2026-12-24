module
public import PrintedIndependentObservations
import all PrintedIndependentObservations
public import PrintedEveryFiniteBudget
import all PrintedEveryFiniteBudget
import all SharpRepairFrontierMaps
public section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.IndependentGraphBudget
open InvariantsUniversality.Transport.CountBudget
namespace InvariantsUniversality.Transport.GraphHull
noncomputable section
set_option linter.unusedSectionVars false
variable {A X I : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]

def NullCountableFiber (ρ : Measure (A×X)) : Prop :=
  ∀ E : Set (A×X), MeasurableSet E → (∀ a, (Prod.mk a ⁻¹' E).Countable) → ρ E=0

theorem joining_point_mass_measurable (ρ : Measure (A×X)) :
    Measurable (fun z : A×X => stdCondKernel ρ z.1 {z.2}) := by
  let κ := stdCondKernel ρ
  let L : Kernel (A×X) X := κ.comap Prod.fst measurable_fst
  let D : Set ((A×X)×X) := {w | w.1.2 = w.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst.snd measurable_snd
  have hm := Kernel.measurable_kernel_prodMk_left (κ:=L) hD
  have he : (fun z : A×X => L z (Prod.mk z ⁻¹' D)) =
      (fun z : A×X => stdCondKernel ρ z.1 {z.2}) := by
    funext z
    change stdCondKernel ρ z.1 (Prod.mk z ⁻¹' D) = _
    congr 1
    ext y
    exact eq_comm
  rwa [he] at hm

theorem nullCountableFiber_iff_diffuse (ρ : Measure (A×X)) [IsFiniteMeasure ρ] :
    NullCountableFiber ρ ↔ ∀ᵐ a ∂ρ.fst, NullSingletonClass (stdCondKernel ρ a) := by
  constructor
  · intro h
    let E : Set (A×X) := {z | stdCondKernel ρ z.1 {z.2}≠0}
    have hE : MeasurableSet E := (measurableSet_eq_fun (joining_point_mass_measurable ρ) measurable_const).compl
    have hC (a : A) : (Prod.mk a ⁻¹' E).Countable :=
      Set.countable_coe_iff.mp (graphMassAtom_countable (stdCondKernel ρ a))
    have h0 : ρ E=0 := h E hE hC
    have hs := conditionalStandard_support ρ hE h0
    exact hs.mono fun a ha => ⟨fun x => by
      by_contra hx
      exact hx ((measure_mono_null (singleton_subset_iff.mpr hx) ha))⟩
  · intro hα E hE hC
    rw [conditionalStandard_compProd ρ,Measure.compProd_apply hE]
    have hh : (fun a => stdCondKernel ρ a (Prod.mk a ⁻¹' E)) =ᵐ[ρ.fst] 0 :=
      hα.mono (fun a ha => by
        let _ : NullSingletonClass (stdCondKernel ρ a) := ha
        exact (hC a).measure_zero (stdCondKernel ρ a))
    simpa using (lintegral_congr_ae hh)

theorem NullCountableFiber.of_ac {ρ σ : Measure (A×X)} (hρ : NullCountableFiber ρ)
    (h : σ ≪ ρ) : NullCountableFiber σ :=
  fun E hE hC => h (hρ E hE hC)

theorem NullCountableFiber.sum {K : Type*} (ρ : K→Measure (A×X))
    (h : ∀ k, NullCountableFiber (ρ k)) : NullCountableFiber (Measure.sum ρ) := by
  intro E hE hC
  rw [Measure.sum_apply _ hE]
  simp [fun k => h k E hE hC]

theorem NullCountableFiber.mapT {B : Type*} [MeasurableSpace B] {ρ : Measure (A×X)}
    (h : NullCountableFiber ρ) {f : A→B} (hf : Measurable f) :
    NullCountableFiber (ρ.map (Prod.map f id)) := by
  let F := Prod.map f (id : X→X)
  have hF : Measurable F := hf.prodMap measurable_id
  intro E hE hC
  rw [Measure.map_apply hF hE]
  exact h _ (hF hE) fun a => hC (f a)

theorem NullCountableFiber.adjoin_countable [Countable I] [MeasurableSpace I]
    {ρ : Measure (A×X)} (h : NullCountableFiber ρ) {f : A×X→I} (hf : Measurable f) :
    NullCountableFiber (ρ.map (fun z => ((z.1,f z),z.2))) := by
  let F := fun z : A×X => ((z.1,f z),z.2)
  have hF : Measurable F := (measurable_fst.prodMk hf).prodMk measurable_snd
  intro E hE hC
  rw [Measure.map_apply hF hE]
  apply h _ (hF hE)
  intro a
  refine (Set.countable_iUnion (fun i : I => hC (a,i))).mono ?_
  exact fun x hx => mem_iUnion.mpr ⟨f (a,x),hx⟩

theorem NullCountableFiber.observation_refine [Countable I] [MeasurableSpace I]
    (μ : Measure X) {t : X→A} {f : X→I}
    (ht : Measurable t) (hf : Measurable f)
    (h : NullCountableFiber (observationLaw μ t)) :
    NullCountableFiber (observationLaw μ (fun x => (t x,f x))) := by
  have H := h.adjoin_countable (hf.comp measurable_snd)
  let F := fun x : X => (t x,x)
  let G := fun z : A×X => ((z.1,f z.2),z.2)
  have hF : Measurable F := ht.prodMk measurable_id
  have hG : Measurable G := (measurable_fst.prodMk (hf.comp measurable_snd)).prodMk measurable_snd
  change NullCountableFiber ((μ.map F).map G) at H
  rw [Measure.map_map hG hF] at H
  exact H

#print axioms nullCountableFiber_iff_diffuse
#print axioms NullCountableFiber.observation_refine
theorem NullCountableFiber.add {ρ σ : Measure (A×X)}
    (hρ : NullCountableFiber ρ) (hσ : NullCountableFiber σ) :
    NullCountableFiber (ρ+σ) := by
  intro E he hc
  rw [Measure.add_apply,hρ E he hc,hσ E he hc,zero_add]

theorem nullCountableFiber_observation_weight {t : X→A} (ht : Measurable t)
    {μ : Measure X} {d : X→ℝ≥0∞} (hd : Measurable d)
    (h : NullCountableFiber (observationLaw (μ.withDensity d) t)) :
    NullCountableFiber (observationLaw (μ.restrict {x | d x≠0}) t) := by
  intro E hE hC
  change ((μ.restrict {x | d x≠0}).map (fun x => (t x,x))) E=0
  let F := fun x => (t x,x)
  have hF : Measurable F := ht.prodMk measurable_id
  change ((μ.restrict {x | d x≠0}).map F) E=0
  rw [Measure.map_apply hF hE]
  have hz := h E hE hC
  change ((μ.withDensity d).map (fun x => (t x,x))) E=0 at hz
  change ((μ.withDensity d).map F) E=0 at hz
  rw [Measure.map_apply hF hE] at hz
  have hPre : {x | ¬F x∉E} = F ⁻¹' E := by ext x; simp
  have he : ∀ᵐ x ∂μ.withDensity d, F x∉E := ae_iff.mpr (by rwa [hPre])
  have hr : ∀ᵐ x ∂μ.restrict {x | d x≠0}, F x∉E :=
    (ae_withDensity_iff_ae_restrict hd).mp he
  simpa only [hPre] using ae_iff.mp hr

theorem nullCountableFiber_constant_observation (μ : Measure X) [NullSingletonClass μ]
    (a₀ : A) :
    NullCountableFiber (observationLaw μ (fun _ => a₀)) := by
  intro E hE hc
  change (μ.map (Prod.mk a₀)) E=0
  rw [Measure.map_apply measurable_prodMk_left hE]
  exact (hc a₀).measure_zero μ

theorem nullCountableFiber_observation_split (μ : Measure X) {D : Set X} (hD : MeasurableSet D)
    {t : X→A} (ht : Measurable t)
    (h₁ : NullCountableFiber (observationLaw (μ.restrict D) t))
    (h₂ : NullCountableFiber (observationLaw (μ.restrict Dᶜ) t)) :
    NullCountableFiber (observationLaw μ t) := by
  have e : observationLaw μ t = observationLaw (μ.restrict D) t + observationLaw (μ.restrict Dᶜ) t := by
    change μ.map (fun x => (t x,x)) =
      (μ.restrict D).map (fun x => (t x,x)) + (μ.restrict Dᶜ).map (fun x => (t x,x))
    have hF : Measurable (fun x => (t x,x)) := ht.prodMk measurable_id
    rw [← Measure.map_add _ _ hF,Measure.restrict_add_restrict_compl hD]
  exact e.symm ▸ h₁.add h₂

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

theorem actual_diffuse_weighted_residual_sheet (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (d : X→ℝ≥0∞) (hd : Measurable d) (hb : ∀ x, d x≤1)
    (η : Measure Y) [IsFiniteMeasure η] (he : (∫⁻ x, d x ∂μ)=η univ) :
    ∃ t : X→Y, Measurable t ∧ (μ.withDensity d).map t = η ∧
      NullCountableFiber (observationLaw μ t) := by
  classical
  let D := {x : X | d x≠0}
  have hD : MeasurableSet D := (measurableSet_eq_fun hd measurable_const).compl
  let m := μ.withDensity d
  have hm : m≤μ := (withDensity_mono (μ := μ) (show d ≤ᵐ[μ] 1 from ae_of_all _ hb)).trans_eq withDensity_one
  have _ : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
  have _ : NullSingletonClass m := ⟨fun x => le_antisymm ((hm _).trans_eq (measure_singleton x)) bot_le⟩
  have eM : m univ=(η.prod uniformReal) univ := by
    rw [← (univ_prod_univ : (univ : Set Y)×ˢ(univ : Set ℝ) = univ),Measure.prod_prod,measure_univ (μ := uniformReal),mul_one]
    exact (withDensity_apply _ MeasurableSet.univ).trans (by rwa [setLIntegral_univ])
  obtain ⟨Q,hQ⟩ := physical_finite_atomless_push m (η.prod uniformReal) eM
  let t := D.piecewise (Prod.fst ∘ Q) (fun _ => Classical.choice inferInstance)
  have ht : Measurable t := (measurable_fst.comp hQ.measurable).ite hD measurable_const
  have hDa : ∀ᵐ x ∂m, x∈D := (ae_withDensity_iff hd).mpr (ae_of_all _ fun _ h => h)
  have hTae : t =ᵐ[m] Prod.fst ∘ Q := hDa.mono (fun x hx => by simp [t,hx])
  have hTm : m.map t=η := by
    rw [Measure.map_congr hTae,← Measure.map_map measurable_fst hQ.measurable,hQ.map_eq,
      Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨t,ht,hTm,?_⟩
  have hAux : m.map (fun x => (t x,(Q x).2))=η.prod uniformReal := by
    have e : (fun x => (t x,(Q x).2)) =ᵐ[m] Q := hTae.mono (fun x hx => Prod.ext hx rfl)
    rw [Measure.map_congr e,hQ.map_eq]
  have hDiffuse := (conditional_diffuse_iff_independent_real m ht).mpr
    ⟨Prod.snd ∘ Q,measurable_snd.comp hQ.measurable,hTm.symm ▸ hAux⟩
  have hρ : NullCountableFiber (observationLaw m t) := (nullCountableFiber_iff_diffuse _).mpr
    ((observationLaw_fst m ht).symm ▸ hDiffuse)
  refine nullCountableFiber_observation_split μ hD ht (nullCountableFiber_observation_weight ht hd hρ) ?_
  have ht' : t =ᵐ[μ.restrict Dᶜ] (fun _ => Classical.choice inferInstance) := by
    apply (ae_restrict_mem hD.compl).mono
    exact fun x hx => by
      have hx' : x∉D := hx
      simp [t,hx']
  have e : observationLaw (μ.restrict Dᶜ) t =
      observationLaw (μ.restrict Dᶜ) (fun _ => Classical.choice inferInstance) := by
    unfold observationLaw
    exact Measure.map_congr (ht'.mono fun _ h => Prod.ext h rfl)
  have _ : NullSingletonClass (μ.restrict Dᶜ) := ⟨fun x =>
    le_antisymm ((Measure.restrict_le_self (μ := μ) (s := Dᶜ) {x}).trans_eq (measure_singleton x)) bot_le⟩
  rw [e]
  exact nullCountableFiber_constant_observation (μ.restrict Dᶜ) _

#print axioms actual_diffuse_weighted_residual_sheet

section MarkedGrid
variable {J : Type*} [Encodable J] [Nonempty J] [DecidableEq J]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable {S : X→A} (hS : Measurable S)
variable (p : J→X→ℝ≥0∞) (mp : ∀ j, Measurable (p j))
variable (hp : ∀ x, (∑' j,p j x)=1)

def observationCondMean (f : X→ℝ≥0∞) (a : A) :=
    ∫⁻ x, f x ∂stdCondKernel (observationLaw μ S) a

theorem observationCondMean_measurable (f : X→ℝ≥0∞) (mf : Measurable f) :
    Measurable (observationCondMean μ (S:=S) f) :=
  mf.lintegral_kernel

include mp hp in
theorem observationCondMean_sums (a : A) :
    (∑' j, observationCondMean μ (S:=S) (p j) a)=1 := by
  unfold observationCondMean
  rw [← lintegral_tsum (fun j => (mp j).aemeasurable)]
  simp_rw [hp,lintegral_const,measure_univ,mul_one]

include hS in
theorem observationCondMean_integrated (f : X→ℝ≥0∞) (mf : Measurable f)
    {B : Set A} (hB : MeasurableSet B) :
    (∫⁻ a in B, observationCondMean μ (S:=S) f a ∂(μ.map S)) =
      ∫⁻ x in S ⁻¹' B, f x ∂μ := by
  let ρ := observationLaw μ S
  have hr := Measure.setLIntegral_compProd (μ:=ρ.fst) (κ:=stdCondKernel ρ)
    (mf.comp measurable_snd) hB (t:=univ) MeasurableSet.univ
  rw [← conditionalStandard_compProd ρ] at hr
  simp only [setLIntegral_univ] at hr
  rw [show ρ.fst=μ.map S from observationLaw_fst μ hS] at hr
  change (∫⁻ a in B, ∫⁻ x, f x ∂stdCondKernel ρ a ∂μ.map S) = _
  change (∫⁻ z in B×ˢ(univ:Set X), f z.2 ∂ρ) =
     (∫⁻ a in B, ∫⁻ x, f x ∂stdCondKernel ρ a ∂μ.map S) at hr
  rw [← hr]
  let q := fun x : X => (S x,x)
  have mq : Measurable q := hS.prodMk measurable_id
  change (∫⁻ z in B×ˢ(univ:Set X), f z.2 ∂(μ.map q))=_
  rw [Measure.restrict_map mq (hB.prod MeasurableSet.univ)]
  change (∫⁻ z, (f ∘ Prod.snd) z ∂(μ.restrict (q ⁻¹' (B×ˢ(univ:Set X)))).map q)=_
  rw [lintegral_map (mf.comp measurable_snd) mq]
  rw [show q ⁻¹' (B×ˢ(univ:Set X)) = S ⁻¹' B by ext x; simp [q]]; rfl

include hS in
theorem observationCondMean_carrier [MeasurableEq A] :
    ∀ᵐ a ∂μ.map S, ∀ᵐ x ∂stdCondKernel (observationLaw μ S) a, S x=a := by
  let ρ := observationLaw μ S
  let E := {z : A×X | S z.2≠z.1}
  -- Equality of standard marks, which is imposed only by the consumer.
  have hE : MeasurableSet E := by
    exact (measurableSet_eq_fun (hS.comp measurable_snd) measurable_fst).compl
  have h0 : ρ E=0 := by
    let q := fun x : X => (S x,x)
    have mq : Measurable q := hS.prodMk measurable_id
    have he : q ⁻¹' E=∅ := by ext x; simp [q,E]
    change (μ.map q) E=0
    rw [Measure.map_apply mq hE,he,measure_empty]
  have h := conditionalStandard_support ρ hE h0
  rw [observationLaw_fst μ hS] at h
  exact h.mono (fun a ha => ae_iff.mpr ha)

omit [StandardBorelSpace X] [Nonempty X] in
def LabelCount {N : ℕ} (L : X→Fin N→J) (x : X) (j : J) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => L x i=j)).card

omit [StandardBorelSpace X] [Nonempty X] in
theorem LabelCount_measurable {N : ℕ} (L : X→Fin N→J)
    (mL : ∀ i j, MeasurableSet {x | L x i=j}) (j : J) :
    Measurable (fun x => LabelCount L x j) := by
  let Z := fun x => ∑ i : Fin N, if L x i=j then (1:ℕ) else 0
  have h : Measurable Z := Finset.measurable_sum _ fun i _ =>
    measurable_const.ite (mL i j) measurable_const
  simpa only [Z,LabelCount,Finset.sum_boole,Nat.cast_id] using h

include hS mp hp in
theorem marked_grid_realized (hDiffuse : NullCountableFiber (observationLaw μ S))
    (N : ℕ) [NeZero N] :
    ∃ L : X→Fin N→J, (∀ i j, MeasurableSet {x | L x i=j}) ∧
      (∀ i j (B : Set A), MeasurableSet B →
        μ ({x | L x i=j}∩S ⁻¹' B) = ∫⁻ x in S ⁻¹' B, p j x ∂μ) ∧
      ∀ j, ∀ᵐ x ∂μ,
        |((LabelCount L x j:ℝ)/N)-(observationCondMean μ (S:=S) (p j) (S x)).toReal| ≤ 1/(N:ℝ) := by
  let q := fun j => observationCondMean μ (S:=S) (p j)
  have mq : ∀ j, Measurable (q j) := fun j => observationCondMean_measurable μ (p j) (mp j)
  have hq : ∀ a, (∑' j, q j a)=1 := observationCondMean_sums μ p mp hp
  have hDiff := (nullCountableFiber_iff_diffuse _).mp hDiffuse
  rw [observationLaw_fst μ hS] at hDiff
  have _ : NullSingletonClass (gridNoise N) := ⟨fun z => by
    have hz : uniformReal ({z.2} : Set ℝ) = 0 := by
      exact le_antisymm ((Measure.restrict_le_self (μ := volume) (s := Ioo (0 : ℝ) 1) _).trans_eq
        (measure_singleton z.2)) bot_le
    rw [show ({z}:Set (Fin N×ℝ))=({z.1}:Set (Fin N))×ˢ({z.2}:Set ℝ) by ext w; simp [Prod.ext_iff],
      gridNoise,Measure.prod_prod,hz,mul_zero]⟩
  obtain ⟨U,mU,hU⟩ := (conditional_diffuse_iff_independent_with μ hS (gridNoise N)).mp hDiff
  let F := fun x => (S x,U x)
  have mF : Measurable F := hS.prodMk mU
  let L := fun x => gridTuple q hq N (F x)
  have mL (i : Fin N) (j : J) : MeasurableSet {x | L x i=j} :=
    mF (gridTuple_slotFiber q hq N mq i j)
  refine ⟨L,mL,fun i j B hB => ?_,fun j => ?_⟩
  · let E := {z : A×(Fin N×ℝ) | gridTuple q hq N z i=j} ∩ (B×ˢ(univ:Set (Fin N×ℝ)))
    have hE : MeasurableSet E := (gridTuple_slotFiber q hq N mq i j).inter
      (hB.prod MeasurableSet.univ)
    have hEx : {x | L x i=j}∩ S ⁻¹' B = F ⁻¹' E := by
      ext x
      simp [E,F,L]
    rw [hEx]
    rw [← Measure.map_apply mF hE,show μ.map F=(μ.map S).prod (gridNoise N) from hU,
      Measure.prod_apply hE]
    have hInt (a : A) : gridNoise N (Prod.mk a ⁻¹' E) =
        B.indicator (q j) a := by
      by_cases ha : a∈B
      · have he : Prod.mk a ⁻¹' E = {z | gridTuple q hq N (a,z) i=j} := by
          ext z
          simp [E,ha]
        rw [he,indicator_of_mem ha,gridTuple_slotLaw q hq N mq]
      · have he : Prod.mk a ⁻¹' E=∅ := by ext z; simp [E,ha]
        rw [he,measure_empty,indicator_of_notMem ha]
    rw [lintegral_congr hInt,lintegral_indicator hB]
    exact observationCondMean_integrated μ hS (p j) (mp j) hB
  · let H : A×(Fin N×ℝ)→ℝ :=
      fun z => ((LabelCount (gridTuple q hq N) z j : ℝ)/N)-(q j z.1).toReal
    have mH : Measurable H :=
      (((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
        (LabelCount_measurable _ (gridTuple_slotFiber q hq N mq) j)).div_const _).sub
        ((mq j).ennreal_toReal.comp measurable_fst)
    have hB : MeasurableSet {z | |H z|≤(1:ℝ)/N} :=
      measurableSet_le (continuous_abs.measurable.comp mH) measurable_const
    have hRef : ∀ᵐ z ∂(μ.map S).prod (gridNoise N), |H z|≤(1:ℝ)/N := by
      apply (Measure.ae_prod_iff_ae_ae hB).mpr
      refine ae_of_all _ fun a => (gridTuple_count_bracket q hq N a j).mono ?_
      intro u hu
      have hN : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      have hF0 := graphBudgetFraction_bounds (n:=N) (show 0≤(q j a).toReal from ENNReal.toReal_nonneg)
      let b := graphBudgetFloor N (q j a).toReal
      let k := LabelCount (gridTuple q hq N) (a,u) j
      change k=b ∨ k=b+1 at hu
      have hk : |(k:ℝ)-(N:ℝ)*(q j a).toReal|≤1 := by
        unfold graphBudgetFraction at hF0
        rcases hu with h | h
        · rw [h]
          exact abs_le.mpr ⟨by linarith [hF0.2],by linarith [hF0.1]⟩
        · rw [h,Nat.cast_add,Nat.cast_one]
          exact abs_le.mpr ⟨by linarith [hF0.2],by linarith [hF0.1]⟩
      change |(k:ℝ)/N-(q j a).toReal|≤(1:ℝ)/N
      have e : (k:ℝ)/N-(q j a).toReal = ((k:ℝ)-(N:ℝ)*(q j a).toReal)/N := by
        field_simp
      rw [e,abs_div,abs_of_nonneg hN.le]
      exact div_le_div_of_nonneg_right hk hN.le
    exact (ae_map_iff mF.aemeasurable hB).mp (hU.symm ▸ hRef)

#print axioms marked_grid_realized
end MarkedGrid

section TVHull
variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V] [StandardBorelSpace V]
variable (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def weightedGraphMixture {N : ℕ} (w : Fin N→ℝ≥0∞) (T : Fin N→U→V) : Measure (U×V) :=
    Measure.sum (fun i => w i • μ.map (fun x => (x,T i x)))

def InGraphConvexHull (ell : Measure (U×V)) : Prop :=
    ∃ N : ℕ, ∃ w : Fin N→ℝ≥0∞, (∑ i,w i)=1 ∧
      ∃ T : Fin N→U→V, (∀ i,MeasurePreserving (T i) μ ν) ∧ ell=weightedGraphMixture μ w T

def InTVGraphHull (ell : Measure (U×V)) : Prop :=
    IsProbabilityMeasure ell ∧
      ∀ ε>0, ∃ γ : Measure (U×V), InGraphConvexHull μ ν γ ∧ graphBudgetTV ell γ<ε

theorem weightedGraphMixture_marginals {N : ℕ} {w : Fin N→ℝ≥0∞} (hw : (∑ i,w i)=1)
    {T : Fin N→U→V} (hT : ∀ i,MeasurePreserving (T i) μ ν) :
    (weightedGraphMixture μ w T).fst=μ ∧ (weightedGraphMixture μ w T).snd=ν := by
  have hRead (i : Fin N) : Measurable (fun x => (x,T i x)) := measurable_id.prodMk (hT i).measurable
  constructor
  · have h (i : Fin N) : (μ.map (fun x => (x,T i x))).map Prod.fst=μ := by
      rw [Measure.map_map measurable_fst (hRead i)]; exact Measure.map_id
    unfold weightedGraphMixture Measure.fst
    rw [Measure.map_sum measurable_fst.aemeasurable]
    simp_rw [Measure.map_smul _ measurable_fst.aemeasurable,h]
    ext1 S hS
    rw [Measure.sum_apply _ hS,tsum_fintype]
    simp_rw [Measure.smul_apply,smul_eq_mul,← Finset.sum_mul,hw,one_mul]
  · have h (i : Fin N) : (μ.map (fun x => (x,T i x))).map Prod.snd=ν := by
      rw [Measure.map_map measurable_snd (hRead i)]
      exact (hT i).map_eq
    unfold weightedGraphMixture Measure.snd
    rw [Measure.map_sum measurable_snd.aemeasurable]
    simp_rw [Measure.map_smul _ measurable_snd.aemeasurable,h]
    ext1 S hS
    rw [Measure.sum_apply _ hS,tsum_fintype]
    simp_rw [Measure.smul_apply,smul_eq_mul,← Finset.sum_mul,hw,one_mul]

theorem graphBudgetTV_event_le {Z : Type*} [MeasurableSpace Z]
    (m n : Measure Z) [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {E : Set Z} (hE : MeasurableSet E) :
    |m.real E - n.real E|≤graphBudgetTV m n := by
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨D,_,rfl⟩
    have h1 : m.real D≤1 := measureReal_le_one
    have h2 : n.real D≤1 := measureReal_le_one
    have e1 : 0≤m.real D := measureReal_nonneg
    have e2 : 0≤n.real D := measureReal_nonneg
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact ⟨E,hE,rfl⟩

theorem equalGraphAverage_mem_convexHull {N : ℕ} [NeZero N]
    (T : Fin N→U→V) (hT : ∀ i,MeasurePreserving (T i) μ ν) :
    InGraphConvexHull μ ν (graphBudgetAverage μ T) := by
  let w := fun _ : Fin N => (N:ℝ≥0∞)⁻¹
  refine ⟨N,w,by simp [w,nsmul_eq_mul,ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
    (ENNReal.natCast_ne_top N)],T,hT,?_⟩
  ext1 D hD
  rw [graphBudgetAverage_apply μ T (fun i => (hT i).measurable) hD,weightedGraphMixture,
    Measure.sum_apply _ hD,tsum_fintype,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply,smul_eq_mul]
  have mT : Measurable (fun x => (x,T i x)) := measurable_id.prodMk (hT i).measurable
  rw [Measure.map_apply mT hD]

theorem convexGraphMember_marginals {ell : Measure (U×V)}
    (h : InGraphConvexHull μ ν ell) : ell.fst=μ ∧ ell.snd=ν := by
  obtain ⟨N,w,hw,T,hT,rfl⟩ := h
  exact weightedGraphMixture_marginals μ ν hw hT

theorem convexGraphMember_probability {ell : Measure (U×V)}
    (h : InGraphConvexHull μ ν ell) : IsProbabilityMeasure ell :=
  ⟨by rw [← Measure.fst_univ,(convexGraphMember_marginals μ ν h).1,measure_univ]⟩

theorem InTVGraphHull_snd {ell : Measure (U×V)}
    (h : InTVGraphHull μ ν ell) : ell.snd=ν := by
  have _ : IsProbabilityMeasure ell := h.1
  apply Measure.ext
  intro E hE
  have he (ε : ℝ) (hε : 0<ε) : |ell.real (Prod.snd ⁻¹' E)-ν.real E|<ε := by
    obtain ⟨γ,hγ,hl⟩ := h.2 ε hε
    have _ : IsProbabilityMeasure γ := convexGraphMember_probability μ ν hγ
    have hb := graphBudgetTV_event_le ell γ (measurable_snd hE)
    have hVal : γ.real (Prod.snd ⁻¹' E)=ν.real E := by
      rw [measureReal_def,← Measure.snd_apply hE,(convexGraphMember_marginals μ ν hγ).2]
      rfl
    exact (by simpa [hVal] using hb : |ell.real (Prod.snd ⁻¹' E)-ν.real E|≤graphBudgetTV ell γ).trans_lt hl
  have hz : ell.real (Prod.snd ⁻¹' E)=ν.real E := by
    by_contra hN
    exact (lt_irrefl _ (he _ (abs_pos.mpr (sub_ne_zero.mpr hN))))
  rw [Measure.snd_apply hE]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hz

theorem convexGraphMember_graph_support {ell : Measure (U×V)}
    (h : InGraphConvexHull μ ν ell) :
    ∃ N : ℕ, ∃ T : Fin N→U→V, (∀ i, Measurable (T i)) ∧
      ell (⋃ i, {z : U×V | z.2=T i z.1})ᶜ=0 := by
  obtain ⟨N,w,hw,T,hT,rfl⟩ := h
  let G := ⋃ i : Fin N, {z : U×V | z.2=T i z.1}
  have mG : MeasurableSet G := MeasurableSet.iUnion fun i =>
    measurableSet_eq_fun measurable_snd ((hT i).measurable.comp measurable_fst)
  refine ⟨N,T,fun i => (hT i).measurable,?_⟩
  change weightedGraphMixture μ w T Gᶜ=0
  rw [weightedGraphMixture,Measure.sum_apply _ mG.compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  have mT : Measurable (fun x => (x,T i x)) := measurable_id.prodMk (hT i).measurable
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply mT mG.compl]
  have he : (fun x => (x,T i x)) ⁻¹' Gᶜ=∅ := by
    ext x
    exact ⟨fun h => (h (mem_iUnion.mpr ⟨i,rfl⟩)).elim,fun h => h.elim⟩
  rw [he,measure_empty,mul_zero]

theorem InTVGraphHull_countable_graph_support {ell : Measure (U×V)}
    (h : InTVGraphHull μ ν ell) :
    ∃ (N : ℕ→ℕ) (T : (m : ℕ)→Fin (N m)→U→V),
      (∀ m i, Measurable (T m i)) ∧
      ell (⋃ m, ⋃ i, {z : U×V | z.2=T m i z.1})ᶜ=0 := by
  have _ : IsProbabilityMeasure ell := h.1
  choose γ hγ hTV using fun m : ℕ => h.2 (1/(m+1:ℝ)) (by positivity)
  choose N T mT hT using fun i => convexGraphMember_graph_support μ ν (hγ i)
  let G := ⋃ m : ℕ, ⋃ i : Fin (N m), {z : U×V | z.2=T m i z.1}
  have mG : MeasurableSet G := MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun i => measurableSet_eq_fun measurable_snd ((mT m i).comp measurable_fst)
  refine ⟨N,T,mT,?_⟩
  have H (m : ℕ) : ell.real Gᶜ < 1/(m+1:ℝ) := by
    have _ : IsProbabilityMeasure (γ m) := convexGraphMember_probability μ ν (hγ m)
    have h0 : γ m Gᶜ=0 := measure_mono_null (compl_subset_compl.mpr (subset_iUnion _ m)) (hT m)
    have hB := graphBudgetTV_event_le ell (γ m) mG.compl
    have h0' : (γ m).real Gᶜ=0 := by rw [measureReal_def,h0,ENNReal.toReal_zero]
    rw [h0',sub_zero,abs_of_nonneg measureReal_nonneg] at hB
    exact hB.trans_lt (hTV m)
  by_contra hN
  have hP : 0<ell.real Gᶜ := ENNReal.toReal_pos hN (measure_ne_top _ _)
  obtain ⟨m,hm⟩ := exists_nat_gt (ell.real Gᶜ)⁻¹
  have hh : (1/(m+1:ℝ))<ell.real Gᶜ := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<m+1)).mpr
    have hM : (ell.real Gᶜ)⁻¹ < (m+1:ℝ) := hm.trans (by linarith)
    calc 1 = ell.real Gᶜ * (ell.real Gᶜ)⁻¹ := (mul_inv_cancel₀ hP.ne').symm
       _ < _ := mul_lt_mul_of_pos_left hM hP
  exact (H m).not_ge hh.le

#print axioms InTVGraphHull_snd
#print axioms InTVGraphHull_countable_graph_support
end TVHull

section QuantizedRead
variable {J Y : Type*} [Encodable J] [MeasurableSpace Y] [StandardBorelSpace Y]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (t : X→Y) (ht : Measurable t)
variable (p : J→X→ℝ≥0∞) (mp : ∀ j, Measurable (p j))
variable (hp : ∀ x, (∑' j,p j x)=1)

def quantizedRead (F : Finset J) (M : ℕ) (x : X) : F→ℕ :=
    fun j => graphBudgetFloor M (p j x).toReal

include mp in
theorem quantizedRead_measurable (F : Finset J) (M : ℕ) :
    Measurable (quantizedRead p F M) := by
  apply measurable_pi_iff.mpr
  intro j
  let f := fun x => (M:ℝ)*(p j x).toReal
  have mf : Measurable f := measurable_const.mul ((mp j).ennreal_toReal)
  have hp0 (x : X) : 0≤f x := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  intro B hB
  have hSingle (n : ℕ) : MeasurableSet {x | quantizedRead p F M x j=n} := by
    have e : {x | quantizedRead p F M x j=n} =
        {x | (n:ℝ)≤f x} ∩ {x | f x<(n:ℝ)+1} := by
      ext x
      simpa [quantizedRead,graphBudgetFloor,f] using (Nat.floor_eq_iff (hp0 x) (n:=n))
    rw [e]
    exact (measurableSet_le measurable_const mf).inter (measurableSet_lt mf measurable_const)
  have e : (fun x => quantizedRead p F M x j) ⁻¹' B =
      ⋃ n : B, {x | quantizedRead p F M x j=n.1} := by ext x; simp
  rw [e]
  exact MeasurableSet.iUnion (fun n => hSingle n.1)

def quantizedMark (F : Finset J) (M : ℕ) (x : X) : Y×(F→ℕ) :=
    (t x,quantizedRead p F M x)

include mp ht in
theorem quantizedMark_measurable (F : Finset J) (M : ℕ) :
    Measurable (quantizedMark t p F M) := ht.prodMk (quantizedRead_measurable p mp F M)

include mp ht hp in
theorem quantizedMarkedCondMean_close (F : Finset J) (M : ℕ) (hM : 0<M) (j : F) :
    ∀ᵐ x ∂μ, |(p j x).toReal -
      (observationCondMean μ (S:=quantizedMark t p F M) (p j) (quantizedMark t p F M x)).toReal|≤
      (1:ℝ)/M := by
  let S := quantizedMark t p F M
  have mS : Measurable S := quantizedMark_measurable t ht p mp F M
  let K := stdCondKernel (observationLaw μ S)
  let q := observationCondMean μ (S:=S) (p j)
  have mP : Measurable (fun x => (p j x).toReal) := (mp j).ennreal_toReal
  have mQ : Measurable (fun x => (q (S x)).toReal) :=
    ((observationCondMean_measurable μ (p j) (mp j)).ennreal_toReal).comp mS
  have mA (x : X) : (p j x).toReal≤1 :=
    (ENNReal.toReal_le_toReal (ENNReal.ne_top_of_tsum_ne_top ((hp x).trans_ne ENNReal.one_ne_top) j)
      ENNReal.one_ne_top).mpr ((ENNReal.le_tsum (f := fun j : J => p j x) j.val).trans_eq (hp x))
  have hM' : (0:ℝ)<M := Nat.cast_pos.mpr hM
  let E := {a : Y×(F→ℕ) |
    ((a.2 j:ℕ):ℝ)/(M:ℝ) ≤ (q a).toReal ∧ (q a).toReal ≤ ((a.2 j:ℕ):ℝ)/(M:ℝ)+1/(M:ℝ)}
  have mC : Measurable (fun a : Y×(F→ℕ) => ((a.2 j:ℕ):ℝ)/(M:ℝ)) :=
    (((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp ((measurable_pi_apply j).comp measurable_snd))).div_const _
  have mq : Measurable (fun a => (q a).toReal) := (observationCondMean_measurable μ (p j) (mp j)).ennreal_toReal
  have mE : MeasurableSet E := (measurableSet_le mC mq).inter (measurableSet_le mq (mC.add_const _))
  have hE : ∀ᵐ a ∂μ.map S, a∈E := by
    filter_upwards [observationCondMean_carrier μ mS] with a ha
    have hUpper := ha.mono fun x hx => by
      change S x=a at hx
      have hx' : graphBudgetFloor M (p j x).toReal=a.2 j := by
        exact congrArg (fun z : Y×(F→ℕ) => z.2 j) hx
      exact (Nat.floor_eq_iff (by positivity : (0:ℝ)≤(M:ℝ)*(p j x).toReal)).mp hx'
    have hI : Integrable (fun x => (p j x).toReal) (K a) :=
      Integrable.of_bound mP.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact mA x)
    have hRead : (q a).toReal=∫ x, (p j x).toReal ∂K a :=
      (integral_toReal (mp j).aemeasurable (ae_of_all _ fun x =>
        (ENNReal.ne_top_of_tsum_ne_top ((hp x).trans_ne ENNReal.one_ne_top) j).lt_top)).symm
    change _ ≤ (q a).toReal ∧ _
    rw [hRead]
    constructor
    · have h := integral_mono_ae (integrable_const (μ:=K a) ((a.2 j:ℝ)/M)) hI
          (hUpper.mono fun x hx => (div_le_iff₀ hM').mpr (by linarith [hx.1]))
      simpa using h
    · have h := integral_mono_ae hI (integrable_const (μ:=K a) ((a.2 j:ℝ)/M+1/M))
          (hUpper.mono fun x hx => by rw [← add_div]; exact (le_div_iff₀ hM').mpr (by linarith [hx.2]))
      simpa using h
  have hPull : ∀ᵐ x ∂μ, S x∈E := (ae_map_iff mS.aemeasurable mE).mp hE
  filter_upwards [hPull] with x hx
  change |(p j x).toReal - (q (S x)).toReal| ≤ (1:ℝ)/M
  have hBounds := graphBudgetFraction_bounds (n:=M)
    (show 0≤(p j x).toReal from ENNReal.toReal_nonneg)
  unfold graphBudgetFraction at hBounds
  let b := graphBudgetFloor M (p j x).toReal
  change (b:ℝ)/M≤(q (S x)).toReal ∧ (q (S x)).toReal≤(b:ℝ)/M+1/M at hx
  have hLo : (b:ℝ)/M≤(p j x).toReal := (div_le_iff₀ hM').mpr (by linarith [hBounds.1])
  have hHi : (p j x).toReal≤(b:ℝ)/M+1/M := by
    rw [← add_div]
    exact (le_div_iff₀ hM').mpr (by linarith [hBounds.2])
  exact abs_le.mpr ⟨by linarith [hx.2,hLo],by linarith [hx.1,hHi]⟩

#print axioms quantizedMarkedCondMean_close
end QuantizedRead

section LabelPlans
variable {U V J : Type*} [MeasurableSpace U] [MeasurableSpace V] [Countable J]

def materializedRows (μ : Measure U) (p : J→U→ℝ≥0∞) (write : J→U→V) : Measure (U×V) :=
    Measure.sum (fun j => (μ.withDensity (p j)).map (fun x => (x,write j x)))

theorem materializedRows_fst (μ : Measure U) (p : J→U→ℝ≥0∞)
    (mp : ∀ j, Measurable (p j)) (hp : ∀ x, (∑' j,p j x)=1)
    (write : J→U→V) (mw : ∀ j, Measurable (write j)) :
    (materializedRows μ p write).fst=μ := by
  have me (j : J) : ((μ.withDensity (p j)).map (fun x => (x,write j x))).map Prod.fst=
      μ.withDensity (p j) := by
    have h : Measurable (fun x => (x,write j x)) := measurable_id.prodMk (mw j)
    rw [Measure.map_map measurable_fst h]; exact Measure.map_id
  unfold materializedRows Measure.fst
  rw [Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [me]
  rw [← withDensity_tsum mp,show (∑' j, p j) = 1 from funext (fun x => ENNReal.tsum_apply.trans (hp x)),
    withDensity_one]

theorem materializedRows_probability (μ : Measure U) [IsProbabilityMeasure μ]
    (p : J→U→ℝ≥0∞) (mp : ∀ j, Measurable (p j)) (hp : ∀ x, (∑' j,p j x)=1)
    (write : J→U→V) (mw : ∀ j, Measurable (write j)) :
    IsProbabilityMeasure (materializedRows μ p write) :=
  ⟨by rw [← Measure.fst_univ,materializedRows_fst μ p mp hp write mw,measure_univ]⟩

theorem materializedRows_mono (μ : Measure U) (p q : J→U→ℝ≥0∞)
    (write : J→U→V) (mw : ∀ j, Measurable (write j))
    (h : ∀ j, p j ≤ᵐ[μ] q j) :
    materializedRows μ p write ≤ materializedRows μ q write := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [materializedRows,materializedRows,Measure.sum_apply _ hB,Measure.sum_apply _ hB]
  exact ENNReal.tsum_le_tsum fun j => by
    have he : Measurable (fun x => (x,write j x)) := measurable_id.prodMk (mw j)
    exact (Measure.map_mono (withDensity_mono (h j)) he) B

theorem materializedRows_univ (μ : Measure U) (p : J→U→ℝ≥0∞)
    (write : J→U→V) (mw : ∀ j, Measurable (write j)) :
    materializedRows μ p write univ = ∑' j, ∫⁻ x, p j x ∂μ := by
  unfold materializedRows
  rw [Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro j
  have he : Measurable (fun x => (x,write j x)) := measurable_id.prodMk (mw j)
  rw [Measure.map_apply he MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]

theorem measurable_label_write {L : U→J} (hL : ∀ j, MeasurableSet {x | L x=j})
    (write : J→U→V) (mw : ∀ j, Measurable (write j)) :
    Measurable (fun x => write (L x) x) := by
  intro B mB
  have h : (fun x => write (L x) x) ⁻¹' B = ⋃ j, {x | L x=j} ∩ (write j) ⁻¹' B := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨L x,rfl,h⟩,fun ⟨j,h,h'⟩ => h.symm ▸ h'⟩
  rw [h]
  exact MeasurableSet.iUnion fun j => (hL j).inter ((mw j) mB)

theorem marked_label_write_snd {A : Type*} [MeasurableSpace A]
    (μ : Measure U) {S : U→A}
    (p : J→U→ℝ≥0∞) (L : U→J) (mL : ∀ j, MeasurableSet {x | L x=j})
    (write : J→A→V) (mw : ∀ j, Measurable (write j)) (mS : Measurable S)
    (hL : ∀ j (B : Set A), MeasurableSet B →
        μ ({x | L x=j}∩S ⁻¹' B) = ∫⁻ x in S ⁻¹' B, p j x ∂μ) :
    μ.map (fun x => write (L x) (S x)) = (materializedRows μ p (fun j x => write j (S x))).snd := by
  ext1 B mB
  have mwS (j : J) : Measurable (fun x => write j (S x)) := (mw j).comp mS
  have h : (fun x => write (L x) (S x)) ⁻¹' B = ⋃ j, {x | L x=j} ∩ S ⁻¹' (write j ⁻¹' B) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨L x,rfl,h⟩,fun ⟨j,h,h'⟩ => h.symm ▸ h'⟩
  have hPair : Pairwise (Disjoint on (fun j => {x | L x=j} ∩ S ⁻¹' (write j ⁻¹' B))) :=
    fun i j hij => disjoint_left.mpr (fun _ hi hj => hij (hi.1.symm.trans hj.1))
  rw [Measure.map_apply (measurable_label_write mL _ mwS) mB,h,measure_iUnion hPair
    (fun j => (mL j).inter (mS ((mw j) mB))),Measure.snd_apply mB]
  unfold materializedRows
  rw [Measure.sum_apply _ (measurable_snd mB)]
  apply tsum_congr
  intro j
  have he : Measurable (fun x => (x,write j (S x))) := measurable_id.prodMk (mwS j)
  change _ = ((μ.withDensity (p j)).map (fun x => (x,write j (S x)))) (Prod.snd ⁻¹' B)
  rw [Measure.map_apply he (measurable_snd mB)]
  change _ = (μ.withDensity (p j)) (S ⁻¹' (write j ⁻¹' B))
  rw [withDensity_apply _ (mS ((mw j) mB))]
  exact hL j _ ((mw j) mB)

section DensityPlan
variable [DecidableEq J]

local instance labelPlanMeasurable : MeasurableSpace J := ⊤
local instance labelPlanMeasurableSingleton : MeasurableSingletonClass J := ⟨fun _ => trivial⟩

theorem label_plan_average_eq (μ : Measure U) {N : ℕ} [NeZero N]
    (L : U→Fin N→J) (mL : ∀ i j, MeasurableSet {x | L x i=j})
    (write : J→U→V) (mw : ∀ j, Measurable (write j)) :
    materializedRows μ (fun j => graphCountDensity (fun i x => L x i) j) write =
      graphBudgetAverage μ (fun i x => write (L x i) x) := by
  let T := fun i x => write (L x i) x
  have mT (i : Fin N) : Measurable (T i) := measurable_label_write (mL i) write mw
  have mL' (i : Fin N) : Measurable (fun x => L x i) := by
    intro B hB
    rw [show (fun x => L x i) ⁻¹' B = ⋃ j : B, {x | L x i=j.1} by ext x; simp]
    exact MeasurableSet.iUnion fun j => mL i j.1
  ext1 B mB
  rw [materializedRows,Measure.sum_apply _ mB,graphBudgetAverage_apply μ T mT mB]
  let C := fun j => (fun x => (x,write j x)) ⁻¹' B
  have hC (j : J) : MeasurableSet (C j) := (measurable_id.prodMk (mw j)) mB
  have H (j : J) : ((μ.withDensity (graphCountDensity (fun i x => L x i) j)).map
      (fun x => (x,write j x))) B = (N:ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        μ (C j ∩ (fun x => L x i) ⁻¹' {j}) := by
    have hmap : Measurable (fun x => (x,write j x)) := measurable_id.prodMk (mw j)
    rw [Measure.map_apply hmap mB]
    change (μ.withDensity (graphCountDensity (fun i x => L x i) j)) (C j)=_
    rw [withDensity_apply _ (hC j),graphCountDensity_lintegral μ (fun i x => L x i) mL' j (hC j)]
  simp_rw [H,ENNReal.tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun x => (x,T i x)) ⁻¹' B = ⋃ j, C j∩ (fun x => L x i) ⁻¹' {j} := by
    ext x
    simp only [C,mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    refine ⟨fun h => ⟨L x i,h,rfl⟩,fun ⟨j,h,h'⟩ => ?_⟩
    change (x,write (L x i) x)∈B
    rw [h']; exact h
  rw [he]
  symm
  exact measure_iUnion (fun a b hab => disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2))
    (fun j => (hC j).inter (mL i j))

end DensityPlan

#print axioms materializedRows_fst
#print axioms marked_label_write_snd
#print axioms label_plan_average_eq
end LabelPlans

section FiniteApproximation
variable {J U V : Type*} [Countable J] [MeasurableSpace U] [MeasurableSpace V]
variable (μ : Measure U) [IsProbabilityMeasure μ]

theorem finite_panel_mass
    (p : J→U→ℝ≥0∞) (mp : ∀ j, Measurable (p j)) (hp : ∀ x, (∑' j,p j x)=1)
    {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
    ∃ F : Finset J, 1-ε < (∑ j∈F,∫⁻ x,p j x ∂μ).toReal := by
  have hTot : (∑' j, ∫⁻ x,p j x ∂μ) = 1 := by
    rw [← lintegral_tsum (fun j => (mp j).aemeasurable)]
    simp_rw [hp,lintegral_const,measure_univ,mul_one]
  have hLess : ENNReal.ofReal (1-ε) < (∑' j, ∫⁻ x,p j x ∂μ) := by
    rw [hTot, ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hε₁) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  rw [ENNReal.tsum_eq_iSup_sum] at hLess
  obtain ⟨F,hF⟩ := lt_iSup_iff.mp hLess
  have hb : (∑ j∈F,∫⁻ x,p j x ∂μ) ≤ 1 := by
    calc _ ≤ ∑' j,∫⁻ x,p j x ∂μ := ENNReal.sum_le_tsum _
         _ = _ := hTot
  exact ⟨F,(ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hε₁)
    (hb.trans_lt ENNReal.one_lt_top).ne).mp hF⟩

theorem finite_panel_common_mass [DecidableEq J]
    (p r : J→U→ℝ≥0∞)
    (hp : ∀ j x,p j x≤1) (hr : ∀ j x,r j x ≠ ∞)
    (write : J→U→V) (mw : ∀ j, Measurable (write j))
    (F : Finset J) {d : ℝ} (hd : 0≤d)
    (hClose : ∀ j∈F, ∀ᵐ x ∂μ, |(p j x).toReal-(r j x).toReal|≤d) :
    ∃ γ : Measure (U×V), γ≤materializedRows μ p write ∧ γ≤materializedRows μ r write ∧
      (∑ j∈F,∫⁻ x,p j x ∂μ).toReal ≤ γ.real univ+(F.card:ℝ)*d := by
  let q := fun j x => if j∈F then min (p j x) (r j x) else 0
  let γ := materializedRows μ q write
  have qp (j : J) (x : U) : q j x≤p j x := by
    classical
    by_cases h : j∈F <;> simp [q,h]
  have qr (j : J) (x : U) : q j x≤r j x := by
    classical
    by_cases h : j∈F <;> simp [q,h]
  refine ⟨γ,materializedRows_mono μ q p write mw (fun j => ae_of_all _ (qp j)),
    materializedRows_mono μ q r write mw (fun j => ae_of_all _ (qr j)),?_⟩
  have pp (j : J) : (∫⁻ x,p j x ∂μ)≤1 := by
    exact (lintegral_mono (g := fun _ => 1) (hp j)).trans_eq (by simp)
  have qq (j : J) : (∫⁻ x,q j x ∂μ)≤1 :=
    (lintegral_mono (qp j)).trans (pp j)
  have A (j : J) (hj : j∈F) : (∫⁻ x,p j x ∂μ).toReal ≤ (∫⁻ x,q j x ∂μ).toReal+d := by
    have hAE : ∀ᵐ x ∂μ, p j x ≤ q j x+ENNReal.ofReal d := by
      filter_upwards [hClose j hj] with x hx
      have pF := ((hp j x).trans_lt ENNReal.one_lt_top).ne
      have qF := ((qp j x).trans_lt (pF.lt_top)).ne
      apply (ENNReal.toReal_le_toReal pF (ENNReal.add_ne_top.mpr ⟨qF,ENNReal.ofReal_ne_top⟩)).mp
      rw [ENNReal.toReal_add qF ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hd]
      simp only [q,hj,ite_true,ENNReal.toReal_min pF (hr j x)]
      rcases le_total (p j x).toReal (r j x).toReal with he | he
      · rw [min_eq_left he]; linarith
      · rw [min_eq_right he]; linarith [(abs_le.mp hx).2]
    have e := lintegral_mono_ae hAE
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at e
    have qf := ((qq j).trans_lt ENNReal.one_lt_top).ne
    have hh := (ENNReal.toReal_le_toReal ((pp j).trans_lt ENNReal.one_lt_top).ne
      (ENNReal.add_ne_top.mpr ⟨qf,ENNReal.ofReal_ne_top⟩)).mpr e
    rwa [ENNReal.toReal_add qf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hd] at hh
  have eγ : γ univ = ∑ j∈F,∫⁻ x,q j x ∂μ := by
    change materializedRows μ q write univ = _
    rw [materializedRows_univ μ q write mw]
    apply tsum_eq_sum
    intro j hj
    simp [q,hj]
  rw [measureReal_def,eγ,ENNReal.toReal_sum (fun j _ => ((pp j).trans_lt ENNReal.one_lt_top).ne),
    ENNReal.toReal_sum (fun j _ => ((qq j).trans_lt ENNReal.one_lt_top).ne)]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum A

#print axioms finite_panel_mass
#print axioms finite_panel_common_mass
end FiniteApproximation

section MarkedLawClosure
variable {J Y V : Type*} [Encodable J] [Nonempty J] [MeasurableSpace Y] [StandardBorelSpace Y]
variable [MeasurableSpace V] [StandardBorelSpace V]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (t : X→Y) (ht : Measurable t)
variable (p : J→X→ℝ≥0∞) (mp : ∀ j,Measurable (p j)) (hp : ∀ x,(∑' j,p j x)=1)
variable (write : J→Y→V) (mw : ∀ j,Measurable (write j))

include ht mp hp mw in
theorem marked_rows_equal_mixtures_approx (h : NullCountableFiber (observationLaw μ t)) :
    let ell := materializedRows μ p (fun j x => write j (t x))
    ∀ ε>0, ∃ N : ℕ, ∃ T : Fin N→X→V, 0<N ∧
      (∀ i, MeasurePreserving (T i) μ ell.snd) ∧ graphBudgetTV ell (graphBudgetAverage μ T)<ε := by
  classical
  intro ell ε hε
  have mW (j : J) : Measurable (fun x => write j (t x)) := (mw j).comp ht
  have _ : IsProbabilityMeasure ell := materializedRows_probability μ p mp hp _ mW
  let δ := min (ε/2) (1/2:ℝ)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ≤1 := (min_le_right _ _).trans (by norm_num)
  have hδε : δ≤ε/2 := min_le_left _ _
  obtain ⟨F,hF⟩ := finite_panel_mass μ p mp hp hδ hδ1
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(F.card:ℝ)/δ)
  let N := M+1
  have hN : 0<N := Nat.succ_pos M
  have _ : NeZero N := ⟨hN.ne'⟩
  have hNR : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hThin : (F.card:ℝ)*(2/(N:ℝ))<δ := by
    have he : 2*(F.card:ℝ)/δ < N := hM.trans (by dsimp [N]; push_cast; linarith)
    have he' := (div_lt_iff₀ hδ).mp he
    rw [show (F.card:ℝ)*(2/(N:ℝ))=(2*(F.card:ℝ))/(N:ℝ) by ring]
    exact (div_lt_iff₀ hNR).mpr (by linarith [mul_comm δ (N:ℝ)])
  let S := quantizedMark t p F N
  have mS : Measurable S := quantizedMark_measurable t ht p mp F N
  have hS : NullCountableFiber (observationLaw μ S) :=
    NullCountableFiber.observation_refine μ ht (quantizedRead_measurable p mp F N) h
  obtain ⟨L,mL,hL,hLerr⟩ := marked_grid_realized μ mS p mp hp hS N
  let T := fun i x => write (L x i) (t x)
  have mT (i : Fin N) : Measurable (T i) := measurable_label_write (mL i) _ mW
  have hT (i : Fin N) : MeasurePreserving (T i) μ ell.snd := by
    refine ⟨mT i,?_⟩
    exact marked_label_write_snd μ p (fun x => L x i) (mL i)
      (fun j (a : Y×(F→ℕ)) => write j a.1) (fun j => (mw j).comp (measurable_fst : Measurable (Prod.fst : Y×(F→ℕ)→Y))) mS (hL i)
  refine ⟨N,T,hN,hT,?_⟩
  let r := fun j => graphCountDensity (fun i x => L x i) j
  have hR : materializedRows μ r (fun j x => write j (t x))=graphBudgetAverage μ T :=
    label_plan_average_eq μ L mL _ mW
  have hpb (j : J) (x : X) : p j x≤1 := (ENNReal.le_tsum j).trans_eq (hp x)
  have hClose (j : J) (hj : j∈F) : ∀ᵐ x ∂μ, |(p j x).toReal-(r j x).toReal|≤2/(N:ℝ) := by
    filter_upwards [hLerr j, quantizedMarkedCondMean_close μ t ht p mp hp F N hN ⟨j,hj⟩] with x h1 h2
    let q := (observationCondMean μ (S:=S) (p j) (S x)).toReal
    change |((LabelCount L x j:ℝ)/N)-q|≤1/(N:ℝ) at h1
    change |(p j x).toReal-q|≤1/(N:ℝ) at h2
    rw [show (r j x).toReal=(LabelCount L x j:ℝ)/N from graphCountDensity_toReal _ _ _]
    calc |(p j x).toReal-(LabelCount L x j:ℝ)/N| ≤
          |(p j x).toReal-q|+|q-(LabelCount L x j:ℝ)/N| := abs_sub_le _ _ _
         _ ≤ 1/(N:ℝ)+1/(N:ℝ) := add_le_add h2 (by rwa [abs_sub_comm q])
         _ = _ := by ring
  obtain ⟨γ,hl,hr,hm⟩ := finite_panel_common_mass μ p r hpb
    (fun j x => graphCountDensity_ne_top _ j x) _ mW F (by positivity) hClose
  rw [hR] at hr
  have _ : IsProbabilityMeasure (graphBudgetAverage μ T) := graphBudgetAverage_probability μ T mT
  have hgF : IsFiniteMeasure γ := isFiniteMeasure_of_le _ hl
  have hMeet : γ.real univ ≤ (ell ⊓ graphBudgetAverage μ T).real univ := by
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (((inf_le_left : ell ⊓ graphBudgetAverage μ T ≤ ell) _).trans_lt (measure_lt_top ell _)).ne).mpr
      ((le_inf hl hr) _)
  rw [graphBudgetTV_eq_one_sub_meet]
  linarith

#print axioms marked_rows_equal_mixtures_approx
end MarkedLawClosure

section GraphEndpoint
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (ν : Measure Y) [IsProbabilityMeasure ν]
variable (K : Kernel X Y) [IsMarkovKernel K]
variable (hν : (μ.compProd K).snd = ν)

theorem graphHull_tsum_option {J : Type*} (f : Option J→ℝ≥0∞) :
    (∑' j,f j)=f none+∑' j,f (some j) := by
  let e : J⊕PUnit.{1} ≃ Option J := (Equiv.optionEquivSumPUnit J).symm
  rw [← e.tsum_eq f,Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp [e,add_comm]

def graphAtomicSet : Set Y := {y | ν {y}≠0}

theorem graphAtomicSet_measurable : MeasurableSet (graphAtomicSet ν) :=
  (Set.countable_coe_iff.mp (graphMassAtom_countable ν)).measurableSet

def graphAtomicRows (j : Option (graphMassAtom ν)) (x : X) : ℝ≥0∞ :=
  match j with
  | some a => K x {a.val}
  | none => K x (graphAtomicSet ν)ᶜ

def graphAtomicWrite (j : Option (graphMassAtom ν)) (t : Y) : Y :=
  match j with
  | some a => a.val
  | none => t

theorem graphAtomicRows_measurable (j : Option (graphMassAtom ν)) :
    Measurable (graphAtomicRows ν K j) := by
  cases j with
  | none => exact K.measurable_coe (graphAtomicSet_measurable ν).compl
  | some a => exact K.measurable_coe (measurableSet_singleton a.val)

theorem graphAtomicWrite_measurable (j : Option (graphMassAtom ν)) :
    Measurable (graphAtomicWrite ν j) := by
  cases j with
  | none => exact measurable_id
  | some a => exact measurable_const

theorem graphAtomicRows_sums (x : X) : (∑' j, graphAtomicRows ν K j x)=1 := by
  classical
  let _ : Countable (graphMassAtom ν) := graphMassAtom_countable ν
  let A := graphAtomicSet ν
  have hAU : (⋃ a : graphMassAtom ν,({a.val} : Set Y))=A := by
    ext y
    simp only [mem_iUnion,mem_singleton_iff]
    exact ⟨fun ⟨a,ha⟩ => ha ▸ a.2,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  have hd : Pairwise (Disjoint on (fun a : graphMassAtom ν=>({a.val}:Set Y))) :=
    fun i j h => disjoint_singleton.mpr (fun he => h (Subtype.ext he))
  rw [graphHull_tsum_option]
  change K x Aᶜ + (∑' a : graphMassAtom ν,K x {a.val})=1
  rw [←measure_iUnion hd (fun _ => measurableSet_singleton _),hAU,add_comm,
    measure_add_measure_compl (graphAtomicSet_measurable ν),measure_univ]

include hν in
theorem graphAtomicResidualMass :
    (∫⁻ x,graphAtomicRows ν K none x ∂μ)=(ν.restrict (graphAtomicSet ν)ᶜ) univ := by
  let A := graphAtomicSet ν
  have hA : MeasurableSet Aᶜ := (graphAtomicSet_measurable ν).compl
  rw [Measure.restrict_apply_univ,show ν Aᶜ=(μ.compProd K).snd Aᶜ from congrArg (fun r : Measure Y => r Aᶜ) hν.symm,
    Measure.snd_apply hA]
  rw [show Prod.snd ⁻¹' Aᶜ = (univ:Set X)×ˢAᶜ by ext z; simp,
    Measure.compProd_apply_prod MeasurableSet.univ hA,setLIntegral_univ]
  rfl

def atomicMaterializedRows (t : X→Y) : Measure (X×Y) :=
  materializedRows μ (graphAtomicRows ν K) (fun j x => graphAtomicWrite ν j (t x))

theorem physicalAtomic_decompose [Countable (graphMassAtom ν)] (t : X→Y) :
    atomicMaterializedRows μ ν K t =
      ((μ.withDensity (graphAtomicRows ν K none)).map (fun x => (x,t x))) +
        (μ.compProd K).restrict (univ×ˢgraphAtomicSet ν) := by
  let A := graphAtomicSet ν
  let H := fun a : graphMassAtom ν => (univ×ˢ({a.val}:Set Y): Set (X×Y))
  have EH : (⋃ a, H a) = univ×ˢA := by
    ext z
    simp only [H,mem_iUnion,mem_prod,mem_univ,mem_singleton_iff,true_and]
    exact ⟨fun ⟨a,ha⟩ => ha.symm ▸ a.2,fun hz => ⟨⟨z.2,hz⟩,rfl⟩⟩
  have mH (a : graphMassAtom ν) : MeasurableSet (H a) :=
    MeasurableSet.univ.prod (measurableSet_singleton a.val)
  have hd : Pairwise (Disjoint on H) :=
    fun i j hi => disjoint_left.mpr fun _ hi' hj' => hi (Subtype.ext (hi'.2.symm.trans hj'.2))
  ext1 B mB
  rw [atomicMaterializedRows,materializedRows,Measure.sum_apply _ mB,graphHull_tsum_option,Measure.add_apply _ _ B]
  congr 1
  rw [←EH,Measure.restrict_apply mB,Set.inter_iUnion,measure_iUnion
    (fun i j h => (hd h).mono inter_subset_right inter_subset_right) (fun i => mB.inter (mH i))]
  refine tsum_congr fun a => ?_
  rw [← Measure.restrict_apply mB,show H a=univ×ˢ{a.val} from rfl,graphKernel_restrict_column]
  rfl

include hν in
theorem graphHull_beta_lower (hRow : ∀ᵐ x ∂μ,∀ y,ν {y}=0 → K x {y}=0)
    (ell : Measure (X×Y)) (h : InTVGraphHull μ ν ell) :
    ν.real (graphAtomicSet ν)ᶜ ≤ graphBudgetTV (μ.compProd K) ell := by
  have _ : IsProbabilityMeasure ell := h.1
  obtain ⟨N,T,mT,hG0⟩ := InTVGraphHull_countable_graph_support μ ν h
  let G := ⋃ m, ⋃ i : Fin (N m), {z : X×Y | z.2=T m i z.1}
  let D : Set (X×Y) := Prod.snd ⁻¹' (graphAtomicSet ν)ᶜ
  have mG : MeasurableSet G := MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun i => measurableSet_eq_fun measurable_snd ((mT m i).comp measurable_fst)
  have mD : MeasurableSet D := measurable_snd (graphAtomicSet_measurable ν).compl
  have hPD : (μ.compProd K) (G∩D)=0 := by
    have he : G∩D = ⋃ m, ⋃ i : Fin (N m), {z : X×Y | z.2=T m i z.1 ∧ ν {z.2}=0} := by
      ext z
      simp only [G,D,mem_inter_iff,mem_iUnion,mem_ofPred_eq,mem_preimage,graphAtomicSet,mem_compl_iff,not_not]
      exact ⟨fun ⟨⟨m,i,hG⟩,hD⟩ => ⟨m,i,hG,hD⟩,fun ⟨m,i,hG,hD⟩ => ⟨⟨m,i,hG⟩,hD⟩⟩
    rw [he]
    exact measure_iUnion_null fun m => measure_iUnion_null fun i =>
      graphKernel_off_atoms_null μ ν K hRow (mT m i)
  have hS : ell D = ν (graphAtomicSet ν)ᶜ := by
    rw [← Measure.snd_apply (graphAtomicSet_measurable ν).compl,InTVGraphHull_snd μ ν h]
  have hDG : ell (G∩D)=ell D := by
    have hN : ell (D∩Gᶜ)=0 := measure_mono_null inter_subset_right hG0
    have hh := (measure_inter_add_sdiff (μ:=ell) D mG)
    rw [show D\G = D∩Gᶜ from rfl,hN,add_zero,inter_comm] at hh
    exact hh
  have H := graphBudgetTV_event_le (μ.compProd K) ell (mG.inter mD)
  change |((μ.compProd K) (G∩D)).toReal-(ell (G∩D)).toReal| ≤ _ at H
  rw [hPD,hDG,hS,ENNReal.toReal_zero,zero_sub,abs_neg,
    abs_of_nonneg ENNReal.toReal_nonneg] at H
  exact H

#print axioms graphAtomicRows_sums
#print axioms graphAtomicResidualMass
#print axioms physicalAtomic_decompose
#print axioms graphHull_beta_lower
end GraphEndpoint

section ExactGraphDistance
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable (ν : Measure Y) [IsProbabilityMeasure ν]
variable (K : Kernel X Y) [IsMarkovKernel K]
variable (hν : (μ.compProd K).snd = ν)

include hν in
theorem physicalAtomic_exact_targets [Countable (graphMassAtom ν)] {t : X→Y} (ht : Measurable t)
    (hT : (μ.withDensity (graphAtomicRows ν K none)).map t=ν.restrict (graphAtomicSet ν)ᶜ) :
    (atomicMaterializedRows μ ν K t).fst=μ ∧ (atomicMaterializedRows μ ν K t).snd=ν := by
  constructor
  · exact materializedRows_fst μ (graphAtomicRows ν K) (graphAtomicRows_measurable ν K)
      (graphAtomicRows_sums ν K) _ (fun j => (graphAtomicWrite_measurable ν j).comp ht)
  · let A := graphAtomicSet ν
    have mA : MeasurableSet A := graphAtomicSet_measurable ν
    let σ := (μ.withDensity (graphAtomicRows ν K none)).map (fun x => (x,t x))
    have hσ : σ.snd=ν.restrict Aᶜ := by
      have hMap : Measurable (fun x => (x,t x)) := measurable_id.prodMk ht
      change ((μ.withDensity (graphAtomicRows ν K none)).map (fun x => (x,t x))).map Prod.snd = _
      rw [Measure.map_map measurable_snd hMap]
      exact hT
    ext1 B mB
    rw [physicalAtomic_decompose μ ν K t,Measure.snd_apply mB,Measure.add_apply _ _ (Prod.snd ⁻¹' B),
      ← Measure.snd_apply mB,show σ.snd=ν.restrict Aᶜ from hσ,Measure.restrict_apply mB,
      Measure.restrict_apply (measurable_snd mB)]
    have he : Prod.snd ⁻¹' B ∩ ((univ:Set X)×ˢA) = Prod.snd ⁻¹' (B∩A) := by ext z; simp
    rw [he,← Measure.snd_apply (mB.inter mA),hν,add_comm]
    simpa only [Set.sdiff_eq] using (measure_inter_add_sdiff (μ:=ν) B mA)

theorem physicalAtomic_exact_columns [Countable (graphMassAtom ν)] {t : X→Y} (ht : Measurable t)
    (hT : (μ.withDensity (graphAtomicRows ν K none)).map t=ν.restrict (graphAtomicSet ν)ᶜ)
    (a : graphMassAtom ν) :
    (atomicMaterializedRows μ ν K t).restrict (univ×ˢ{a.val}) =
      (μ.withDensity (fun x => K x {a.val})).map (fun x => (x,a.val)) := by
  let C : Set (X×Y) := univ×ˢ{a.val}
  let A := graphAtomicSet ν
  have mC : MeasurableSet C := MeasurableSet.univ.prod (measurableSet_singleton _)
  let σ := (μ.withDensity (graphAtomicRows ν K none)).map (fun x => (x,t x))
  have hZ : σ C=0 := by
    have he : C=Prod.snd ⁻¹' ({a.val}:Set Y) := by ext z; simp [C]
    rw [he,← Measure.snd_apply (measurableSet_singleton _)]
    have hMap : Measurable (fun x => (x,t x)) := measurable_id.prodMk ht
    change (((μ.withDensity (graphAtomicRows ν K none)).map (fun x => (x,t x))).map Prod.snd) {a.val}=0
    rw [Measure.map_map measurable_snd hMap]
    change ((μ.withDensity (graphAtomicRows ν K none)).map t) {a.val}=0
    rw [hT,Measure.restrict_apply (measurableSet_singleton _),
      Set.singleton_inter_of_notMem (show a.val∉Aᶜ by simp [A,graphAtomicSet]),measure_empty]
  rw [physicalAtomic_decompose μ ν K t,Measure.restrict_add,
    show σ.restrict C=0 from Measure.restrict_eq_zero.mpr hZ,zero_add,Measure.restrict_restrict mC]
  have hsub : C⊆(univ:Set X)×ˢA := by
    intro z hz
    have e : z.2=a.val := hz.2
    exact ⟨trivial,e.symm ▸ a.2⟩
  rw [inter_eq_left.mpr hsub,show C=univ×ˢ{a.val} from rfl,graphKernel_restrict_column]

include hν in
theorem physicalAtomic_beta_upper [Countable (graphMassAtom ν)] {t : X→Y} (ht : Measurable t) :
    graphBudgetTV (μ.compProd K) (atomicMaterializedRows μ ν K t)≤ν.real (graphAtomicSet ν)ᶜ := by
  let ell := atomicMaterializedRows μ ν K t
  let π := μ.compProd K
  let A := graphAtomicSet ν
  let G : Set (X×Y) := univ×ˢA
  let γ := π.restrict G
  have hA : MeasurableSet A := graphAtomicSet_measurable ν
  have _ : IsProbabilityMeasure ell := materializedRows_probability μ (graphAtomicRows ν K)
    (graphAtomicRows_measurable ν K) (graphAtomicRows_sums ν K) _
    (fun j => (graphAtomicWrite_measurable ν j).comp ht)
  have _ : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (μ.compProd K))
  have hγπ : γ≤π := Measure.restrict_le_self
  have hγell : γ≤ell := by
    change γ≤atomicMaterializedRows μ ν K t
    rw [physicalAtomic_decompose μ ν K t]
    exact Measure.le_iff.mpr fun B mB => by rw [Measure.add_apply _ _ B]; exact le_add_of_nonneg_left (zero_le : (0 : ℝ≥0∞) ≤ _)
  have _ : IsFiniteMeasure γ := isFiniteMeasure_of_le _ hγπ
  have hc : γ.real univ=ν.real A := by
    change (π.restrict G univ).toReal=(ν A).toReal
    rw [Measure.restrict_apply_univ,show G=Prod.snd ⁻¹' A by ext z; simp [G],
      ← Measure.snd_apply hA,hν]
  have hu : ν.real A + ν.real Aᶜ=1 := by
    change (ν A).toReal+(ν Aᶜ).toReal=1
    rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
      measure_add_measure_compl hA,measure_univ,ENNReal.toReal_one]
  change graphBudgetTV π ell ≤ ν.real Aᶜ
  rw [graphBudgetTV_eq_one_sub_meet]
  have hMe : γ.real univ ≤ (π⊓ell).real univ :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (((inf_le_left : π⊓ell≤π) _).trans_lt (measure_lt_top π _)).ne).mpr ((le_inf hγπ hγell) _)
  linarith

include hν in
theorem actual_both_marginals_graph_distance (hRow : ∀ᵐ x ∂μ,∀ y,ν {y}=0 → K x {y}=0) :
    ∃ (t : X→Y) (ell : Measure (X×Y)), Measurable t ∧
      ell=((μ.withDensity (fun x => K x (graphAtomicSet ν)ᶜ)).map (fun x => (x,t x)))+
        (μ.compProd K).restrict (univ×ˢgraphAtomicSet ν) ∧
      (μ.withDensity (fun x => K x (graphAtomicSet ν)ᶜ)).map t=ν.restrict (graphAtomicSet ν)ᶜ ∧
      (∀ a : graphMassAtom ν, ell.restrict (univ×ˢ{a.val})=
        (μ.withDensity (fun x => K x {a.val})).map (fun x => (x,a.val))) ∧
      ell.fst=μ ∧ ell.snd=ν ∧ InTVGraphHull μ ν ell ∧
      graphBudgetTV (μ.compProd K) ell=ν.real (graphAtomicSet ν)ᶜ ∧
      (∀ η,InTVGraphHull μ ν η → ν.real (graphAtomicSet ν)ᶜ≤graphBudgetTV (μ.compProd K) η) ∧
      ∀ ε>0, ∃ N : ℕ, ∃ T : Fin N→X→Y, 0<N ∧
        (∀ i,MeasurePreserving (T i) μ ν) ∧ graphBudgetTV ell (graphBudgetAverage μ T)<ε := by
  classical
  let _ : Countable (graphMassAtom ν) := graphMassAtom_countable ν
  let _ : Encodable (graphMassAtom ν) := Encodable.ofCountable _
  let d := graphAtomicRows ν K none
  let A := graphAtomicSet ν
  have hd (x : X) : d x≤1 := by
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ:=K x))
  obtain ⟨t,ht,hT,hFib⟩ := actual_diffuse_weighted_residual_sheet μ d
    (graphAtomicRows_measurable ν K none) hd (ν.restrict Aᶜ) (graphAtomicResidualMass μ ν K hν)
  let ell := atomicMaterializedRows μ ν K t
  have hMarg := physicalAtomic_exact_targets μ ν K hν ht hT
  have hList (ε : ℝ) (he : 0<ε) :
      ∃ N : ℕ, ∃ T : Fin N→X→Y, 0<N ∧
        (∀ i,MeasurePreserving (T i) μ ν) ∧ graphBudgetTV ell (graphBudgetAverage μ T)<ε := by
    obtain ⟨N,T,hN,hTr,err⟩ := marked_rows_equal_mixtures_approx μ t ht (graphAtomicRows ν K)
      (graphAtomicRows_measurable ν K) (graphAtomicRows_sums ν K)
      (graphAtomicWrite ν) (graphAtomicWrite_measurable ν) hFib ε he
    rw [← hMarg.2]
    exact ⟨N,T,hN,hTr,err⟩
  have hHull : InTVGraphHull μ ν ell := by
    refine ⟨⟨?_⟩,fun ε he => ?_⟩
    · rw [← Measure.fst_univ,hMarg.1,measure_univ]
    · obtain ⟨N,T,hN,hTs,err⟩ := hList ε he
      have _ : NeZero N := ⟨hN.ne'⟩
      exact ⟨graphBudgetAverage μ T,equalGraphAverage_mem_convexHull μ ν T hTs,err⟩
  have hL := graphHull_beta_lower μ ν K hν hRow
  have hU := physicalAtomic_beta_upper μ ν K hν ht
  exact ⟨t,ell,ht,physicalAtomic_decompose μ ν K t,hT,physicalAtomic_exact_columns μ ν K ht hT,
    hMarg.1,hMarg.2,hHull,le_antisymm hU (hL ell hHull),hL,hList⟩

#print axioms actual_both_marginals_graph_distance
end ExactGraphDistance

section PrintedGraphDistance
variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
variable [StandardBorelSpace U] [StandardBorelSpace V]
variable (π : Measure (U×V)) [IsProbabilityMeasure π] [NullSingletonClass π.fst]

/-- Actual TV closure of finite convex combinations of both-marginal graphs,
    at the true minimum, with unchanged atomic columns and one residual Borel sheet. -/
def PrintedBothMarginalGraphDistance : Prop :=
    let _ : Nonempty V := nonempty_of_isProbabilityMeasure π.snd
    ∃ (t : U→V) (ell : Measure (U×V)), Measurable t ∧
      ell=((π.fst.withDensity (fun x => stdCondKernel π x (graphAtomicSet π.snd)ᶜ)).map
        (fun x => (x,t x)))+π.restrict (univ×ˢgraphAtomicSet π.snd) ∧
      (π.fst.withDensity (fun x => stdCondKernel π x (graphAtomicSet π.snd)ᶜ)).map t=
        π.snd.restrict (graphAtomicSet π.snd)ᶜ ∧
      (∀ a : graphMassAtom π.snd,ell.restrict (univ×ˢ{a.val})=
        (π.fst.withDensity (fun x => stdCondKernel π x {a.val})).map (fun x => (x,a.val))) ∧
      ell.fst=π.fst ∧ ell.snd=π.snd ∧ InTVGraphHull π.fst π.snd ell ∧
      graphBudgetTV π ell=π.snd.real (graphAtomicSet π.snd)ᶜ ∧
      (∀ η,InTVGraphHull π.fst π.snd η → π.snd.real (graphAtomicSet π.snd)ᶜ≤graphBudgetTV π η) ∧
      ∀ ε>0, ∃ N : ℕ, ∃ T : Fin N→U→V, 0<N ∧
        (∀ i,MeasurePreserving (T i) π.fst π.snd) ∧ graphBudgetTV ell (graphBudgetAverage π.fst T)<ε

/-- Invariants and Universality, Theorem 10.3.2 (inv:graph:main). -/
theorem printed_distance_both_marginals_fixed_10_3_2 :
    let _ : Nonempty U := nonempty_of_isProbabilityMeasure π.fst
    let _ : Nonempty V := nonempty_of_isProbabilityMeasure π.snd
    ((∀ᵐ x ∂π.fst,∀ y,π.snd {y}=0 → stdCondKernel π x {y}=0) ∨
      ∃ P : Lp ℝ 2 π.snd →L[ℝ] Lp ℝ 2 π.fst, IsCompactOperator P ∧ joiningMarkovRepresents π P) →
    PrintedBothMarginalGraphDistance π := by
  intro _ _ h
  have hR : ∀ᵐ x ∂π.fst,∀ y,π.snd {y}=0 → stdCondKernel π x {y}=0 := by
    rcases h with h | ⟨P,hP,hM⟩
    · exact h
    · exact compact_joining_rows_actual_atoms π P hP (joiningMarkovRepresents_indicator π P hM)
  have he := conditionalStandard_compProd π
  have h := actual_both_marginals_graph_distance π.fst π.snd (stdCondKernel π)
    (congrArg Measure.snd he.symm) hR
  rw [← he] at h
  exact h

#print axioms printed_distance_both_marginals_fixed_10_3_2
end PrintedGraphDistance

end
end InvariantsUniversality.Transport.GraphHull
