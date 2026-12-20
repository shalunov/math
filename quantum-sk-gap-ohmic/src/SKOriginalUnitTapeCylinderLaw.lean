module

public import SKOriginalCountingMixtureLaw
public import Mathlib.Probability.Independence.InfinitePi
public import SKR102UnitTapeGlue

@[expose] public section


-- SKOriginalUnitBlockRegeneration.lean SHA256 294d0ef4be139891a5f20c2a5583c0cb686bf470eec2ab79868f45cd17c6ab6b
noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal BigOperators Classical
namespace SK.PhysicalRenewal.Mehl

private theorem rootXor_iff (a b c : Bool) : (a ^^ b)=c ↔ b=(a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- A deterministic initial-spin change multiplies only the spin sign;
the Poisson shape and every physical clock remain exactly the same. -/
theorem physical_absolute_clock_xor {n : ℕ} (a : Bool) (d : Fin n→ℝ) (s : ℝ) :
    Marked.bitP (physicalAbsoluteClockPath a d) s =
      (a ^^ Marked.bitP (physicalAbsoluteClockPath false d) s) := by
  simp only [physicalAbsoluteClockPath_bit,physicalClockSpinAt,spinAfter_eq_RateP_nextBit]
  unfold Marked.nextBit
  split_ifs <;> cases a <;> rfl

private theorem fixedClock_eventAsTest (Γ β : ℝ) (a : Bool)
    {T : Set Marked.PathP} (hT : MeasurableSet T) :
    originalFixedSpinClockMeasure Γ β a T =
      normalizedPhysicalClockTest Γ β (fun _ d=>T.indicator (fun _=>1) (physicalAbsoluteClockPath a d)) := by
  have h := originalFixedSpinClockMeasure_lintegral Γ β a (T.indicator (fun _=>1))
    (measurable_const.indicator hT)
  rwa [lintegral_indicator hT,lintegral_const,one_mul,Measure.restrict_apply_univ] at h

theorem original_fixed_clock_readings_xor {k : ℕ} (Γ β : ℝ) (a : Bool)
    (t : Fin k→ℝ) (b : Fin k→Bool) :
    originalFixedSpinClockMeasure Γ β a (finitePhysicalClockReadings t b) =
      originalFixedSpinClockMeasure Γ β false (finitePhysicalClockReadings t (fun i=>a ^^ b i)) := by
  rw [fixedClock_eventAsTest Γ β a (finitePhysicalClockReadings_measurable t b),
    fixedClock_eventAsTest Γ β false (finitePhysicalClockReadings_measurable t (fun i=>a ^^ b i))]
  unfold normalizedPhysicalClockTest
  apply tsum_congr
  intro q
  congr 1
  apply lintegral_congr
  intro d
  have h : physicalAbsoluteClockPath a d∈finitePhysicalClockReadings t b ↔
      physicalAbsoluteClockPath false d∈finitePhysicalClockReadings t (fun i=>a ^^ b i) := by
    constructor
    · intro x i
      exact (rootXor_iff _ _ _).mp ((physical_absolute_clock_xor a d (t i)).symm.trans (x i))
    · intro x i
      exact (physical_absolute_clock_xor a d (t i)).trans ((rootXor_iff _ _ _).mpr (x i))
  change (finitePhysicalClockReadings t b).indicator (fun _ => (1:ℝ≥0∞)) (physicalAbsoluteClockPath a d) =
    (finitePhysicalClockReadings t (fun i=>a ^^ b i)).indicator (fun _ => 1) (physicalAbsoluteClockPath false d)
  by_cases hd : physicalAbsoluteClockPath a d∈finitePhysicalClockReadings t b
  · rw [Set.indicator_of_mem hd,Set.indicator_of_mem (h.mp hd)]
  · rw [Set.indicator_of_notMem hd,Set.indicator_of_notMem (fun e=>hd (h.mpr e))]

/-- Two independent, unconditioned Poisson clocks glue to the single
original physical clock. The second block uses relative parity from its
own false start, so the actual spin at the cut is inherited. This is an
event equality for arbitrary finite readings, not a RateP hypothesis. -/
theorem original_fixed_clock_relative_product_cylinder {k l : ℕ} (Γ β s : ℝ)
    (hΓ : 0≤Γ) (hs : 0≤s) (hsβ : s≤β) (a : Bool)
    (x : Fin k→ℝ) (u : Fin k→Bool) (hx : ∀i,x i≤s)
    (y : Fin l→ℝ) (v : Fin l→Bool) (hy : ∀i,0≤y i) :
    ((originalFixedSpinClockMeasure Γ s a).prod (originalFixedSpinClockMeasure Γ (β-s) false))
      {q : Marked.PathP×Marked.PathP | q.1∈finitePhysicalClockReadings x u ∧
        ∀ i,(Marked.bitP q.1 s ^^ Marked.bitP q.2 (y i))=v i} =
    originalFixedSpinClockMeasure Γ β a
      (finitePhysicalClockReadings x u ∩ finitePhysicalClockReadings (fun i=>s+y i) v) := by
  have := originalFixedSpinClockMeasure_probability Γ (β-s) hΓ (sub_nonneg.mpr hsβ) false
  let L (b : Bool) := finitePhysicalClockReadings x u ∩ physicalClockPinnedAt s b
  let R (b : Bool) := finitePhysicalClockReadings y (fun i=>b ^^ v i)
  let C (b : Bool) := L b ∩ finitePhysicalClockReadings (fun i=>s+y i) v
  have hL (b) : MeasurableSet (L b) := (finitePhysicalClockReadings_measurable x u).inter
    (physicalClockPinnedAt_measurable s b)
  have hR (b) : MeasurableSet (R b) := finitePhysicalClockReadings_measurable _ _
  have hC (b) : MeasurableSet (C b) := (hL b).inter (finitePhysicalClockReadings_measurable _ _)
  have dis : Disjoint (L false) (L true) := by
    refine Set.disjoint_left.mpr ?_
    intro z h0 h1
    have hfalse : Marked.bitP z s=false := h0.2
    have htrue : Marked.bitP z s=true := h1.2
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  have dProd : Disjoint (L false ×ˢ R false) (L true ×ˢ R true) :=
    Set.disjoint_left.mpr (fun _ h0 h1=>Set.disjoint_left.mp dis h0.1 h1.1)
  have dLine : Disjoint (C false) (C true) :=
    Set.disjoint_left.mpr (fun _ h0 h1=>Set.disjoint_left.mp dis h0.1 h1.1)
  have pUnion :
      {q : Marked.PathP×Marked.PathP | q.1∈finitePhysicalClockReadings x u ∧
        ∀ i,(Marked.bitP q.1 s ^^ Marked.bitP q.2 (y i))=v i} =
        (L false ×ˢ R false)∪(L true ×ˢ R true) := by
    ext q
    constructor
    · rintro ⟨h₀,h₁⟩
      cases h : Marked.bitP q.1 s with
      | false =>
        refine Or.inl ⟨⟨h₀,h⟩,?_⟩
        intro i
        have e := h₁ i
        rw [h] at e
        exact (rootXor_iff _ _ _).mp e
      | true =>
        refine Or.inr ⟨⟨h₀,h⟩,?_⟩
        intro i
        have e := h₁ i
        rw [h] at e
        exact (rootXor_iff _ _ _).mp e
    · rintro (⟨⟨h₀,h⟩,h₁⟩ | ⟨⟨h₀,h⟩,h₁⟩)
      · exact ⟨h₀,fun i=>by rw [show Marked.bitP q.1 s=false from h];exact (rootXor_iff _ _ _).mpr (h₁ i)⟩
      · exact ⟨h₀,fun i=>by rw [show Marked.bitP q.1 s=true from h];exact (rootXor_iff _ _ _).mpr (h₁ i)⟩
  have sUnion : finitePhysicalClockReadings x u ∩ finitePhysicalClockReadings (fun i=>s+y i) v =
      C false∪C true := by
    ext z
    constructor
    · rintro ⟨h₀,h₁⟩
      cases h : Marked.bitP z s with
      | false => exact Or.inl ⟨⟨h₀,h⟩,h₁⟩
      | true => exact Or.inr ⟨⟨h₀,h⟩,h₁⟩
    · rintro (⟨⟨h₀,_⟩,h₁⟩ | ⟨⟨h₀,_⟩,h₁⟩) <;> exact ⟨h₀,h₁⟩
  have term (b : Bool) :
      ((originalFixedSpinClockMeasure Γ s a).prod (originalFixedSpinClockMeasure Γ (β-s) false))
          (L b ×ˢ R b) = originalFixedSpinClockMeasure Γ β a (C b) := by
    rw [Measure.prod_prod,show R b=finitePhysicalClockReadings y (fun i=>b ^^ v i) from rfl,
      ←original_fixed_clock_readings_xor Γ (β-s) b y v]
    exact (original_clock_arbitrary_cylinder_regeneration Γ β s hΓ hs hsβ a b x u hx y v hy).symm
  rw [pUnion,sUnion,measure_union dProd ((hL true).prod (hR true)),measure_union dLine (hC true),
    term false,term true]

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.original_fixed_clock_readings_xor
#print axioms SK.PhysicalRenewal.Mehl.original_fixed_clock_relative_product_cylinder
end

-- SKOriginalFairRootRebase.lean SHA256 4c3907eff10b048cd9dcc99d54b825bc983e66f13e0a1be5087aa7df3b458f0d
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Marked.UnitGlue

/-- A fair original root, reanchored by XOR against the same block tape. -/
def fairRoot : Measure Bool :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

theorem fairRoot_singleton (b : Bool) : fairRoot {b}=(2:ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fairRoot,Measure.smul_apply,Measure.add_apply,Set.indicator]

instance fairRoot_probability : IsProbabilityMeasure fairRoot where
  measure_univ := by
    rw [fairRoot,Measure.smul_apply,Measure.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ false),
      Measure.dirac_apply_of_mem (Set.mem_univ true)]
    change (2:ℝ≥0∞)⁻¹ * (1+1)=1
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem fairRoot_xor_preimage (b : Bool) (S : Set Bool) :
    fairRoot ((fun a=>a ^^ b) ⁻¹' S)=fairRoot S := by
  cases b
  · have e : (fun a : Bool=>a ^^ false) = id := by
      funext a
      cases a <;> rfl
    rw [e,Set.preimage_id]
  · simp only [fairRoot,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply,
      Set.indicator_apply,Set.mem_preimage,Pi.one_apply]
    change (2:ℝ≥0∞)⁻¹ * ((if true∈S then 1 else 0)+(if false∈S then 1 else 0)) =
      (2:ℝ≥0∞)⁻¹ * ((if false∈S then 1 else 0)+(if true∈S then 1 else 0))
    exact congrArg (fun z : ℝ≥0∞=>(2:ℝ≥0∞)⁻¹*z) (add_comm _ _)

/-- Fair reanchoring preserves the entire block array jointly, not just
the law of the reanchored bit. No extra independent random anchor is drawn. -/
theorem fair_xor_rebase_preserves {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [SFinite ν] (r : Ω→Bool) (hr : Measurable r) :
    MeasurePreserving (fun q : Bool×Ω => (q.1 ^^ r q.2,q.2)) (fairRoot.prod ν) (fairRoot.prod ν) := by
  let f : Bool×Ω→Bool×Ω := fun q=>(q.1 ^^ r q.2,q.2)
  have hX : Measurable (fun u : Bool×Bool=>u.1 ^^ u.2) := measurable_of_finite _
  have mf : Measurable f :=
    (hX.comp (measurable_fst.prodMk (hr.comp measurable_snd))).prodMk measurable_snd
  refine ⟨mf,?_⟩
  ext S hS
  rw [Measure.map_apply mf hS,Measure.prod_apply_symm (mf hS),Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro z
  exact fairRoot_xor_preimage (r z) ((fun a : Bool=>(a,z)) ⁻¹' S)

end Marked.UnitGlue
#print axioms Marked.UnitGlue.fairRoot_singleton
#print axioms Marked.UnitGlue.fair_xor_rebase_preserves
end

-- SKOriginalUnitWindowProduct.lean SHA256 fe16843c88ec91981acc2bb1b0e6d702911915e8a6b8127334ea3548442af316
noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal BigOperators Classical
namespace SK.PhysicalRenewal.Mehl

/-- All finite reads of an arbitrary sampler agree with a fixed-spin
clock on the specified closed window. Endpoints and repeated reads are
allowed; no global RateP path is assumed. -/
def ClockReadsOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (read : Ω→ℝ→Bool) (Γ s : ℝ) (a : Bool) : Prop :=
  ∀ {k : ℕ} (x : Fin k→ℝ) (u : Fin k→Bool), (∀i,x i∈Icc (0:ℝ) s) →
    μ {z | ∀ i,read z (x i)=u i} =
      originalFixedSpinClockMeasure Γ s a (finitePhysicalClockReadings x u)

theorem clock_reads_with_pin_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {read : Ω→ℝ→Bool} (m : ∀t,Measurable (fun z=>read z t))
    {Γ s : ℝ} {a : Bool} (h : ClockReadsOn μ read Γ s a) (hs : 0≤s)
    {k : ℕ} (x : Fin k→ℝ) (hx : ∀ i,x i∈Icc (0:ℝ) s) :
    μ.map (fun z=>(read z s,fun i=>read z (x i))) =
      (originalFixedSpinClockMeasure Γ s a).map
        (fun z=>(Marked.bitP z s,fun i=>Marked.bitP z (x i))) := by
  have mA : Measurable (fun z=>(read z s,fun i=>read z (x i))) :=
    (m s).prodMk (Measurable.of_eval (fun i=>m (x i)))
  have mB : Measurable (fun z : Marked.PathP=>(Marked.bitP z s,fun i=>Marked.bitP z (x i))) :=
    (Marked.bitMeas s).prodMk (Measurable.of_eval (fun i=>Marked.bitMeas (x i)))
  apply Measure.ext_of_singleton
  rintro ⟨b,u⟩
  rw [Measure.map_apply mA (measurableSet_singleton _),
    Measure.map_apply mB (measurableSet_singleton _)]
  have hx' (i : Fin (k+1)) : Fin.cons (α:=fun _=>ℝ) s x i∈Icc (0:ℝ) s := by
    refine Fin.cases (motive:=fun j=>Fin.cons (α:=fun _=>ℝ) s x j∈Icc (0:ℝ) s) ?_ (fun j=>?_) i
    · simpa only [Fin.cons_zero] using (show s∈Icc (0:ℝ) s from ⟨hs,le_rfl⟩)
    · simpa only [Fin.cons_succ] using hx j
  have l : (fun z=>(read z s,fun i=>read z (x i))) ⁻¹' {(b,u)} =
      {z | ∀ i,read z (Fin.cons (α:=fun _=>ℝ) s x i)=Fin.cons (α:=fun _=>Bool) b u i} := by
    ext z
    change (read z s,(fun i=>read z (x i)))=(b,u) ↔
      ∀ i,read z (Fin.cons (α:=fun _=>ℝ) s x i)=Fin.cons (α:=fun _=>Bool) b u i
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h₀,h₁⟩ i
      exact Fin.cases (motive:=fun j=>read z (Fin.cons (α:=fun _=>ℝ) s x j)=Fin.cons (α:=fun _=>Bool) b u j)
        (by simpa only [Fin.cons_zero] using h₀)
        (fun j=>by simpa only [Fin.cons_succ] using congrFun h₁ j) i
    · intro e
      exact ⟨by simpa only [Fin.cons_zero] using e 0,
        funext fun j=>by simpa only [Fin.cons_succ] using e j.succ⟩
  have r : (fun z : Marked.PathP=>(Marked.bitP z s,fun i=>Marked.bitP z (x i))) ⁻¹' {(b,u)} =
      finitePhysicalClockReadings (Fin.cons (α:=fun _=>ℝ) s x) (Fin.cons (α:=fun _=>Bool) b u) := by
    ext z
    change (Marked.bitP z s,(fun i=>Marked.bitP z (x i)))=(b,u) ↔
      ∀ i,Marked.bitP z (Fin.cons (α:=fun _=>ℝ) s x i)=Fin.cons (α:=fun _=>Bool) b u i
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h₀,h₁⟩ i
      exact Fin.cases (motive:=fun j=>Marked.bitP z (Fin.cons (α:=fun _=>ℝ) s x j)=Fin.cons (α:=fun _=>Bool) b u j)
        (by simpa only [Fin.cons_zero] using h₀)
        (fun j=>by simpa only [Fin.cons_succ] using congrFun h₁ j) i
    · intro e
      exact ⟨by simpa only [Fin.cons_zero] using e 0,
        funext fun j=>by simpa only [Fin.cons_succ] using e j.succ⟩
  rw [l,r]
  exact h (Fin.cons (α:=fun _=>ℝ) s x) (Fin.cons (α:=fun _=>Bool) b u) hx'

/-- Append one independent open clock. This transports only required
finite marginal data about the preceding window, not a whole-path
equality of path constructions. -/
theorem clock_reads_append_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {read : Ω→ℝ→Bool} (m : ∀t,Measurable (fun z=>read z t))
    {Γ s t : ℝ} {a : Bool} (h : ClockReadsOn μ read Γ s a) (hΓ : 0≤Γ)
    (hs : 0≤s) (ht : 0≤t)
    {k l : ℕ} (x : Fin k→ℝ) (u : Fin k→Bool) (hx : ∀i,x i∈Icc (0:ℝ) s)
    (y : Fin l→ℝ) (v : Fin l→Bool) (hy : ∀i,0≤y i) :
    (μ.prod (originalFixedSpinClockMeasure Γ t false))
      {q : Ω×Marked.PathP | (∀ i,read q.1 (x i)=u i) ∧
        ∀ i,(read q.1 s ^^ Marked.bitP q.2 (y i))=v i} =
    originalFixedSpinClockMeasure Γ (s+t) a
      (finitePhysicalClockReadings x u ∩ finitePhysicalClockReadings (fun i=>s+y i) v) := by
  let W := originalFixedSpinClockMeasure Γ s a
  let Z := originalFixedSpinClockMeasure Γ t false
  let D := Bool×(Fin k→Bool)
  let f : Ω→D := fun q=>(read q s,fun i=>read q (x i))
  let g : Marked.PathP→D := fun q=>(Marked.bitP q s,fun i=>Marked.bitP q (x i))
  let E : Set (D×Marked.PathP) :=
    {q | q.1.2=u ∧ ∀ i,(q.1.1 ^^ Marked.bitP q.2 (y i))=v i}
  have : IsProbabilityMeasure W := originalFixedSpinClockMeasure_probability Γ s hΓ hs a
  have : IsProbabilityMeasure Z := originalFixedSpinClockMeasure_probability Γ t hΓ ht false
  have mf : Measurable f := (m s).prodMk (Measurable.of_eval (fun i=>m (x i)))
  have mg : Measurable g := (Marked.bitMeas s).prodMk
    (Measurable.of_eval (fun i=>Marked.bitMeas (x i)))
  have mX : Measurable (fun q : Bool×Bool=>q.1 ^^ q.2) := measurable_of_finite _
  have mE : MeasurableSet E := by
    have hE : E={q : D×Marked.PathP | q.1.2=u} ∩
        ⋂ i,{q : D×Marked.PathP | (q.1.1 ^^ Marked.bitP q.2 (y i))=v i} := by
      ext q
      simp [E]
    rw [hE]
    exact (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
      (MeasurableSet.iInter fun i=>measurableSet_eq_fun
        (mX.comp ((measurable_fst.comp measurable_fst).prodMk ((Marked.bitMeas (y i)).comp measurable_snd)))
        measurable_const)
  have hfg : μ.map f = W.map g := clock_reads_with_pin_map m h hs x hx
  have mFP : Measurable (Prod.map f (id : Marked.PathP→Marked.PathP)) :=
    mf.prodMap measurable_id
  have mGP : Measurable (Prod.map g (id : Marked.PathP→Marked.PathP)) :=
    mg.prodMap measurable_id
  have eq₀ : (μ.prod Z).map (Prod.map f (id : Marked.PathP→Marked.PathP)) =
      (μ.map f).prod Z := by
    symm
    simpa only [Measure.map_id] using Measure.map_prod_map μ Z mf measurable_id
  have eq₁ : (W.prod Z).map (Prod.map g (id : Marked.PathP→Marked.PathP)) =
      (W.map g).prod Z := by
    symm
    simpa only [Measure.map_id] using Measure.map_prod_map W Z mg measurable_id
  have hLeft : Prod.map f (id : Marked.PathP→Marked.PathP) ⁻¹' E =
      {q | (∀ i,read q.1 (x i)=u i) ∧ ∀ i,(read q.1 s ^^ Marked.bitP q.2 (y i))=v i} := by
    ext q
    exact and_congr (funext_iff) Iff.rfl
  have hRight : Prod.map g (id : Marked.PathP→Marked.PathP) ⁻¹' E =
      {q | q.1∈finitePhysicalClockReadings x u ∧
        ∀ i,(Marked.bitP q.1 s ^^ Marked.bitP q.2 (y i))=v i} := by
    ext q
    exact and_congr (funext_iff) Iff.rfl
  rw [←hLeft,←Measure.map_apply mFP mE,eq₀,hfg,←eq₁,Measure.map_apply mGP mE,hRight]
  have e := original_fixed_clock_relative_product_cylinder Γ (s+t) s hΓ hs
    (le_add_of_nonneg_right ht) a x u (fun i=>(hx i).2) y v hy
  simpa only [add_sub_cancel_left] using e

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.clock_reads_with_pin_map
#print axioms SK.PhysicalRenewal.Mehl.clock_reads_append_product
end

-- SKOriginalUnitLastProduct.lean SHA256 2446d5aaa4f5f8e0fe1edf69ddb1139fddbd3378356decb4ade5fa199ee0eb36
open MeasureTheory

namespace SK.PhysicalRenewal.Mehl

/-- Isolate the last coordinate of a finite independent clock-block product.
In the target pair, the preceding blocks remain in their original order.
This includes the empty preceding product. -/
theorem original_block_product_split_last {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving
      (fun q : Fin (n + 1) → Ω => ((fun j : Fin n => q j.castSucc), q (Fin.last n)))
      (Measure.pi (fun _ : Fin (n + 1) => μ))
      ((Measure.pi (fun _ : Fin n => μ)).prod μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) (Fin.last n)
  have he : MeasurePreserving e
      (Measure.pi (fun _ : Fin (n + 1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)
  have hs : MeasurePreserving (Prod.swap : Ω × (Fin n → Ω) → (Fin n → Ω) × Ω)
      (μ.prod (Measure.pi (fun _ : Fin n => μ)))
      ((Measure.pi (fun _ : Fin n => μ)).prod μ) :=
    Measure.measurePreserving_swap
  have hfun : (Prod.swap ∘ e) = fun q => ((fun j : Fin n => q j.castSucc), q (Fin.last n)) := by
    funext q
    apply Prod.ext
    · funext j
      change q ((Fin.last n).succAbove j) = q j.castSucc
      rw [Fin.succAbove_last_apply]
    · rfl
  rw [← hfun]
  exact hs.comp he

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_block_product_split_last

-- SKOriginalFiniteUnitWindowLaw.lean SHA256 357332b88c869d811882278a6ae6da72355275f573f6be53fe906d4f5e55e22e
noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal BigOperators Classical
namespace SK.PhysicalRenewal.Mehl

def unitFalseClock : Measure Marked.PathP := originalFixedSpinClockMeasure 1 1 false

instance unitFalseClock_probability : IsProbabilityMeasure unitFalseClock :=
  originalFixedSpinClockMeasure_probability 1 1 (by norm_num) (by norm_num) false

def finiteUnitBlocks (n : ℕ) : Measure (Fin n→Marked.PathP) :=
  Measure.pi (fun _=>unitFalseClock)

instance finiteUnitBlocks_probability (n : ℕ) : IsProbabilityMeasure (finiteUnitBlocks n) := by
  unfold finiteUnitBlocks
  infer_instance

/-- Rightmost extension of a finite tape, at the actual inherited
boundary spin. Earlier windows are not reset. At the final integer it
can be read from the preceding block: no sampling beyond the window. -/
def finiteUnitRead : (n : ℕ)→Bool→(Fin n→Marked.PathP)→ℝ→Bool
  | 0,a,_,_ => a
  | n+1,a,q,t =>
      if t≤(n:ℝ) then finiteUnitRead n a (fun i=>q i.castSucc) t
      else finiteUnitRead n a (fun i=>q i.castSucc) n ^^
        Marked.bitP (q (Fin.last n)) (t-n)

theorem finite_unit_read_measurable (n : ℕ) (a : Bool) (t : ℝ) :
    Measurable (fun q=>finiteUnitRead n a q t) := by
  induction n generalizing t with
  | zero => exact measurable_const
  | succ n ih =>
    let rest : (Fin (n+1)→Marked.PathP)→(Fin n→Marked.PathP) := fun q i=>q i.castSucc
    have hR : Measurable rest := Measurable.of_eval (fun i=>measurable_pi_apply i.castSucc)
    have mX : Measurable (fun z : Bool×Bool=>z.1 ^^ z.2) := measurable_of_finite _
    by_cases h : t≤(n:ℝ)
    · simp only [finiteUnitRead,if_pos h]
      change Measurable ((fun q=>finiteUnitRead n a q t) ∘ rest)
      exact (ih t).comp hR
    · simp only [finiteUnitRead,if_neg h]
      change Measurable ((fun z : Bool×Bool=>z.1 ^^ z.2) ∘
        (fun q : Fin (n+1)→Marked.PathP=> (finiteUnitRead n a (rest q) n, Marked.bitP (q (Fin.last n)) (t-n))))
      exact mX.comp
        (((ih n).comp hR).prodMk ((Marked.bitMeas (t-n)).comp (measurable_pi_apply (Fin.last n))))

private theorem finite_unit_split_last (n : ℕ) :
    MeasurePreserving (fun q : Fin (n+1)→Marked.PathP=>
      ((fun i : Fin n=>q i.castSucc),q (Fin.last n)))
      (finiteUnitBlocks (n+1)) ((finiteUnitBlocks n).prod unitFalseClock) :=
  original_block_product_split_last unitFalseClock n

/-- Exact finite-window equality of all actual spin cylinders for the
independent unit-block construction, including all interval endpoints.
A fixed initial spin is enough; the fair rebasing is applied outside
this theorem and does not enter the induction. -/
theorem finite_unit_blocks_original_reads (n : ℕ) (a : Bool) :
    ClockReadsOn (finiteUnitBlocks n) (finiteUnitRead n a) 1 n a := by
  induction n with
  | zero =>
    intro k x v hx
    simp only [Nat.cast_zero] at hx
    simp only [Nat.cast_zero,finiteUnitRead]
    have hx0 (i : Fin k) : x i=0 := le_antisymm (hx i).2 (hx i).1
    let μ := originalFixedSpinClockMeasure 1 0 a
    have : IsProbabilityMeasure μ := originalFixedSpinClockMeasure_probability 1 0 (by norm_num) (by norm_num) a
    have h0 := originalFixedSpinClock_initial_ae 1 0 a
    change finiteUnitBlocks 0 {z : Fin 0→Marked.PathP | ∀ i,a=v i} =
      μ (finitePhysicalClockReadings x v)
    by_cases h : ∀ i,a=v i
    · have e : finitePhysicalClockReadings x v =ᵐ[μ] (univ : Set Marked.PathP) := by
        filter_upwards [h0] with z hz
        exact propext ⟨fun _=>trivial,fun _ i=>by
          simpa only [hx0 i,hz] using h i⟩
      have e₀ : {z : Fin 0→Marked.PathP | ∀ i,a=v i} = univ := by
        ext z
        exact ⟨fun _=>trivial,fun _=>h⟩
      rw [e₀,measure_congr e,measure_univ,measure_univ]
    · have e : finitePhysicalClockReadings x v =ᵐ[μ] (∅ : Set Marked.PathP) := by
        filter_upwards [h0] with z hz
        exact propext ⟨fun w=>h (fun i=>by
          have H : Marked.bitP z (x i)=v i := w i
          simpa only [hx0 i,hz] using H),False.elim⟩
      have e₀ : {z : Fin 0→Marked.PathP | ∀ i,a=v i} = ∅ := by ext z; simp [h]
      rw [e₀,measure_congr e,measure_empty,measure_empty]
  | succ n ih =>
    intro k x v hx
    let L := {i : Fin k // x i≤(n:ℝ)}
    let R := {i : Fin k // (n:ℝ)<x i}
    let eL := Fintype.equivFin L
    let eR := Fintype.equivFin R
    let xL (i : Fin (Fintype.card L)) := x (eL.symm i).val
    let xR (i : Fin (Fintype.card R)) := x (eR.symm i).val-(n:ℝ)
    let vL (i : Fin (Fintype.card L)) := v (eL.symm i).val
    let vR (i : Fin (Fintype.card R)) := v (eR.symm i).val
    have lx (i) : xL i∈Icc (0:ℝ) n := ⟨(hx _).1,(eL.symm i).property⟩
    have rx (i) : 0≤xR i := sub_nonneg.mpr (eR.symm i).property.le
    let A : Set ((Fin n→Marked.PathP)×Marked.PathP) :=
      {q | (∀ i,finiteUnitRead n a q.1 (xL i)=vL i) ∧
        ∀ i,(finiteUnitRead n a q.1 n ^^ Marked.bitP q.2 (xR i))=vR i}
    have mX : Measurable (fun q : Bool×Bool=>q.1 ^^ q.2) := measurable_of_finite _
    have mA : MeasurableSet A := by
      have e : A=(⋂ i,{q : (Fin n→Marked.PathP)×Marked.PathP |
          finiteUnitRead n a q.1 (xL i)=vL i})∩
          ⋂ i,{q : (Fin n→Marked.PathP)×Marked.PathP |
            (finiteUnitRead n a q.1 n ^^ Marked.bitP q.2 (xR i))=vR i} := by
        ext q; simp [A]
      rw [e]
      exact (MeasurableSet.iInter fun i=>measurableSet_eq_fun
        ((finite_unit_read_measurable n a (xL i)).comp measurable_fst) measurable_const).inter
        (MeasurableSet.iInter fun i=>measurableSet_eq_fun
          (mX.comp (((finite_unit_read_measurable n a n).comp measurable_fst).prodMk
            ((Marked.bitMeas (xR i)).comp measurable_snd))) measurable_const)
    let f : (Fin (n+1)→Marked.PathP)→((Fin n→Marked.PathP)×Marked.PathP) :=
      fun z=>((fun i=>z i.castSucc),z (Fin.last n))
    have left : {z | ∀ i,finiteUnitRead (n+1) a z (x i)=v i}=f ⁻¹' A := by
      ext z
      change (∀i,finiteUnitRead (n+1) a z (x i)=v i) ↔ f z∈A
      constructor
      · intro h
        refine ⟨fun i=>?_,fun i=>?_⟩
        · simpa only [finiteUnitRead,if_pos (lx i).2,xL,vL,f] using h (eL.symm i).val
        · simpa only [finiteUnitRead,if_neg (not_le.mpr (eR.symm i).property),xR,vR,f]
            using h (eR.symm i).val
      · rintro ⟨hL,hR⟩ i
        by_cases e : x i≤(n:ℝ)
        · simpa only [xL,vL,Equiv.symm_apply_apply,f,finiteUnitRead,if_pos e]
            using hL (eL ⟨i,e⟩)
        · simpa only [xR,vR,Equiv.symm_apply_apply,f,finiteUnitRead,if_neg e]
            using hR (eR ⟨i,lt_of_not_ge e⟩)
    have right : finitePhysicalClockReadings x v =
        finitePhysicalClockReadings xL vL∩finitePhysicalClockReadings (fun i=>(n:ℝ)+xR i) vR := by
      ext z
      constructor
      · intro h
        exact ⟨fun i=>h (eL.symm i).val,fun i=>by
          have e : (n:ℝ)+xR i=x (eR.symm i).val := by unfold xR;ring
          simpa only [e,vR] using h (eR.symm i).val⟩
      · rintro ⟨hL,hR⟩ i
        by_cases e : x i≤(n:ℝ)
        · simpa only [xL,vL,Equiv.symm_apply_apply] using hL (eL ⟨i,e⟩)
        · let j : R := ⟨i,lt_of_not_ge e⟩
          have H : Marked.bitP z ((n:ℝ)+xR (eR j)) = vR (eR j) := hR (eR j)
          have hj : (eR.symm (eR j)).val=i := congrArg Subtype.val (eR.symm_apply_apply j)
          simp only [xR,vR,hj] at H
          rwa [show (n:ℝ)+(x i-n)=x i by ring] at H
    have sp : MeasurePreserving f (finiteUnitBlocks (n+1)) ((finiteUnitBlocks n).prod unitFalseClock) :=
      finite_unit_split_last n
    have h := clock_reads_append_product (finite_unit_read_measurable n a) ih
      (by norm_num : (0:ℝ)≤1) (Nat.cast_nonneg n) (by norm_num : (0:ℝ)≤1) xL vL lx xR vR rx
    change finiteUnitBlocks (n+1) _ = originalFixedSpinClockMeasure 1 ((n+1:ℕ):ℝ) a _
    rw [left,←Measure.map_apply sp.measurable mA,sp.map_eq,right,Nat.cast_succ]
    exact h

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.finite_unit_blocks_original_reads
end

-- SKOriginalWholeTapeFiniteReadLaw.lean SHA256 0676fbfbe63e13b6d5abd83d687f08e79739144e56cb92a2348200a6224ef7e0
noncomputable section
open MeasureTheory Set Filter Finset
open SK.PhysicalRenewal.Mehl
open scoped ENNReal BigOperators Classical
namespace Marked.UnitGlue

def infiniteUnitBlocks : Measure (ℤ→PathP) := Measure.infinitePi (fun _=>unitFalseClock)

instance infiniteUnitBlocks_probability : IsProbabilityMeasure infiniteUnitBlocks := by
  unfold infiniteUnitBlocks
  infer_instance

def unitTapeMeasure : Measure Tape := fairRoot.prod infiniteUnitBlocks

instance unitTapeMeasure_probability : IsProbabilityMeasure unitTapeMeasure := by
  unfold unitTapeMeasure
  infer_instance

def unitTelegraphPrior : Measure PathP := unitTapeMeasure.map path

instance unitTelegraphPrior_probability : IsProbabilityMeasure unitTelegraphPrior := by
  constructor
  rw [unitTelegraphPrior,Measure.map_apply path_meas MeasurableSet.univ,Set.preimage_univ,measure_univ]

def clippedUnitBlocks (lo : ℤ) (n : ℕ) (z : ℤ→PathP) (i : Fin n) : PathP :=
  z (lo+(i.val:ℤ))

private theorem clippedUnitBlocks_meas (lo : ℤ) (n : ℕ) : Measurable (clippedUnitBlocks lo n) :=
  Measurable.of_eval (fun i=>measurable_pi_apply (lo+(i.val:ℤ)))

theorem clipped_unit_blocks_product (lo : ℤ) (n : ℕ) :
    infiniteUnitBlocks.map (clippedUnitBlocks lo n) = finiteUnitBlocks n := by
  let f (i : Fin n) : ℤ := lo+(i.val:ℤ)
  have hf : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have h : (i.val:ℤ)=(j.val:ℤ) := add_left_cancel e
    exact_mod_cast h
  unfold infiniteUnitBlocks finiteUnitBlocks
  change (Measure.infinitePi (fun _ : ℤ=>unitFalseClock)).map (fun q i=>q (f i)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj hf,Measure.infinitePi_eq_pi]

private theorem start_eq_fair_rebase (q : Tape) (lo : ℤ) :
    start q lo = (q.1 ^^ start (false,q.2) lo) := by
  rcases q with ⟨b,z⟩
  cases b
  · simp only [Bool.false_xor]
  · have e := path_bit_not_initial false z (lo:ℝ)
    simpa only [Bool.not_false,path_bit_int,Bool.true_xor] using e

/-- At any integer anchor, even to the left of zero, the actual initial
spin on the clipped window is fair and independent of the entire
relevant block array. The deterministic possible correlation with the
unrebased origin spin is kept, not discarded. -/
theorem clipped_unit_tape_product (lo : ℤ) (n : ℕ) :
    MeasurePreserving
      (fun q : Tape=>(start q lo,clippedUnitBlocks lo n q.2))
      unitTapeMeasure (fairRoot.prod (finiteUnitBlocks n)) := by
  let r (z : ℤ→PathP) := start (false,z) lo
  have m : Measurable r := (start_meas lo).comp (measurable_const.prodMk measurable_id)
  have h := fair_xor_rebase_preserves infiniteUnitBlocks r m
  have hF : MeasurePreserving (clippedUnitBlocks lo n) infiniteUnitBlocks (finiteUnitBlocks n) :=
    ⟨clippedUnitBlocks_meas lo n,clipped_unit_blocks_product lo n⟩
  have hG : MeasurePreserving
      (Prod.map (id : Bool→Bool) (clippedUnitBlocks lo n))
      unitTapeMeasure (fairRoot.prod (finiteUnitBlocks n)) := by
    refine ⟨measurable_id.prodMap hF.measurable,?_⟩
    rw [unitTapeMeasure,←Measure.map_prod_map fairRoot infiniteUnitBlocks measurable_id hF.measurable,
      Measure.map_id,hF.map_eq]
  have hh := hG.comp h
  have e : (fun q : Tape=>(start q lo,clippedUnitBlocks lo n q.2)) =
      Prod.map (id : Bool→Bool) (clippedUnitBlocks lo n) ∘ (fun q=>(q.1 ^^ r q.2,q.2)) := by
    funext q
    exact Prod.ext (start_eq_fair_rebase q lo) rfl
  rw [e]
  exact hh

private theorem unit_tape_initial_bits_ae :
    ∀ᵐ q ∂unitTapeMeasure, ∀ k,bitP (q.2 k) 0=false := by
  have e : ∀ᵐ z ∂infiniteUnitBlocks,∀ k,bitP (z k) 0=false := by
    apply ae_all_iff.mpr
    intro k
    let f (z : ℤ→PathP) := z k
    have mf : Measurable f := measurable_pi_apply k
    have he : ∀ᵐ y ∂infiniteUnitBlocks.map f,bitP y 0=false := by
      change ∀ᵐ y ∂(Measure.infinitePi (fun _ : ℤ=>unitFalseClock)).map (fun z=>z k),bitP y 0=false
      rw [Measure.infinitePi_map_eval]
      exact originalFixedSpinClock_initial_ae 1 1 false
    exact ae_of_ae_map (p:=fun y : PathP=>bitP y 0=false) mf.aemeasurable he
  exact (Measure.quasiMeasurePreserving_snd (μ:=fairRoot) (ν:=infiniteUnitBlocks)).ae e

/-- Deterministic finite clipping, at any integer lo and across zero.
The real query is never moved to a different block or a reset clock. -/
theorem finite_unit_read_matches_tape (q : Tape) (lo : ℤ) (n : ℕ)
    (h0 : ∀k,bitP (q.2 k) 0=false) {t : ℝ} (ht : t∈Icc (0:ℝ) n) :
    bitP (path q) ((lo:ℝ)+t) =
      finiteUnitRead n (start q lo) (clippedUnitBlocks lo n q.2) t := by
  induction n generalizing t with
  | zero =>
    have e : t=0 := le_antisymm (by simpa only [Nat.cast_zero] using ht.2) ht.1
    subst t
    simpa only [add_zero,finiteUnitRead] using path_bit_int q lo
  | succ n ih =>
    have hrest : (fun i : Fin n=>clippedUnitBlocks lo (n+1) q.2 i.castSucc) = clippedUnitBlocks lo n q.2 := rfl
    by_cases e : t≤(n:ℝ)
    · rw [finiteUnitRead,if_pos e,hrest]
      exact ih ⟨ht.1,e⟩
    · have hl : 0≤t-(n:ℝ) := sub_nonneg.mpr (lt_of_not_ge e).le
      have hu : t-(n:ℝ)≤1 := by
        have hn : (↑(n+1):ℝ)=(n:ℝ)+1 := by norm_num
        linarith only [ht.2,hn]
      let k : ℤ := lo+(n:ℤ)
      have hk : (k:ℝ)=(lo:ℝ)+(n:ℝ) := by simp [k,Int.cast_add]
      have et : ((k:ℝ)+(t-(n:ℝ)))=(lo:ℝ)+t := by rw [hk]; ring
      have eStart : start q k =
          finiteUnitRead n (start q lo) (clippedUnitBlocks lo n q.2) n := by
        rw [←path_bit_int q k,hk]
        exact ih ⟨Nat.cast_nonneg n,le_rfl⟩
      have hlast : clippedUnitBlocks lo (n+1) q.2 (Fin.last n)=q.2 k := rfl
      rw [←et,path_bit_xor q k ⟨hl,hu⟩ (h0 k),eStart,finiteUnitRead,if_neg e,hrest,hlast]

/-- The true whole-line path image agrees with the exact finite fair
physical clock on every finite clip covered by consecutive integer
blocks. The interval may include zero and may have zero as an endpoint. -/
theorem tape_finite_read_clock (lo : ℤ) (n : ℕ)
    {k : ℕ} (x : Fin k→ℝ) (u : Fin k→Bool) (hx : ∀i,x i∈Icc (0:ℝ) n) :
    unitTelegraphPrior (finitePhysicalClockReadings (fun i=>(lo:ℝ)+x i) u) =
      originalFairClockMeasure 1 n (finitePhysicalClockReadings x u) := by
  let E (b : Bool) : Set (Fin n→PathP) :=
    {z | ∀i,finiteUnitRead n b z (x i)=u i}
  let T : Set (Bool×(Fin n→PathP)) := {p | p.2∈E p.1}
  let f (q : Tape) := (start q lo,clippedUnitBlocks lo n q.2)
  have eU : T=({false}×ˢ E false)∪({true}×ˢ E true) := by
    ext q
    rcases q with ⟨b,z⟩
    cases b <;> simp [T]
  have mE (b : Bool) : MeasurableSet (E b) := by
    have Eeq : E b = ⋂ i,{z : Fin n→PathP | finiteUnitRead n b z (x i)=u i} := by ext z; simp [E]
    rw [Eeq]
    exact MeasurableSet.iInter (fun i=>measurableSet_eq_fun (finite_unit_read_measurable n b (x i)) measurable_const)
  have mT : MeasurableSet T := by
    rw [eU]
    exact ((measurableSet_singleton _).prod (mE false)).union ((measurableSet_singleton _).prod (mE true))
  have fP : MeasurePreserving f unitTapeMeasure (fairRoot.prod (finiteUnitBlocks n)) :=
    clipped_unit_tape_product lo n
  have he : path ⁻¹' finitePhysicalClockReadings (fun i=>(lo:ℝ)+x i) u =ᵐ[unitTapeMeasure] f ⁻¹' T := by
    filter_upwards [unit_tape_initial_bits_ae] with q hq
    have e (i) := finite_unit_read_matches_tape q lo n hq (hx i)
    exact propext ⟨fun hh i=>(e i).symm.trans (hh i),fun hh i=>(e i).trans (hh i)⟩
  have hD : Disjoint ({false}×ˢ E false) ({true}×ˢ E true) := by
    refine Set.disjoint_left.mpr ?_
    intro p h₀ h₁
    have e₀ : p.1=false := h₀.1
    have e₁ : p.1=true := h₁.1
    exact Bool.false_ne_true (e₀.symm.trans e₁)
  rw [unitTelegraphPrior,Measure.map_apply path_meas (finitePhysicalClockReadings_measurable _ _),
    measure_congr he,←Measure.map_apply fP.measurable mT,fP.map_eq,eU,
    measure_union hD ((measurableSet_singleton _).prod (mE true)),Measure.prod_prod,Measure.prod_prod,
    fairRoot_singleton,fairRoot_singleton]
  change (2:ℝ≥0∞)⁻¹*finiteUnitBlocks n (E false)+(2:ℝ≥0∞)⁻¹*finiteUnitBlocks n (E true)=_
  rw [finite_unit_blocks_original_reads n false x u hx,finite_unit_blocks_original_reads n true x u hx]
  simp only [originalFairClockMeasure,Measure.smul_apply,Measure.add_apply,smul_eq_mul,mul_add]

end Marked.UnitGlue
#print axioms Marked.UnitGlue.clipped_unit_tape_product
#print axioms Marked.UnitGlue.finite_unit_read_matches_tape
#print axioms Marked.UnitGlue.tape_finite_read_clock
end
