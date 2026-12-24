import IUPrimeExtensionCompensatedReader

open Set Function MeasureTheory
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

def codeDifference {Ω : Type*} (p : Bits Ω × Bits Ω) : Bits Ω :=
  fun i => xor (p.1 i) (p.2 i)

theorem continuous_codeDifference {Ω : Type*} : Continuous (codeDifference (Ω:=Ω)) := by
  apply continuous_pi
  intro i
  change Continuous ((fun p : Bool × Bool => xor p.1 p.2) ∘
    fun p : Bits Ω × Bits Ω => (p.1 i,p.2 i))
  exact (continuous_of_discreteTopology : Continuous (fun p : Bool × Bool => xor p.1 p.2)).comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

@[simp] theorem codeDifference_support {Ω : Type*} (x y : Bits Ω) :
    bitsSupport (codeDifference (x,y)) = bitsDiff x y := by
  ext i
  change xor (x i) (y i) = true ↔ x i ≠ y i
  cases x i <;> cases y i <;> decide

namespace CompensatedReader

variable {E : Cantor → Cantor → Prop} (R : CompensatedReader E)

def coveredWitness (n : ℕ) :
    Set (Bits PrimeAddress × ((Fin n → Cantor) × (Fin n → Cantor))) :=
  {p | (∀ i,E (p.2.1 i) (p.2.2 i)) ∧
    ∀ z,p.1 z = true → ∃ i,R.read (p.2.1 i) z ≠ R.read (p.2.2 i) z}

theorem coveredWitness_borel (hE : MeasurableSet {p : Cantor × Cantor | E p.1 p.2})
    (n : ℕ) : MeasurableSet (R.coveredWitness n) := by
  let P := Bits PrimeAddress × ((Fin n → Cantor) × (Fin n → Cantor))
  have hL (i : Fin n) : Measurable (fun p : P => p.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hR (i : Fin n) : Measurable (fun p : P => p.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  have h₁ (i : Fin n) : Measurable (fun p : P => E (p.2.1 i) (p.2.2 i)) :=
    measurableSet_setOfPred.1 (hE.preimage ((hL i).prodMk (hR i)))
  have h₂ (z : PrimeAddress) : Measurable (fun p : P => p.1 z = true) :=
    ((measurable_pi_apply z).comp (measurable_fst : Measurable (Prod.fst : P → _))).eq_const true
  have h₃ (i : Fin n) (z : PrimeAddress) : Measurable (fun p : P =>
      R.read (p.2.1 i) z ≠ R.read (p.2.2 i) z) :=
    (((measurable_pi_apply z).comp (R.cont.measurable.comp (hL i))).eq
      ((measurable_pi_apply z).comp (R.cont.measurable.comp (hR i)))).not
  have h := (Measurable.forall h₁).and (Measurable.forall fun z =>
    (h₂ z).imp (Measurable.exists fun i => h₃ i z))
  exact h.setOf

theorem generated_analytic (hE : MeasurableSet {p : Cantor × Cantor | E p.1 p.2}) :
    AnalyticSet R.generated.codes := by
  let W (n : ℕ) := Prod.fst '' R.coveredWitness n
  have e : R.generated.codes = ⋃ n,W n := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n,u,v,he,h⟩
      exact ⟨n,(x,u,v),⟨he,h⟩,rfl⟩
    · rintro ⟨n,⟨z,u,v⟩,⟨he,h⟩,rfl⟩
      exact ⟨n,u,v,he,h⟩
  rw [e]
  exact AnalyticSet.iUnion (fun n => (R.coveredWitness_borel hE n).analyticSet_image measurable_fst)

theorem ideal_reduction (hE : MeasurableSet {p : Cantor × Cantor | E p.1 p.2}) :
    ∃ J : BitIdeal PrimeAddress, J.Borel ∧
      ∀ x y,J.Rel (R.read x) (R.read y) ↔ E x y := by
  let f : Cantor × Cantor → Bits PrimeAddress :=
    fun p => codeDifference (R.read p.1,R.read p.2)
  have hf : Continuous f := continuous_codeDifference.comp
    ((R.cont.comp continuous_fst).prodMk (R.cont.comp continuous_snd))
  let W := f '' {p : Cantor × Cantor | ¬ E p.1 p.2}
  have hW : AnalyticSet W := hE.compl.analyticSet_image hf.measurable
  have hd : Disjoint R.generated.codes W := by
    rw [disjoint_left]
    rintro w hw ⟨⟨x,y⟩,hn,rfl⟩
    apply hn
    apply R.mem_generated_related
    change bitsSupport (f (x,y)) ∈ R.generated.sets at hw
    simpa only [f,codeDifference_support] using hw
  obtain ⟨J,borel,inc,disj⟩ := analytic_ideal_borel_envelope R.generated
    (R.generated_analytic hE) hW hd
  refine ⟨J,borel,fun x y => ⟨?_,?_⟩⟩
  · intro h
    by_contra hn
    have hfJ : f (x,y) ∈ J.codes := by
      change bitsSupport (f (x,y)) ∈ J.sets
      change bitsDiff (R.read x) (R.read y) ∈ J.sets at h
      simpa only [f,codeDifference_support] using h
    exact (disjoint_left.mp disj) hfJ ⟨(x,y),hn,rfl⟩
  · intro h
    exact inc (R.related_mem_generated h)

end CompensatedReader
end InvariantsUniversality.PrimeExtension
