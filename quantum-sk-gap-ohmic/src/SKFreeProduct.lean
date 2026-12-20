module
public import SKFreePins
public import Mathlib.MeasureTheory.Constructions.Cylinders

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

def freePair (m n : ℕ) (Γ β : ℝ) :=
  (freeLoops m Γ β).prod (freeLoops n Γ β)

theorem pair_prob (hg : 0 ≤ Γ) (hb : 0 < β) (m n : ℕ) :
    IsProbabilityMeasure (freePair m n Γ β) := by
  have := free_prob hg hb m
  have := free_prob hg hb n
  unfold freePair
  infer_instance

theorem free_pin_law (hg : 0 ≤ Γ) (hb : 0 < β) (x : Rail (m+n)) (S : Finset ℝ) :
    (freeLoops (m+n) Γ β).real (pinEvent β x S) =
    (freePair m n Γ β).real {p | ∀ t ∈ S, stitch β p t = x t} := by
  let a := fun t => ((tensorSite m n).symm (x t)).1
  let b := fun t => ((tensorSite m n).symm (x t)).2
  have := free_prob hg hb n
  have e : {p : History m × History n | ∀ t ∈ S, stitch β p t = x t} =
      pinEvent β a S ×ˢ pinEvent β b S := by
    ext p
    simp only [mem_ofPred_eq,stitch,← Equiv.eq_symm_apply,Prod.ext_iff,mem_prod,pinEvent,a,b]
    grind
  rw [e,freePair,measureReal_prod_prod]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,pins_trace hg hb,pins_trace hg hb,pins_trace hg hb,
    factors_trace (pins_split (m:=m) (n:=n) β Γ 0 x _),pow_add,Complex.ofReal_mul,
    div_mul_div_comm]

theorem rail_ext {μ ν : Measure (Rail n)} [IsFiniteMeasure μ]
    (h : ∀ (S : Finset ℝ) (x : Rail n), μ {p | ∀ t ∈ S, p t = x t} =
      ν {p | ∀ t ∈ S, p t = x t}) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : ℝ => Cube n)
    (fun _ => Set.univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (by ext; exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨0,trivial⟩⟩) (fun _ => univ_mem_measurableCylinders _) (fun _ => measure_ne_top _ _) ?_
  intro s hs
  obtain ⟨S,T,hT,rfl⟩ := (mem_measurableCylinders s).mp hs
  have e : μ.map S.restrict = ν.map S.restrict := by
    apply Measure.ext_of_singleton
    intro x
    let y : Rail n := fun t => if ht : t ∈ S then x ⟨t,ht⟩ else fun _ => false
    have r : (S.restrict : Rail n → _) ⁻¹' {x} = {p : Rail n | ∀ t ∈ S, p t = y t} := by
      ext p
      change S.restrict p = x ↔ ∀ t ∈ S, p t = y t
      constructor
      · intro e t ht
        simpa [y,ht,Finset.restrict] using congrFun e ⟨t,ht⟩
      · intro e
        funext t
        simpa [y,Finset.restrict] using e t t.property
    rw [Measure.map_apply S.measurable_restrict (measurableSet_singleton _),
      Measure.map_apply S.measurable_restrict (measurableSet_singleton _),r,h]
  rw [cylinder,← Measure.map_apply S.measurable_restrict hT,e,
    Measure.map_apply S.measurable_restrict hT]

theorem free_block_law (hg : 0 ≤ Γ) (hb : 0 < β) (m n : ℕ) :
    (freeLoops (m+n) Γ β).map (rail β) = (freePair m n Γ β).map (stitch β) := by
  have := free_prob hg hb (m+n)
  have := pair_prob hg hb m n
  apply rail_ext
  intro S x
  have r : {p : Rail (m+n) | ∀ t ∈ S, p t = x t} = (S.restrict : Rail (m+n) → _) ⁻¹' {S.restrict x} := by
    ext p
    change (∀ t ∈ S, p t = x t) ↔ S.restrict p = S.restrict x
    exact ⟨fun h => funext fun i => h _ i.property,fun h i hi => congrFun h ⟨i,hi⟩⟩
  have v : MeasurableSet {p : Rail (m+n) | ∀ t ∈ S, p t = x t} :=
    r.symm ▸ S.measurable_restrict (measurableSet_singleton (S.restrict x))
  rw [Measure.map_apply (rail_m β) v,Measure.map_apply (stitch_m β) v]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (free_pin_law hg hb x S)

-- REPORTS
end SK
end
end
#check SK.pair_prob
#print axioms SK.pair_prob
#check SK.free_pin_law
#print axioms SK.free_pin_law
#check SK.rail_ext
#print axioms SK.rail_ext
#check SK.free_block_law
#print axioms SK.free_block_law
