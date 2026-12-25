import IU211Base
import TauKU
import IUBorelCategoryStock

open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

/- Full dummy coordinates allow every subset of rows to use the same filler law. -/
def exchange (S : Set ℕ) : (Ω × Ω) ≃ₜ (Ω × Ω) :=
  let e (z : Ω × Ω) := (mix S z.1 z.2, mix S z.2 z.1)
  have inv : Involutive e := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [e,mix,h]
  have c : Continuous e := (mix_cont S).prodMk ((mix_cont S).comp continuous_swap)
  ⟨⟨e,e,inv,inv⟩,c,c⟩

lemma mix_res (S : Set ℕ) {p : Ω → Prop} (h : ∀ᶠ x in residual Ω, p x) :
    ∀ᶠ x in residual Ω, ∀ᶠ y in residual Ω, p (mix S x y) :=
  TauCeti.curry_le_residual ((tendsto_residual_of_isOpenMap (mix_cont S)
    (isOpenMap_fst.comp (exchange S).isOpenMap)).eventually h)

lemma res_mix (S : Set ℕ) {p : Ω → Prop} (m : MeasurableSet {x | p x})
    (h : ∀ᶠ x in residual Ω, ∀ᶠ y in residual Ω, p (mix S x y)) :
    ∀ᶠ x in residual Ω, p x := by
  have he : Prod.fst ⁻¹' {x | p x} ∈ (residual (Ω × Ω)).map (exchange S) :=
    (((mix_cont S).measurable m).baireMeasurableSet.eventually_eventually_left_iff_mem_residual).mp h
  rw [Homeomorph.residual_map_eq] at he
  exact (TauCeti.eventually_eventually_left_of_mem_residual he).mono fun x hx => (dense_of_mem_residual (s := {y | (x,y) ∈ Prod.fst ⁻¹' {x | p x}}) hx).nonempty.choose_spec

lemma mix_mp (S : Set ℕ) : MeasurePreserving (fun z : Ω × Ω => mix S z.1 z.2) (μ.prod μ) μ := by
  let l (x : Ω) := mix S x default
  let r (x : Ω) := mix S default x
  let glue (z : Ω × Ω) := mix S z.1 z.2
  have ml : Measurable l := mix_meas S measurable_id measurable_const
  have mr : Measurable r := mix_meas S measurable_const measurable_id
  have mg : Measurable glue := (mix_cont S).measurable
  have ind : IndepFun l r μ := by
    refine independent (s := S) (t := Sᶜ) disjoint_compl_right ml mr ?_ ?_
    · intro x y h
      funext i
      by_cases hi : i ∈ S
      · simp [l,mix,hi,h _ hi]
      · simp [l,mix,hi]
    · intro x y h
      funext i
      by_cases hi : i ∈ S
      · simp [r,mix,hi]
      · simp [r,mix,hi,h i hi]
  have eq := congrArg (Measure.map glue) (ind.map_prod_eq_prod_map_map ml.aemeasurable mr.aemeasurable)
  rw [Measure.map_prod_map _ _ ml mr,Measure.map_map mg (ml.prodMk mr),
    Measure.map_map mg (ml.prodMap mr)] at eq
  have a : glue ∘ (fun x => (l x,r x)) = id := by
    funext x i
    by_cases hi : i ∈ S <;> simp [glue,l,r,mix,hi]
  have b : glue ∘ Prod.map l r = glue := by
    funext z i
    by_cases hi : i ∈ S <;> simp [glue,l,r,mix,hi]
  rw [a,b,Measure.map_id] at eq
  exact ⟨mg,eq.symm⟩

lemma mix_ae (S : Set ℕ) {p : Ω → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, p (mix S x y) :=
  Measure.ae_ae_of_ae_prod ((mix_mp S).quasiMeasurePreserving.ae h)

lemma ae_mix (S : Set ℕ) {p : Ω → Prop} (m : MeasurableSet {x | p x})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, p (mix S x y)) : ∀ᵐ x ∂μ, p x := by
  have q := mix_mp S
  exact (show ∀ᵐ x ∂(μ.prod μ).map (fun z => mix S z.1 z.2), p x from
    (ae_map_iff q.measurable.aemeasurable m).mpr
      ((Measure.ae_prod_iff_ae_ae (q.measurable m)).mpr h)) |>.filter_mono (by rw [q.map_eq])

end InvariantsUniversality.RowCore
