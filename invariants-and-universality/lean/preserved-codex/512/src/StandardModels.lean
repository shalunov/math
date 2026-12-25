import NaturalModels
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Usual standard Borel coding of models on ℕ for `ind:thm:class`
and `ind:test`. No topology on an ambient model is required. -/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace IU.Ch5

variable {L : Language.{0,0}}

/-- One evaluation table for each function and relation symbol. -/
abbrev Tables (L : Language.{0,0}) :=
  (∀ i : Σ n, L.Functions n, (Fin i.1 → ℕ) → ℕ) ×
  (∀ i : Σ n, L.Relations n, (Fin i.1 → ℕ) → Prop)

@[instance_reducible] def readTables (t : Tables L) : L.Structure ℕ :=
  ⟨fun {n} g => t.1 ⟨n,g⟩,fun {n} r => t.2 ⟨n,r⟩⟩

def NatModel.tables {T : L.Theory} (a : NatModel T) : Tables L :=
  ⟨fun i => a.str.funMap i.2,fun i => a.str.RelMap i.2⟩

private theorem term_meas {α : Type} (v : α → ℕ) (t : L.Term α) :
    Measurable (fun d : Tables L => @Term.realize L ℕ (readTables d) α v t) := by
  induction t with
  | var i => exact measurable_const
  | @func k g ts ih =>
    have app : Measurable (fun p : Tables L × (Fin k → ℕ) => p.1.1 ⟨k,g⟩ p.2) :=
      measurable_from_prod_countable_left fun x =>
        (measurable_pi_apply x).comp ((measurable_pi_apply (⟨k,g⟩ : Σ n, L.Functions n)).comp measurable_fst)
    exact app.comp (measurable_id.prodMk (Measurable.of_eval ih))

private theorem formula_meas {α : Type} {n : ℕ} (φ : L.BoundedFormula α n)
    (v : α → ℕ) (w : Fin n → ℕ) :
    Measurable (fun d : Tables L => @BoundedFormula.Realize L ℕ (readTables d) α n φ v w) := by
  induction φ with
  | falsum => exact measurable_const
  | equal s t => exact (term_meas (Sum.elim v w) s).eq (term_meas (Sum.elim v w) t)
  | @rel m k r ts =>
    have app : Measurable (fun p : Tables L × (Fin k → ℕ) => p.1.2 ⟨k,r⟩ p.2) :=
      measurable_from_prod_countable_left fun x =>
        (measurable_pi_apply x).comp ((measurable_pi_apply (⟨k,r⟩ : Σ n, L.Relations n)).comp measurable_snd)
    exact app.comp (measurable_id.prodMk (Measurable.of_eval fun i =>
      term_meas (Sum.elim v w) (ts i)))
  | imp φ ψ ih jh => exact (ih w).imp (jh w)
  | all φ ih => exact Measurable.forall fun x => ih (Fin.snoc w x)

variable (T : L.Theory)

/-- Membership in the class of models is a countable family of Borel tests. -/
def modelTables := {d : Tables L | @Theory.Model L ℕ (readTables d) T}

theorem measurable_modelTables [Countable L.Symbols] : MeasurableSet (modelTables T) := by
  have h : Measurable (fun d : Tables L => ∀ φ : T,
      @Sentence.Realize L ℕ (readTables d) φ.val) :=
    Measurable.forall fun φ => by
      convert formula_meas φ.val default default using 1
      funext d
      unfold Sentence.Realize Formula.Realize
      congr 1 <;> exact Subsingleton.elim _ _
  convert h.setOf using 1
  ext d
  let := readTables d
  exact T.model_iff.trans (by simp)

theorem measurable_tables : Measurable (NatModel.tables (T := T)) := by
  apply Measurable.prodMk
  · refine Measurable.of_eval fun ⟨k,g⟩ => Measurable.of_eval fun x =>
      measurable_to_countable' fun y => ?_
    convert (measurable_truth T _ (Formula.graph g) (Fin.cons y x)).setOf using 1
    ext a
    let := a.str
    exact Formula.realize_graph.symm
  · refine Measurable.of_eval fun ⟨k,r⟩ => Measurable.of_eval fun x => ?_
    exact measurable_truth T k (r.formula Term.var) x

/-- The two presentations are measurably equivalent, including when
there are no models of T with domain ℕ. -/
def tablesEquiv : NatModel T ≃ᵐ modelTables T where
  toFun a := ⟨a.tables,a.models⟩
  invFun d := ⟨readTables d.val,d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_tables T).subtype_mk
  measurable_invFun := measurable_models fun _ φ x => by
    convert (formula_meas φ x default).comp
      (measurable_subtype_coe (p := fun d => d ∈ modelTables T)) using 1
    funext d
    change @Formula.Realize L ℕ (readTables d.val) _ φ x = _
    unfold Formula.Realize
    simp only [Function.comp_apply]
    congr 1
    exact Subsingleton.elim _ _

theorem table_sigma :
    MeasurableSpace.comap (NatModel.tables (T := T)) inferInstance =
      (inferInstance : MeasurableSpace (NatModel T)) := by
  have h := (tablesEquiv T).measurableEmbedding.comap_eq
  change MeasurableSpace.comap _ (MeasurableSpace.comap Subtype.val _) = _ at h
  rw [MeasurableSpace.comap_comp] at h
  exact h

theorem standardModels [Countable L.Symbols] : StandardBorelSpace (NatModel T) := by
  have : Countable (Σ n, L.Relations n) :=
    (show Function.Injective (Sum.inr : (Σ n,L.Relations n) → L.Symbols)
      from Sum.inr_injective).countable
  have : StandardBorelSpace (modelTables T) := (measurable_modelTables T).standardBorel
  obtain ⟨τ₀,hb,hp⟩ := this.polish
  let e := tablesEquiv T
  let τ := TopologicalSpace.induced e τ₀
  exact ⟨τ,e.measurableEmbedding.borelSpace ⟨rfl⟩,e.toEquiv.polishSpace_induced⟩

end IU.Ch5

#print axioms IU.Ch5.table_sigma
#print axioms IU.Ch5.standardModels
