module
public import KunenBorelRankCoreExact

@[expose] public section
universe u
namespace InvariantsUniversality.KunenBorel
open scoped Classical Ordinal
open InvariantsUniversality.LevelDivision.Code
noncomputable section

variable {Z : Type u} [MeasurableSpace Z] (g : ℕ → Set Z)

def Eval (u : Code → Set Z) : Prop :=
  MeasurableSet {q : Code × Z | q.2 ∈ u q.1}

theorem eval_preimage_tail (v : Code → Set Z) (hv : Eval v) :
    MeasurableSet {q : Code × Z | q.2 ∈ v (tail q.1)} :=
  ((tail_measurable.comp measurable_fst).prodMk measurable_snd) hv

theorem eval_preimage_rows (v : Code → Set Z) (hv : Eval v) (n : ℕ) :
    MeasurableSet {q : Code × Z | q.2 ∈ v (rows q.1 n)} :=
  (((rows_measurable n).comp measurable_fst).prodMk measurable_snd) hv

theorem keyMeasurable {A : Type*} [MeasurableSpace A] (f : A → ℕ) (hf : Measurable f) (n : ℕ) :
    MeasurableSet {q | f q = n} := by
  change MeasurableSet (f ⁻¹' {n})
  exact hf (measurableSet_singleton n)

theorem eval_rankBody (hg : ∀ n, MeasurableSet (g n)) (a : Rank) (prev : Prior a → Code → Set Z)
    (hprev : ∀ b, Eval (prev b)) : Eval (rankBody g a prev) := by
  let U (q : Code × Z) := q.2 ∈ g (q.1 1)
  let V (q : Code × Z) := ∃ b : Prior a, pullTags a b = q.1 1 ∧ q.2 ∉ prev b (tail (tail q.1))
  let W (q : Code × Z) := ∃ (n : ℕ) (b : Prior a),
    pullTags a b = rows (tail q.1) n 0 ∧ q.2 ∈ prev b (tail (rows (tail q.1) n))
  have hU : MeasurableSet {q | U q} := by
    have h : MeasurableSet {q : Code × Z | ∃ n, q.1 1 = n ∧ q.2 ∈ g n} :=
      measurable_exists _ (fun n => (keyMeasurable _ ((measurable_pi_apply 1).comp measurable_fst) n).inter
        (measurable_snd (hg n)))
    exact h.congr (Set.ext (fun q => ⟨fun ⟨_,rfl,h⟩ => h, fun h => ⟨q.1 1,rfl,h⟩⟩))
  have hV : MeasurableSet {q | V q} := by
    apply measurable_exists
    intro b
    have hm (j : ℕ) : MeasurableSet {q : Code × Z | j = q.1 1} := by
      simp only [eq_comm (a:=j)]
      exact keyMeasurable _ ((measurable_pi_apply 1).comp measurable_fst) j
    exact (hm (pullTags a b)).inter
      (eval_preimage_tail (fun c => prev b (tail c)) (eval_preimage_tail _ (hprev b))).compl
  have hW : MeasurableSet {q | W q} := by
    apply measurable_exists
    intro n
    apply measurable_exists
    intro b
    have hm : MeasurableSet {q : Code × Z | pullTags a b = rows (tail q.1) n 0} := by
      simp only [eq_comm (a:=pullTags a b)]
      exact keyMeasurable _ ((measurable_pi_apply 0).comp ((rows_measurable n).comp
        (tail_measurable.comp measurable_fst))) _
    exact hm.inter (eval_preimage_tail (fun c => prev b (tail (rows c n)))
      (eval_preimage_rows (fun c => prev b (tail c)) (eval_preimage_tail _ (hprev b)) n))
  have he (n : ℕ) : MeasurableSet {q : Code × Z | q.1 0 = n} :=
    keyMeasurable _ ((measurable_pi_apply 0).comp measurable_fst) n
  change MeasurableSet {q : Code × Z | q.2 ∈ rankBody g a prev q.1}
  apply (((he 0).inter hU).union (((he 1).inter hV).union ((he 2).inter hW))).congr
  ext q
  by_cases h0 : q.1 0=0
  · simp [rankBody,h0,U]
  by_cases h1 : q.1 0=1
  · simp [rankBody,h1,V,Set.mem_iUnion,apply_ite (fun t : Set Z => q.2 ∈ t)]
  by_cases h2 : q.1 0=2
  · simp [rankBody,h2,W,Set.mem_iUnion,apply_ite (fun t : Set Z => q.2 ∈ t)]
  · simp [rankBody,h0,h1,h2]

theorem rankDecode_eval (hg : ∀ n, MeasurableSet (g n)) (a : Rank) :
    Eval (rankDecode g a) := by
  induction a using (InvImage.wf Subtype.val Ordinal.lt_wf).induction with
  | h a ih =>
    rw [rankDecode_eq]
    exact eval_rankBody g hg a _ (fun b => ih b.val b.property)

end
end InvariantsUniversality.KunenBorel
#print axioms InvariantsUniversality.KunenBorel.rankDecode_eval
