module
public import LevelDivisionBorelFiniteSumExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Function Set MeasureTheory
open LevelDivision LevelDivision.Code
noncomputable section

section Filter
variable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X]

theorem rawDigitEval_measurable_exact :
    Measurable (fun q : (X →₀ ℕ) × X => q.1 q.2) := by
  have h : Measurable (fun q : (X →₀ ℕ) × X =>
    pack ((canonicalCode q.1 : Canonical X ℕ).val) q.2) :=
    pack_eval_measurable.comp
      (((measurable_subtype_coe.comp canonicalCode_measurable).comp measurable_fst).prodMk measurable_snd)
  simp only [pack_canonicalCode] at h
  exact h

def maskedRawDigits (M : X →₀ ℕ) (r : Raw X ℕ) : Raw X ℕ :=
  (r.1,fun i => ((r.2 i).1, if M (r.2 i).1 = 0 then 0 else (r.2 i).2))

theorem maskedRawDigits_measurable :
    Measurable (fun q : (X →₀ ℕ) × Raw X ℕ => maskedRawDigits q.1 q.2) := by
  apply measurable_snd.fst.prodMk
  apply Measurable.of_eval
  intro n
  let get (q : (X →₀ ℕ) × Raw X ℕ) := q.2.2 n
  have hget : Measurable get := (rawEntry_measurable n).comp measurable_snd
  let f (q : (X →₀ ℕ) × Raw X ℕ) := q.1 (get q).1
  have hf : Measurable f := rawDigitEval_measurable_exact.comp (measurable_fst.prodMk hget.fst)
  exact hget.fst.prodMk (Measurable.ite (measurableSet_eq_fun hf measurable_const) measurable_const hget.snd)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem maskedRawDigits_pack (M : X →₀ ℕ) {q : Raw X ℕ} (hq : Valid q) :
    pack (maskedRawDigits M q) = (pack q).filter (fun i => M i ≠ 0) := by
  ext i
  by_cases hi : ∃ j : Fin q.1, (q.2 j).1 = i
  · obtain ⟨j,rfl⟩ := hi
    rw [Finsupp.filter_apply,pack_eval_visible hq,pack_apply]
    change (∑ k : Fin q.1, if (q.2 k).1 = (q.2 j).1 then
      (if M (q.2 k).1 = 0 then 0 else (q.2 k).2) else 0) =
        if M (q.2 j).1 ≠ 0 then (q.2 j).2 else 0
    rw [Finset.sum_eq_single j]
    · by_cases h : M (q.2 j).1 = 0 <;> simp [h]
    · intro k _ hk
      exact ite_eq_right (fun e => hk (hq.1.injective e))
    · simp
  · rw [Finsupp.filter_apply,pack_eval_not_visible hi]
    simp only [ite_self]
    exact pack_eval_not_visible hi

theorem digitMask_measurable (hX : MeasurableSet {p : X×X | p.1<p.2}) :
    Measurable (fun q : (X →₀ ℕ) × (X →₀ ℕ) => q.2.filter (fun i => q.1 i ≠ 0)) := by
  have hm := (pack_measurable hX).comp (maskedRawDigits_measurable.comp
    (measurable_fst.prodMk
      ((measurable_subtype_coe.comp canonicalCode_measurable).comp
        (measurable_snd : Measurable (Prod.snd : (X →₀ ℕ) × (X →₀ ℕ) → X →₀ ℕ)))))
  have he (q : (X →₀ ℕ) × (X →₀ ℕ)) : pack (maskedRawDigits q.1 (canonicalCode q.2).val) =
      q.2.filter (fun i => q.1 i ≠ 0) := by
    rw [maskedRawDigits_pack q.1 (canonicalCode q.2).property,pack_canonicalCode]
  simp only [Function.comp_def,he] at hm
  exact hm

omit [StandardBorelSpace X] in
theorem digitSupportBound_measurable (o : X → ℕ) (ho : Measurable o) (n : ℕ) :
    MeasurableSet {f : X →₀ ℕ | f.support.sup o ≤ n} := by
  let test : Set (Raw X ℕ) := {r | ∀ j : ℕ, j<r.1 → o (r.2 j).1 ≤ n}
  have ht : MeasurableSet test := measurable_forall _ (fun j => measurable_imp
    (measurable_fst (MeasurableSet.of_discrete : MeasurableSet {m : ℕ | j<m}))
    ((ho.comp (rawEntry_measurable j).fst) (MeasurableSet.of_discrete : MeasurableSet {m : ℕ | m≤n})))
  have eq : {f : X →₀ ℕ | f.support.sup o ≤ n} =
      (fun x => (canonicalCode x : Canonical X ℕ).val) ⁻¹' test := by
    ext f
    let r : Canonical X ℕ := canonicalCode f
    have he : pack r.val = f := pack_canonicalCode f
    constructor
    · intro hf j hj
      change j < r.val.1 at hj
      change o (r.val.2 j).1 ≤ n
      apply (Finset.le_sup (f := o) ?_).trans hf
      apply Finsupp.mem_support_iff.mpr
      rw [← he,pack_eval_visible (i := ⟨j,hj⟩) r.property]
      exact r.property.2.1 ⟨j,hj⟩
    · intro hr
      change ∀ j : ℕ, j<r.val.1 → o (r.val.2 j).1 ≤ n at hr
      change f.support.sup o ≤ n
      apply Finset.sup_le
      intro x hx
      have hv : ∃ j : Fin r.val.1, (r.val.2 j).1 = x := by
        by_contra h
        apply Finsupp.mem_support_iff.mp hx
        rw [← he,pack_eval_not_visible h]
      obtain ⟨j,rfl⟩ := hv
      exact hr j j.isLt
  rw [eq]
  exact (measurable_subtype_coe.comp canonicalCode_measurable) ht

omit [StandardBorelSpace X] in
theorem digitSupportSup_measurable (o : X → ℕ) (ho : Measurable o) :
    Measurable (fun f : X →₀ ℕ => f.support.sup o) := by
  refine measurable_to_countable' (fun n => ?_)
  cases n with
  | zero =>
    have he : (fun f : X →₀ ℕ => f.support.sup o) ⁻¹' {0} =
        {f | f.support.sup o ≤ 0} := by ext f; simp
    rw [he]
    exact digitSupportBound_measurable o ho 0
  | succ n =>
    have he : (fun f : X →₀ ℕ => f.support.sup o) ⁻¹' {n+1} =
        {f | f.support.sup o ≤ n+1} \ {f | f.support.sup o ≤ n} := by
      ext f
      change f.support.sup o = n+1 ↔ f.support.sup o ≤ n+1 ∧ ¬ f.support.sup o ≤ n
      omega
    rw [he]
    exact (digitSupportBound_measurable o ho (n+1)).diff (digitSupportBound_measurable o ho n)

end Filter

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.digitMask_measurable
#print axioms InvariantsUniversality.BorelTensors.digitSupportSup_measurable
