module

public import ChartParameters
public import LNEnumerate

@[expose] public section

open Set Function Filter MeasureTheory

namespace InvariantsUniversality.ChartTable

open CubeTrace

theorem compare_iff_reanchor {X : ℕ → Type*} {F : ∀ i, X i → X i → Prop}
    {e : ∀ i, ℕ → X i → X i} {n : ℕ} {a b : Table (n := n) e}
    (hab : ∀ i : Fin n, F i.val (a.val.1 i) (b.val.1 i))
    (r : Indices n → Indices n) (hr : ∀ t, decode e a.val.1 t = decode e b.val.1 (r t)) :
    compare F e a b ↔ ∀ k t, a.val.2 k t = b.val.2 k (r t) := by
  constructor
  · intro h k t
    exact h.2 k t (r t) (hr t)
  · intro h
    refine ⟨hab,fun k s t hst => ?_⟩
    exact (h k s).trans (b.property k (r s) t ((hr s).symm.trans hst))

/-- The intrinsic table relation detects exactly the base comparison and
comeager label agreement on *one* common actual class chart. -/
theorem parameterized_table_classification
    {P : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {F : ∀ i, X i → X i → Prop} (hF : ∀ i, Equivalence (F i))
    (hcnt : ∀ i x, {y | F i x y}.Countable)
    {e : ∀ i, ℕ → X i → X i} (he : ∀ i x y, F i x y ↔ ∃ j, e i j x = y)
    (heB : ∀ i j, Measurable (e i j))
    (h : P → ∀ i, X i) (hh : Measurable h)
    (L : P × (∀ i, X i) → JPCube.Cantor) (hL : Measurable L) :
    ∃ T : ∀ n, P → Table (n := n) e, (∀ n, Measurable (T n)) ∧
      (∀ n p, (T n p).val.1 = fun i : Fin n => h p i.val) ∧
      ∀ p q, (∀ n, compare F e (T n p) (T n q)) ↔
        (∀ i, F i (h p i) (h q i)) ∧
          ∀ᶠ (z : ℕ → ℕ) in residual (ℕ → ℕ), L (p,evalRows e (h p) z) = L (q,evalRows e (h p) z) := by
  classical
  let lbl (p a : P) (z : ℕ → ℕ) := L (p,evalRows e (h a) z)
  have hLbl : ∀ p a, Measurable (lbl p a) := fun p a =>
    hL.comp (measurable_const.prodMk
      ((measurable_evalRows heB hh).comp measurable_prodMk_left))
  have hLbl' : Measurable (fun v : P × (ℕ → ℕ) => lbl v.1 v.1 v.2) :=
    hL.comp (measurable_fst.prodMk (measurable_evalRows heB hh))
  let raw (n : ℕ) (p : P) : Raw X n :=
    (fun i => h p i.val, fun k t => traceBit (lbl p p) k t)
  have hraw : ∀ n, Measurable (raw n) := by
    intro n
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hh
    · exact measurable_pi_iff.mpr fun k =>
        measurable_pi_iff.mpr fun t => measurable_traceBit hLbl' k t
  have hcross (p a b : P) (hab : ∀ i, F i (h a i) (h b i)) (k : ℕ) {n : ℕ}
      {s t : Indices n}
      (hm : decode e (raw n a).1 s = decode e (raw n b).1 t) :
      trace (lbl p a) k s ↔ trace (lbl p b) k t :=
    trace_eq_of_matching_prefix hF hcnt he (fun i => (hF i).refl _) hab
      (hL.comp measurable_prodMk_left) k hm
  have bitEq (p a b : P) (hab : ∀ i, F i (h a i) (h b i)) (k : ℕ) {n : ℕ} {s t : Indices n}
      (hm : decode e (raw n a).1 s = decode e (raw n b).1 t) :
      traceBit (lbl p a) k s = traceBit (lbl p b) k t := by
    have h := hcross p a b hab k hm
    unfold traceBit
    by_cases hs : trace (lbl p a) k s
    · simp [hs,h.mp hs]
    · have ht : ¬ trace (lbl p b) k t := fun j => hs (h.mpr j)
      simp [hs,ht]
  let T (n : ℕ) (p : P) : Table (n := n) e :=
    ⟨raw n p,fun k s t hst => bitEq p p p (fun i => (hF i).refl _) k hst⟩
  refine ⟨T,fun n => (hraw n).subtype_mk,fun _ _ => rfl, ?_⟩
  intro p q
  constructor
  · intro hc
    have hpq i : F i (h p i) (h q i) := (hc (i+1)).1 ⟨i,Nat.lt_succ_self _⟩
    refine ⟨hpq,(trace_iff_residual_eq (hLbl p p) (hLbl q p)).mp ?_⟩
    intro n k s
    have hh' (i : Fin n) : F i.val ((raw n p).1 i) ((raw n q).1 i) := hpq i.val
    obtain ⟨t,hst⟩ := exists_decode_eq hF he hh' s
    have hTable : traceBit (lbl p p) k s = traceBit (lbl q q) k t := (hc n).2 k s t hst
    have hRecode := bitEq q p q hpq k hst
    rw [← traceBit_true, ← traceBit_true, hTable, hRecode]
  · rintro ⟨hpq,hLblEq⟩ n
    refine ⟨fun i => hpq i.val, ?_⟩
    intro k s t hst
    have hsame := (trace_iff_residual_eq (hLbl p p) (hLbl q p)).mpr hLblEq n k s
    have hbit : traceBit (lbl p p) k s = traceBit (lbl q p) k s := by
      rw [← traceBit_true, ← traceBit_true] at hsame
      revert hsame
      generalize traceBit (lbl p p) k s = a
      generalize traceBit (lbl q p) k s = b
      cases a <;> cases b <;> simp
    exact hbit.trans (bitEq q p q hpq k hst)

/-- With a given jointly Borel anchored classifier, a Borel source reduces to
a product of countable Borel equivalence relations on finite coherent tables.
The theorem obtains the class charts from Lusin–Novikov; no global smoothness
criterion (HKL) is assumed as a formalized result. -/
theorem exists_countable_borel_table_reduction
    {P : Type*} [MeasurableSpace P] [StandardBorelSpace P] (E : P → P → Prop)
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (F : ∀ i, X i → X i → Prop) (hF : ∀ i, Equivalence (F i))
    (hFB : ∀ i, MeasurableSet {p : X i × X i | F i p.1 p.2})
    (hcnt : ∀ i x, {y | F i x y}.Countable)
    (h : P → ∀ i, X i) (hh : Measurable h)
    (hHom : ∀ p q, E p q → ∀ i, F i (h p i) (h q i))
    (L : P × (∀ i, X i) → JPCube.Cantor) (hL : Measurable L)
    (hsep : ∀ p q, (∀ i, F i (h p i) (h q i)) →
      ∀ x : ∀ i, X i, (∀ i, F i (h p i) (x i)) → (L (p,x) = L (q,x) ↔ E p q)) :
    ∃ e : ∀ i, ℕ → X i → X i,
      (∀ i j, Measurable (e i j)) ∧ (∀ i x y, F i x y ↔ ∃ j, e i j x = y) ∧
      ∃ T : ∀ n, P → Table (n := n) e,
        (∀ n, StandardBorelSpace (Table (n := n) e)) ∧ (∀ n, Measurable (T n)) ∧
        (∀ n, Equivalence (compare (n := n) F e)) ∧
        (∀ n, MeasurableSet {a : Table (n := n) e × Table (n := n) e | compare F e a.1 a.2}) ∧
        (∀ n (a : Table (n := n) e), {b | compare F e a b}.Countable) ∧
        (∀ n p, (T n p).val.1 = fun i : Fin n => h p i.val) ∧
        ∀ p q, E p q ↔ ∀ n, compare F e (T n p) (T n q) := by
  have hports (i : ℕ) := LusinNovikov.exists_borel_class_enumerator_and_reanchor
    (F i) (hF i) (hFB i) (hcnt i)
  choose e r heB he hr hreq using hports
  obtain ⟨T,hTB,hprefix,hTC⟩ := parameterized_table_classification hF hcnt he heB h hh L hL
  refine ⟨e,heB,he,T,standardBorel_table heB,hTB,compare_equivalence hF he,
    fun n => measurableSet_compare heB n hFB,fun _ a => countable_compare_class hF he hcnt a,
    hprefix,fun p q => ?_⟩
  rw [hTC p q]
  have hvalid (z : ℕ → ℕ) (i : ℕ) : F i (h p i) (evalRows e (h p) z i) :=
    (he _ _ _).mpr ⟨z i,rfl⟩
  constructor
  · intro hE
    have hpq := hHom p q hE
    exact ⟨hpq,Eventually.of_forall fun z => (hsep p q hpq _ (hvalid z)).mpr hE⟩
  · rintro ⟨hpq,h⟩
    obtain ⟨z,hz⟩ := (dense_of_mem_residual h).nonempty
    exact (hsep p q hpq _ (hvalid z)).mp hz

end InvariantsUniversality.ChartTable

end

