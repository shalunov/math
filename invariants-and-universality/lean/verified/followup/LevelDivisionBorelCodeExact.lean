module
public import LevelDivisionSortedCodeExact
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
universe u v w

namespace InvariantsUniversality.LevelDivision.Code
open scoped BigOperators Classical
noncomputable section

theorem measurable_forall {P I : Type*} [MeasurableSpace P] [Countable I]
    (f : I → P → Prop) (h : ∀ i, MeasurableSet {p | f i p}) :
    MeasurableSet {p | ∀ i, f i p} := by
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter h

theorem measurable_exists {P I : Type*} [MeasurableSpace P] [Countable I]
    (f : I → P → Prop) (h : ∀ i, MeasurableSet {p | f i p}) :
    MeasurableSet {p | ∃ i, f i p} := by
  simpa only [Set.ofPred_exists] using MeasurableSet.iUnion h

theorem measurable_imp {P : Type*} [MeasurableSpace P] {f g : P → Prop}
    (hf : MeasurableSet {p | f p}) (hg : MeasurableSet {p | g p}) :
    MeasurableSet {p | f p → g p} := by
  simpa only [Set.compl_ofPred, Set.ofPred_or, imp_iff_not_or] using hf.compl.union hg

theorem measurable_countable_cases {P I Y : Type*} [MeasurableSpace P] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] [MeasurableSpace Y]
    (j : P → I) (hj : Measurable j) (f : I → P → Y) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (j x) x) := by
  intro s hs
  have he : (fun x => f (j x) x) ⁻¹' s = ⋃ i, j ⁻¹' {i} ∩ f i ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨j x, rfl, h⟩, fun ⟨i, hi, h⟩ => hi.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hj (measurableSet_singleton i)).inter (hf i hs))

theorem measurable_countable_finset_sum {P C I : Type*} [MeasurableSpace P] [MeasurableSpace C]
    [MeasurableSingletonClass C] [Countable C] [AddCommMonoid C] (s : Finset I)
    (f : I → P → C) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun p => ∑ i ∈ s, f i p) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (measurable_const : Measurable (fun _ : P => (0:C)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (measurable_of_countable (fun q : C × C => q.1 + q.2)).comp
      ((hf a (Finset.mem_insert_self _ _)).prodMk
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

theorem rawEntry_measurable {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] (i : ℕ) :
    Measurable (fun p : Raw X C => p.2 i) := (measurable_pi_apply i).comp measurable_snd

theorem valid_measurable {X C : Type*} [LinearOrder X] [Inhabited X] [Zero C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableEq X] [MeasurableEq C]
    (hX : MeasurableSet {q : X × X | q.1 < q.2}) :
    MeasurableSet {p : Raw X C | Valid p} := by
  have e : {p : Raw X C | Valid p} =
      {p | ∀ i j : ℕ, i < j ∧ j < p.1 → (p.2 i).1 < (p.2 j).1} ∩
      {p | ∀ i : ℕ, i < p.1 → (p.2 i).2 ≠ 0} ∩
      {p | ∀ i : ℕ, p.1 ≤ i → p.2 i = (default, 0)} := by
    ext p
    constructor
    · intro h
      change Valid p at h
      change ((∀ i j : ℕ, i < j ∧ j < p.1 → (p.2 i).1 < (p.2 j).1) ∧
        (∀ i : ℕ, i < p.1 → (p.2 i).2 ≠ 0)) ∧ (∀ i : ℕ, p.1 ≤ i → p.2 i = (default, 0))
      refine ⟨⟨?_, ?_⟩, h.2.2⟩
      · intro i j hij
        let a : Fin p.1 := ⟨i, hij.1.trans hij.2⟩
        let b : Fin p.1 := ⟨j,hij.2⟩
        have hab : a < b := hij.1
        exact h.1 hab
      · intro i hi
        let a : Fin p.1 := ⟨i,hi⟩
        exact h.2.1 a
    · intro h
      change ((∀ i j : ℕ, i < j ∧ j < p.1 → (p.2 i).1 < (p.2 j).1) ∧
        (∀ i : ℕ, i < p.1 → (p.2 i).2 ≠ 0)) ∧ (∀ i : ℕ, p.1 ≤ i → p.2 i = (default, 0)) at h
      rcases h with ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨fun i j h => h₁ i.val j.val ⟨h,j.isLt⟩, fun i => h₂ i.val i.isLt, h₃⟩
  rw [e]
  refine ((measurable_forall _ (fun i => measurable_forall _ (fun j => ?_))).inter
    (measurable_forall _ (fun i => ?_))).inter (measurable_forall _ (fun i => ?_))
  · apply measurable_imp
    · exact measurable_fst (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | i < j ∧ j < n})
    · exact ((rawEntry_measurable i).fst.prodMk (rawEntry_measurable j).fst) hX
  · apply measurable_imp
    · exact measurable_fst (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | i < n})
    · exact (measurableSet_eq_fun (rawEntry_measurable i).snd measurable_const).compl
  · apply measurable_imp
    · exact measurable_fst (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | n ≤ i})
    · have e : {p : Raw X C | p.2 i = (default, 0)} =
          {p : Raw X C | (p.2 i).1 = default} ∩ {p : Raw X C | (p.2 i).2 = 0} := by
        ext p; exact Prod.ext_iff
      rw [e]
      exact (measurableSet_eq_fun (rawEntry_measurable i).fst measurable_const).inter
        (measurableSet_eq_fun (rawEntry_measurable i).snd measurable_const)

scoped instance finsuppCodeMeasurable {X C : Type*} [LinearOrder X] [Inhabited X]
    [AddCommMonoid C] [MeasurableSpace X] [MeasurableSpace C] : MeasurableSpace (X →₀ C) :=
  MeasurableSpace.comap canonicalCode inferInstance

theorem canonicalCode_measurable {X C : Type*} [LinearOrder X] [Inhabited X]
    [AddCommMonoid C] [MeasurableSpace X] [MeasurableSpace C] :
    Measurable (canonicalCode : (X →₀ C) → Canonical X C) :=
  comap_measurable _

theorem pack_eval_measurable {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] [MeasurableEq X]
    [MeasurableSingletonClass C] [Countable C] [AddCommMonoid C] :
    Measurable (fun q : Raw X C × X => pack q.1 q.2) := by
  have h (n : ℕ) :
      Measurable (fun q : Raw X C × X =>
        ∑ i : Fin n, if (q.1.2 i.val).1 = q.2 then (q.1.2 i.val).2 else 0) := by
    refine measurable_countable_finset_sum _ _ (fun i _ => ?_)
    have hq := (rawEntry_measurable (X := X) (C := C) i.val).comp
      (measurable_fst : Measurable (Prod.fst : Raw X C × X → Raw X C))
    exact Measurable.piecewise (measurableSet_eq_fun hq.fst measurable_snd) hq.snd measurable_const
  convert measurable_countable_cases (fun q : Raw X C × X => q.1.1)
    measurable_fst.fst _ h using 1
  funext q
  exact pack_apply q.1 q.2

theorem pack_eq_iff_records {X C : Type*} [AddCommMonoid C] (p q : Raw X C) :
    pack p = pack q ↔
      (∀ i : ℕ, i < p.1 → pack p (p.2 i).1 = pack q (p.2 i).1) ∧
      (∀ i : ℕ, i < q.1 → pack p (q.2 i).1 = pack q (q.2 i).1) := by
  constructor
  · intro h
    rw [h]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨hp,hq⟩
    ext z
    by_cases a : ∃ i : Fin p.1, (p.2 i.val).1 = z
    · obtain ⟨i, rfl⟩ := a
      exact hp i.val i.isLt
    by_cases b : ∃ i : Fin q.1, (q.2 i.val).1 = z
    · obtain ⟨i, rfl⟩ := b
      exact hq i.val i.isLt
    exact (pack_eval_not_visible a).trans (pack_eval_not_visible b).symm

theorem pack_eq_measurable {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] [MeasurableEq X]
    [MeasurableEq C] [Countable C] [AddCommMonoid C] :
    MeasurableSet {w : Raw X C × Raw X C | pack w.1 = pack w.2} := by
  simp_rw [pack_eq_iff_records]
  change MeasurableSet ({w : Raw X C × Raw X C |
    ∀ i : ℕ, i < w.1.1 → pack w.1 (w.1.2 i).1 = pack w.2 (w.1.2 i).1} ∩
    {w : Raw X C × Raw X C |
    ∀ i : ℕ, i < w.2.1 → pack w.1 (w.2.2 i).1 = pack w.2 (w.2.2 i).1})
  refine (measurable_forall _ (fun i => ?_)).inter (measurable_forall _ (fun i => ?_))
  · apply measurable_imp
    · exact measurable_fst.fst (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | i < n})
    · let h := (rawEntry_measurable (X := X) (C := C) i).fst.comp
          (measurable_fst : Measurable (Prod.fst : Raw X C × Raw X C → Raw X C))
      exact measurableSet_eq_fun (pack_eval_measurable.comp (measurable_fst.prodMk h))
        (pack_eval_measurable.comp (measurable_snd.prodMk h))
  · apply measurable_imp
    · exact measurable_snd.fst (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | i < n})
    · let h := (rawEntry_measurable (X := X) (C := C) i).fst.comp
          (measurable_snd : Measurable (Prod.snd : Raw X C × Raw X C → Raw X C))
      exact measurableSet_eq_fun (pack_eval_measurable.comp (measurable_fst.prodMk h))
        (pack_eval_measurable.comp (measurable_snd.prodMk h))

theorem pack_measurable {X C : Type*} [LinearOrder X] [Inhabited X] [AddCommMonoid C]
    [MeasurableSpace X] [MeasurableSpace C] [StandardBorelSpace X] [StandardBorelSpace C] [Countable C]
    (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    Measurable (pack : Raw X C → X →₀ C) := by
  let : StandardBorelSpace (Canonical X C) := (valid_measurable hX).standardBorel
  let S : Set (Raw X C × Canonical X C) := {w | pack w.1 = pack w.2.val}
  have hS : MeasurableSet S := (measurable_fst.prodMk
    (measurable_subtype_coe.comp measurable_snd)) (pack_eq_measurable (X:=X) (C:=C))
  let : StandardBorelSpace S := hS.standardBorel
  let E (w : S) : Raw X C := w.val.1
  have e : Measurable E := measurable_fst.comp measurable_subtype_coe
  have eI : Function.Injective E := by
    intro p q h
    apply Subtype.ext
    exact Prod.ext h (canonical_pack_injective (p.property.symm.trans
      (by change p.val.1 = q.val.1 at h; rw [h]; exact q.property)))
  have hpoint (p : Raw X C) : (p, canonicalCode (pack p)) ∈ S :=
    (pack_canonicalCode (pack p)).symm
  let : Nonempty S := ⟨⟨(0, fun _ => (default,0)), canonicalCode 0⟩, by
    change pack (0, fun _ => (default,0)) = pack (canonicalCode (0 : X →₀ C)).val
    rw [pack_canonicalCode, pack]
    exact Finset.sum_empty⟩
  let B := e.measurableEmbedding eI
  apply measurable_comap_iff.mpr
  have hf := (measurable_snd.comp measurable_subtype_coe).comp B.measurable_invFun
  convert hf using 1
  funext p
  exact (congrArg (fun w : S => w.val.2) (B.leftInverse_invFun ⟨_, hpoint p⟩)).symm

end
end InvariantsUniversality.LevelDivision.Code
#print axioms InvariantsUniversality.LevelDivision.Code.pack_measurable
