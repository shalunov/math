module
public import LevelDivisionBorelOperationsExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.LevelDivision
open scoped Code BigOperators Classical
open Code
noncomputable section

def rawAppend {X C : Type*} (p q : Raw X C) : Raw X C :=
  (p.1 + q.1, fun i => if i < p.1 then p.2 i else q.2 (i - p.1))

theorem rawAppend_pack {X C : Type*} [AddCommMonoid C] (p q : Raw X C) :
    pack (rawAppend p q) = pack p + pack q := by
  unfold pack
  change (∑ i : Fin (p.1 + q.1), Finsupp.single
    ((rawAppend p q).2 i.val).1 ((rawAppend p q).2 i.val).2) = _
  rw [Fin.sum_univ_add]
  have hl (i : Fin p.1) : (rawAppend p q).2 (Fin.castAdd q.1 i).val = p.2 i.val := by
    simp [rawAppend, i.isLt]
  have hr (i : Fin q.1) : (rawAppend p q).2 (Fin.natAdd p.1 i).val = q.2 i.val := by
    simp [rawAppend, Nat.not_lt.mpr (Nat.le_add_right p.1 i.val)]
  simp_rw [hl, hr]

theorem rawAppend_measurable {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] :
    Measurable (fun p : Raw X C × Raw X C => rawAppend p.1 p.2) := by
  refine ((measurable_of_countable (fun p : ℕ × ℕ => p.1 + p.2)).comp
    (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk (measurable_pi_iff.mpr (fun i => ?_))
  let h (n : ℕ) (p : Raw X C × Raw X C) := if i < n then p.1.2 i else p.2.2 (i-n)
  have hm (n : ℕ) : Measurable (h n) := by
    unfold h
    split
    · exact (rawEntry_measurable i).comp measurable_fst
    · exact (rawEntry_measurable (i-n)).comp measurable_snd
  exact measurable_countable_cases _ measurable_fst.fst h hm

theorem codedFinsupp_add_measurable {X C : Type*} [LinearOrder X] [Inhabited X] [AddCommMonoid C]
    [MeasurableSpace X] [MeasurableSpace C] [StandardBorelSpace X] [StandardBorelSpace C]
    [Countable C] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    Measurable (fun p : (X →₀ C) × (X →₀ C) => p.1 + p.2) := by
  let e (f : X →₀ C) : Raw X C := (canonicalCode f).val
  have h : Measurable e := measurable_subtype_coe.comp canonicalCode_measurable
  have ht := (pack_measurable hX).comp (rawAppend_measurable.comp
    ((h.comp measurable_fst).prodMk (h.comp measurable_snd)))
  convert ht using 1
  funext p
  change p.1 + p.2 = pack (rawAppend (canonicalCode p.1).val (canonicalCode p.2).val)
  rw [rawAppend_pack, pack_canonicalCode, pack_canonicalCode]

theorem codedFinsupp_zsmul_measurable {X C : Type*} [LinearOrder X] [Inhabited X] [AddCommGroup C]
    [MeasurableSpace X] [MeasurableSpace C] [StandardBorelSpace X] [StandardBorelSpace C]
    [Countable C] (hX : MeasurableSet {p : X × X | p.1 < p.2}) :
    Measurable (fun p : ℤ × (X →₀ C) => p.1 • p.2) := by
  let h (n : ℤ) (p : ℤ × (X →₀ C)) := Finsupp.mapRange (fun a : C => n • a) (smul_zero n) p.2
  have hm (n : ℤ) : Measurable (h n) :=
    (finsupp_mapRange_measurable hX _ _ (measurable_of_countable _)).comp measurable_snd
  exact measurable_countable_cases (fun p : ℤ × (X →₀ C) => p.1) measurable_fst h hm

theorem measurable_coded_sum {P X C I : Type*} [MeasurableSpace P]
    [LinearOrder X] [Inhabited X] [AddCommMonoid C]
    [MeasurableSpace X] [MeasurableSpace C] [StandardBorelSpace X] [StandardBorelSpace C] [Countable C]
    (hX : MeasurableSet {p : X × X | p.1 < p.2}) (s : Finset I)
    (f : I → P → X →₀ C) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun p => ∑ i ∈ s, f i p) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (measurable_const : Measurable (fun _ : P => (0 : X →₀ C)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (codedFinsupp_add_measurable hX).comp
      ((hf a (Finset.mem_insert_self _ _)).prodMk (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

theorem measurable_countable_finset_prod {P C I : Type*} [MeasurableSpace P] [MeasurableSpace C]
    [MeasurableSingletonClass C] [Countable C] [CommMonoid C] (s : Finset I)
    (f : I → P → C) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun p => ∏ i ∈ s, f i p) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (measurable_const : Measurable (fun _ : P => (1:C)))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (measurable_of_countable (fun q : C × C => q.1 * q.2)).comp
      ((hf a (Finset.mem_insert_self _ _)).prodMk
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

end
end InvariantsUniversality.LevelDivision
#print axioms InvariantsUniversality.LevelDivision.codedFinsupp_add_measurable
