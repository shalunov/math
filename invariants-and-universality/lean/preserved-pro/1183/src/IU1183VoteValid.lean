module
public import IU1183Vote
@[expose] public section
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vote
set_option maxHeartbeats 800000
variable {X J I : Type*} [MeasurableSpace X] {C : ℝ → Set X} {s : Finset I} {w : I → ℝ}

/-- There are only finitely many possible voting patterns, even for
an uncountable set of labels. -/
theorem measurable_accepts (hC : ∀ r, MeasurableSet (C r))
    (f : I → LabelFn X J) (hw : w ∈ MixFace s) (j : J) :
    MeasurableSet {x | accepts C f w x j} := by
  have cell (t : Finset I) (ht : t ⊆ s) : MeasurableSet {x | voters f s x j = t} := by
    have e : {x | voters f s x j = t} =
        ⋂ i ∈ (s : Set I), {x | (f i).val x = j ↔ i ∈ t} := by
      ext x
      simp only [mem_ofPred_eq,mem_iInter,Finset.mem_coe]
      constructor
      · intro h i hi
        rw [← h,voters,Finset.mem_filter,and_iff_right hi]
      · intro h
        ext i
        rw [voters,Finset.mem_filter]
        exact ⟨fun hi => (h i hi.1).mp hi.2,fun hi => ⟨ht hi,(h i (ht hi)).mpr hi⟩⟩
    rw [e]
    apply MeasurableSet.biInter s.finite_toSet.countable
    intro i _
    by_cases hi : i ∈ t
    · simpa only [hi,iff_true] using (f i).fiber j
    · simp only [hi,iff_false]
      exact ((f i).fiber j).compl
  have e : {x | accepts C f w x j} =
      ⋃ t ∈ (s.powerset : Set (Finset I)),
        {x | voters f s x j = t} ∩ C (∑ i ∈ t, w i) := by
    ext x
    change x ∈ C (score f w x j) ↔ _
    rw [score_sum f hw]
    constructor
    · intro hx
      exact mem_iUnion₂.mpr ⟨voters f s x j,Finset.mem_powerset.mpr
        (Finset.filter_subset _ _),rfl,hx⟩
    · intro hx
      obtain ⟨t,_,he,h⟩ := mem_iUnion₂.mp hx
      rw [show voters f s x j = t from he]
      exact h
  rw [e]
  exact MeasurableSet.biUnion s.powerset.finite_toSet.countable fun t ht =>
    (cell t (Finset.mem_powerset.mp ht)).inter (hC _)

/-- The selected label is a genuine measurable representative of countable
range. Use the union over the actual range to recover the default fibre. -/
theorem valid (d : J) (hC : ∀ r, MeasurableSet (C r)) (h0 : ∀ r, r ≤ 1/2 → C r = ∅)
    (f : I → LabelFn X J) (hw : w ∈ MixFace s) :
    let g := fun x => select d (accepts C f w x)
    (range g).Countable ∧ ∀ j, MeasurableSet {x | g x = j} := by
  let g := fun x => select d (accepts C f w x)
  have acc (x : X) (hne : g x ≠ d) : accepts C f w x (g x) := by
    unfold g select at *
    split
    · rename_i h
      exact h.choose_spec
    · rename_i h
      exact (hne (dite_eq_right h)).elim
  have ct : (range g).Countable := by
    have hct : (⋃ i ∈ (s : Set I), range (f i).val).Countable :=
      s.finite_toSet.countable.biUnion fun i _ => (f i).countable
    refine (hct.insert d).mono ?_
    rintro _ ⟨x,rfl⟩
    by_cases hx : g x = d
    · exact Or.inl hx
    · right
      have h := gt_half h0 (acc x hx)
      rw [score_sum f hw] at h
      have hn : (voters f s x (g x)).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at h
        norm_num at h
      obtain ⟨i,hi⟩ := hn
      obtain ⟨hs,hx'⟩ := Finset.mem_filter.mp hi
      exact mem_iUnion₂.mpr ⟨i,hs,x,hx'⟩
  have other (j : J) (hj : j ≠ d) : MeasurableSet {x | g x = j} := by
    have e : {x | g x = j} = {x | accepts C f w x j} := by
      ext x
      change g x = j ↔ accepts C f w x j
      exact ⟨fun h => h ▸ acc x (h ▸ hj),select_eq d h0 hw⟩
    rw [e]
    exact measurable_accepts hC f hw j
  refine ⟨ct,fun j => ?_⟩
  by_cases hj : j = d
  · subst j
    have e : {x | g x = d} = (⋃ k ∈ range g \ {d}, {x | g x = k})ᶜ := by
      ext x
      constructor
      · intro hx hu
        obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp hu
        exact hk.2 ((show g x = k from h).symm.trans hx)
      · intro h
        by_contra hx
        exact h (mem_iUnion₂.mpr ⟨g x,⟨mem_range_self x,hx⟩,rfl⟩)
    rw [e]
    exact (MeasurableSet.biUnion (ct.mono sdiff_subset)
      fun k hk => other k hk.2).compl
  · exact other j hj

#print axioms measurable_accepts
#print axioms valid
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vote
end
