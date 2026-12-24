module
public import CumulativeJointPatch
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
noncomputable section
universe u
variable {Y : Type*} [MeasurableSpace Y] {I J : Type u}

/-- One-sided, type-filtered matching. Unused target cuts are not forced to
vanish. Each actual row and column has only countably many nonempty cells. -/
structure TypedCutMatrix (μ : Measure Y) (D : I→Set Y) (A : J→Set Y)
    (Q : I→J→Prop) where
  cell : I→J→Set Y
  meas : ∀ i j,MeasurableSet (cell i j)
  inside : ∀ i j,cell i j⊆D i∩A j
  row_disjoint : ∀ i,Pairwise (fun j k=>Disjoint (cell i j) (cell i k))
  col_disjoint : ∀ j,Pairwise (fun i k=>Disjoint (cell i j) (cell k j))
  row_countable : ∀ i,{j | (cell i j).Nonempty}.Countable
  col_countable : ∀ j,{i | (cell i j).Nonempty}.Countable
  row_full : ∀ i,μ (D i\⋃ j,cell i j)=0
  eligible : ∀ i j,(cell i j).Nonempty→Q i j

theorem global_typed_cuts_from_local_rows (μ : Measure Y) [IsFiniteMeasure μ]
    (D : I→Set Y) (A : J→Set Y) {K : Type*} [Countable K] (E : K→Set Y)
    (dE : Pairwise (Disjoint on E)) (cE : μ (⋃ n,E n)ᶜ=0)
    (Q : I→J→Prop)
    (r : ∀ n (i : positiveSlots μ D (E n)),SlotRow μ A (E n∩D i.1))
    (rQ : ∀ n i j,((r n i).cell j).Nonempty→Q i.1 j)
    (rd : ∀ n,Pairwise (fun i i'=>∀ j,Disjoint ((r n i).cell j) ((r n i').cell j))) :
    Nonempty (TypedCutMatrix μ D A Q) := by
  classical
  let C (n : K) (i : I) (j : J) : Set Y :=
    if h : i∈positiveSlots μ D (E n) then (r n ⟨i,h⟩).cell j else ∅
  let B (i : I) (j : J) : Set Y := ⋃ n,C n i j
  have witness {n : K} {i : I} {j : J} {x : Y} (hx : x∈C n i j) :
      ∃ hi : i∈positiveSlots μ D (E n),x∈(r n ⟨i,hi⟩).cell j := by
    by_cases hi : i∈positiveSlots μ D (E n)
    · exact ⟨hi,by simpa only [C,dite_eq_left hi] using hx⟩
    · simp only [C,dite_eq_right hi,mem_empty_iff_false] at hx
  have inside {n : K} {i : I} {j : J} {x : Y} (hx : x∈C n i j) :
      x∈E n ∧ x∈D i ∧ x∈A j := by
    obtain ⟨hi,hh⟩ := witness hx
    have t := (r n ⟨i,hi⟩).inside j hh
    exact ⟨t.1.1,t.1.2,t.2⟩
  have same {n m : K} {i i' : I} {j j' : J} {x : Y}
      (h : x∈C n i j) (h' : x∈C m i' j') : n=m := by
    by_contra hn
    exact disjoint_left.1 (dE hn) (inside h).1 (inside h').1
  have mC (n : K) (i : I) (j : J) : MeasurableSet (C n i j) := by
    by_cases hi : i∈positiveSlots μ D (E n)
    · simpa only [C,dite_eq_left hi] using (r n ⟨i,hi⟩).meas j
    · simp only [C,dite_eq_right hi]; exact MeasurableSet.empty
  have mr (i : I) (j : J) : MeasurableSet (B i j) := MeasurableSet.iUnion fun n=>mC n i j
  have rowDis (i : I) : Pairwise fun j k=>Disjoint (B i j) (B i k) := by
    intro j k hj
    refine disjoint_left.2 fun x hx hy=>?_
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    obtain rfl := same hn hm
    obtain ⟨hi,hx⟩ := witness hn
    obtain ⟨_,hy⟩ := witness hm
    exact disjoint_left.1 ((r n ⟨i,hi⟩).separate hj) hx hy
  have colDis (j : J) : Pairwise fun i k=>Disjoint (B i j) (B k j) := by
    intro i k hi
    refine disjoint_left.2 fun x hx hy=>?_
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    obtain rfl := same hn hm
    obtain ⟨hh,hx⟩ := witness hn
    obtain ⟨hk,hy⟩ := witness hm
    exact disjoint_left.1 (rd n (fun e=>hi (congrArg Subtype.val e)) j) hx hy
  have room (i : I) {n : K} : μ ((D i∩E n)\⋃ j,B i j)=0 := by
    by_cases h : i∈positiveSlots μ D (E n)
    · apply measure_mono_null _ (r n ⟨i,h⟩).full
      intro x hx
      refine ⟨⟨hx.1.2,hx.1.1⟩,fun he=>?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp he
      apply hx.2
      apply mem_iUnion.mpr
      refine ⟨j,mem_iUnion.mpr ⟨n,?_⟩⟩
      simpa only [C,dite_eq_left h] using hj
    · apply measure_mono_null sdiff_subset
      rw [inter_comm]
      exact not_not.mp h
  have rowFull (i : I) : μ (D i\⋃ j,B i j)=0 := by
    apply measure_mono_null (t := (⋃ n,E n)ᶜ ∪ ⋃ n,(D i∩E n)\⋃ j,B i j) _
      (measure_union_null cE (measure_iUnion_null fun n=>room i (n:=n)))
    intro x hx
    by_cases h : x∈⋃ n,E n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact mem_union_right _ (mem_iUnion.mpr ⟨n,⟨hx.1,hn⟩,hx.2⟩)
    · exact mem_union_left _ h
  let cut (i : I) (j : J) : Set Y := if μ (B i j)=0 then ∅ else B i j
  have thin (i : I) (j : J) : cut i j⊆B i j := by by_cases h : μ (B i j)=0 <;> simp [cut,h]
  have drop (i : I) (j : J) : μ (B i j\cut i j)=0 := by by_cases h : μ (B i j)=0 <;> simp [cut,h]
  have Ccount (n : K) (i : I) : {j | (C n i j).Nonempty}.Countable := by
    by_cases h : i∈positiveSlots μ D (E n)
    · simpa only [C,dite_eq_left h] using (r n ⟨i,h⟩).support_countable
    · simp [C,h]
  have Bcount (i : I) : {j | (B i j).Nonempty}.Countable := by
    refine (countable_iUnion fun n=>Ccount n i).mono ?_
    rintro j ⟨x,hx⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,x,hn⟩
  refine ⟨⟨cut,fun i j=>?_ ,fun i j x hx=>?_,fun i _ _ h=>(rowDis i h).mono (thin _ _) (thin _ _),
    fun j _ _ h=>(colDis j h).mono (thin _ _) (thin _ _),
    fun i=>(Bcount i).mono (fun _ h=>h.mono (thin _ _)),fun j=>?_,fun i=>?_,fun i j h=>?_⟩⟩
  · by_cases h : μ (B i j)=0
    · simp [cut,h]
    · simpa only [cut,ite_eq_right h] using mr i j
  · obtain ⟨n,hn⟩ := mem_iUnion.mp (thin i j hx)
    exact (inside hn).2
  · have c := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top₀ μ
        (As := fun i=>B i j) (fun i=>(mr i j).nullMeasurableSet)
        (fun _ _ h=>(colDis j h).aedisjoint) (measure_ne_top _ _)
    apply c.mono
    intro i hi
    change 0<μ (B i j)
    apply pos_iff_ne_zero.2
    intro he
    change (cut i j).Nonempty at hi
    simp [cut,he] at hi
  · let J' := {j | (B i j).Nonempty}
    let _ : Countable J' := (Bcount i).to_subtype
    apply measure_mono_null
      (t := (D i\⋃ j,B i j) ∪ ⋃ j : J',B i j.1\cut i j.1) _
      (measure_union_null (rowFull i) (measure_iUnion_null fun j=>drop i j.1))
    intro x hx
    by_cases h : x∈⋃ j,B i j
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_union_right _ (mem_iUnion.mpr ⟨⟨j,x,hj⟩,hj,fun hk=>hx.2 (mem_iUnion.mpr ⟨j,hk⟩)⟩)
    · exact mem_union_left _ ⟨hx.1,h⟩
  · obtain ⟨x,hx⟩ := h
    obtain ⟨n,hn⟩ := mem_iUnion.mp (thin i j hx)
    obtain ⟨hi,hh⟩ := witness hn
    exact rQ n ⟨i,hi⟩ j ⟨x,hh⟩

theorem cumulative_comparison_has_actual_matching (μ : Measure Y) [IsFiniteMeasure μ]
    (D : I→Set Y) (mD : ∀ i,MeasurableSet (D i)) (σ : I→Cardinal.{u})
    (A : J→Set Y) (mA : ∀ j,MeasurableSet (A j)) (τ : J→Cardinal.{u})
    (F G : ℕ→Set Y) (mF : ∀ n,MeasurableSet (F n)) (mG : ∀ n,MeasurableSet (G n))
    (dF : Pairwise (Disjoint on F)) (dG : Pairwise (Disjoint on G))
    (cF : μ (⋃ n,F n)ᶜ=0) (cG : μ (⋃ n,G n)ᶜ=0)
    (stF : ∀ n,StableAllTailCounts μ D σ (F n)) (stG : ∀ n,StableAllTailCounts μ A τ (G n))
    (h : ∀ κ,∀ᵐ x∂μ,tailField μ D σ F κ x≤tailField μ A τ G κ x) :
    Nonempty (TypedCutMatrix μ D A (fun i j=>σ i≤τ j)) := by
  classical
  let E (q : ℕ×ℕ) := F q.1∩G q.2
  have mE (q : ℕ×ℕ) : MeasurableSet (E q) := (mF q.1).inter (mG q.2)
  have dj : Pairwise (Disjoint on E) := by
    intro q r hr
    rcases ne_or_eq q.1 r.1 with h | h
    · exact (dF h).mono inter_subset_left inter_subset_left
    · have h' : q.2≠r.2 := fun t=>hr (Prod.ext h t)
      exact (dG h').mono inter_subset_right inter_subset_right
  have cov : μ (⋃ n,E n)ᶜ=0 := by
    have ee : (⋃ q,E q)=(⋃ n,F n)∩⋃ m,G m := by
      ext x
      constructor
      · intro hx
        obtain ⟨q,hq⟩ := mem_iUnion.mp hx
        exact ⟨mem_iUnion.mpr ⟨q.1,hq.1⟩,mem_iUnion.mpr ⟨q.2,hq.2⟩⟩
      · intro hx
        obtain ⟨n,hn⟩ := mem_iUnion.mp hx.1
        obtain ⟨m,hm⟩ := mem_iUnion.mp hx.2
        exact mem_iUnion.mpr ⟨(n,m),hn,hm⟩
    rw [ee,compl_inter]
    exact measure_union_null cF cG
  have alloc (q : ℕ×ℕ) : ∃ r : ∀ i : positiveSlots μ D (E q),SlotRow μ A (E q∩D i.1),
      (∀ i j,((r i).cell j).Nonempty→σ i.1≤τ j) ∧
      Pairwise (fun i j=>∀ t,Disjoint ((r i).cell t) ((r j).cell t)) := by
    by_cases he : μ (E q)=0
    · have no (i : positiveSlots μ D (E q)) : False :=
        i.2 (measure_mono_null inter_subset_left he)
      exact ⟨fun i=>False.elim (no i),fun i=>False.elim (no i),fun i=>False.elim (no i)⟩
    · exact cumulative_comparison_places_on_common_patch μ D mD σ A mA τ F G dF dG stF stG h
        (n:=q.1) (m:=q.2) subset_rfl (mE q) he
  choose r rQ rd using alloc
  exact global_typed_cuts_from_local_rows μ D A E dj cov (fun i j=>σ i≤τ j) r rQ rd

#print axioms global_typed_cuts_from_local_rows
#print axioms cumulative_comparison_has_actual_matching
end
end InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
