import IU743TwoPrescribedDiffuseMarginals

/-! Row comparisons on the prime tapes. In InvariantChoice.tex, L2031ff,
the exceptional rows are finite in number. Within each other row the
differing *bits*, indexed by (column,slot), form a finite set. -/

open Set Function MeasureTheory
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension

/-- All differing bit positions in a given row of a tape. -/
def rowDiffBits (x y : Cantor) (n : ℕ) : Set ℕ := bitsDiff x y ∩ jpRow ⁻¹' {n}

/-- The join of E₁ and E₃ in the printed comparison. -/
def rowF (x y : Cantor) : Prop := {n | ¬ (rowDiffBits x y n).Finite}.Finite

/-- Read each row as the tape of pairs (m,k), retaining every slot k. -/
theorem rowF_iff_pairs (x y : Cantor) :
    rowF x y ↔ {n | ¬ {p : ℕ × ℕ | x (tripleIndex n p.1 p.2) ≠
      y (tripleIndex n p.1 p.2)}.Finite}.Finite := by
  have e (n : ℕ) : (rowDiffBits x y n).Finite ↔
      {p : ℕ × ℕ | x (tripleIndex n p.1 p.2) ≠ y (tripleIndex n p.1 p.2)}.Finite := by
    let f (p : ℕ × ℕ) := tripleIndex n p.1 p.2
    have h : Injective f := by
      intro p q hpq
      exact Prod.ext (by simpa [f] using congrArg (fun i => (jpColumn i).2) hpq)
        (by simpa [f] using congrArg jpSlot hpq)
    have eq : rowDiffBits x y n =
        f '' {p : ℕ × ℕ | x (tripleIndex n p.1 p.2) ≠ y (tripleIndex n p.1 p.2)} := by
      ext i
      constructor
      · rintro ⟨hi,hi'⟩
        change jpRow i = n at hi'
        have r : tripleIndex n (jpColumn i).2 (jpSlot i) = i := by
          rw [← hi']
          exact tripleIndex_recover i
        refine ⟨((jpColumn i).2,jpSlot i),?_,r⟩
        change x (tripleIndex n (jpColumn i).2 (jpSlot i)) ≠
          y (tripleIndex n (jpColumn i).2 (jpSlot i))
        rw [r]
        exact hi
      · rintro ⟨p,hp,rfl⟩
        exact ⟨hp,jpRow_tripleIndex _ _ _⟩
    rw [eq]
    exact finite_image_iff h.injOn
  unfold rowF
  simp only [e]

theorem finite_diff_rowF {x y : Cantor} (h : (bitsDiff x y).Finite) : rowF x y := by
  apply (finite_empty.subset : _ ⊆ (∅ : Set ℕ) → _)
  intro n hn
  exact (hn (h.subset inter_subset_left)).elim

/-- Projecting finitely many bits to their columns preserves finiteness. -/
theorem rowF_sub_prime (s : PrimeStageData) {x y : Cantor} (h : rowF x y) :
    s.ideal.Rel x y := by
  change nonSmallRows s.J (bitsDiff x y) ∈ s.I.sets
  apply s.ifin
  apply Set.Finite.subset h
  intro n hn hf
  apply hn
  apply s.jfin
  apply (Set.Finite.image (fun i => (jpColumn i).2) hf).subset
  rintro m ⟨k,hk⟩
  exact ⟨tripleIndex n m k,⟨hk,jpRow_tripleIndex n m k⟩,by simp⟩

/-- The actual fill copies precisely the changed bits in each row.
Column preservation alone would not imply this identity. -/
theorem columnFill_rowDiffBits {e : ℕ → ℕ} (he : Injective e)
    (hc : ∀ i, jpColumn (e i) = jpColumn i) (a x y : Cantor) (n : ℕ) :
    rowDiffBits (columnFill a e x) (columnFill a e y) n = e '' rowDiffBits x y n := by
  have hr (i : ℕ) : jpRow (e i) = jpRow i := by
    have hh := congrArg Prod.fst (hc i)
    exact hh
  ext j
  constructor
  · rintro ⟨hd,hj⟩
    change columnFill a e x j ≠ columnFill a e y j at hd
    change jpRow j = n at hj
    by_cases h : j ∈ range e
    · obtain ⟨i,rfl⟩ := h
      rw [columnFill_read he,columnFill_read he] at hd
      exact ⟨i,⟨hd,(hr i).symm.trans hj⟩,rfl⟩
    · exact (hd (by simp [columnFill,h])).elim
  · rintro ⟨i,⟨hi,hn⟩,rfl⟩
    refine ⟨?_,(hr i).trans hn⟩
    change columnFill a e x (e i) ≠ columnFill a e y (e i)
    rw [columnFill_read he,columnFill_read he]
    exact hi

theorem columnFill_rowF {e : ℕ → ℕ} (he : Injective e)
    (hc : ∀ i, jpColumn (e i) = jpColumn i) (a x y : Cantor) :
    rowF (columnFill a e x) (columnFill a e y) ↔ rowF x y := by
  unfold rowF
  simp only [columnFill_rowDiffBits he hc,finite_image_iff he.injOn]

/-- A column copy with its witnesses in the original tape. -/
structure ColumnCube (s : PrimeStageData) where
  run : Cantor → Cantor
  cont : Continuous run
  inj : Injective run
  cols : ∀ x y, changedColumns (run x) (run y) = changedColumns x y
  rel : ∀ x y, s.ideal.Rel (run x) (run y) ↔ s.ideal.Rel x y
  rows : ∀ x y, rowF (run x) (run y) ↔ rowF x y
  a : Cantor
  F : Set ℕ
  localFree : JPCube.LocalFree jpColumn F
  range_in_cube : Set.range run ⊆ JPCube.cube a F
  e : ℕ → ℕ
  e_inj : Injective e
  e_free : ∀ i, e i ∈ F
  e_cols : ∀ i, jpColumn (e i) = jpColumn i
  fill : run = columnFill a e

theorem columnCube_exists_whole (s : PrimeStageData) {A : Set Cantor} (m : MeasurableSet A)
    (h : ¬IsMeagre A ∨ 0 < JPCube.fairHaar A) :
    ∃ c : ColumnCube s, JPCube.cube c.a c.F ⊆ A := by
  have hA : ∃ a F, JPCube.LocalFree jpColumn F ∧ JPCube.cube a F ⊆ A :=
    h.elim (JPCube.exists_cube_of_nonmeagre jp_column_infinite m)
      (JPCube.exists_cube_of_pos_haar jp_column_infinite m)
  obtain ⟨a,F,hfree,hsub⟩ := hA
  obtain ⟨e,he,hF,hC⟩ := prime_free_columns_inject hfree
  have cols := columnFill_preserves_columns he hC a
  exact ⟨⟨columnFill a e,columnFill_continuous a e,columnFill_injective a he,cols,
    fun x y => primeCompose_columns_determine s.I s.J (cols x y),
    columnFill_rowF he hC a,a,F,hfree,columnFill_into_cube hF a,e,he,hF,hC,rfl⟩,hsub⟩

theorem columnCube_exists (s : PrimeStageData) {A : Set Cantor} (m : MeasurableSet A)
    (h : ¬IsMeagre A ∨ 0 < JPCube.fairHaar A) :
    ∃ e : ColumnCube s, Set.range e.run ⊆ A := by
  obtain ⟨e,he⟩ := columnCube_exists_whole s m h
  exact ⟨e,e.range_in_cube.trans he⟩

#print axioms rowF_iff_pairs
#print axioms finite_diff_rowF
#print axioms rowF_sub_prime
#print axioms columnFill_rowDiffBits
#print axioms columnFill_rowF
#print axioms columnCube_exists_whole
#print axioms columnCube_exists

end InvariantsUniversality.PrimeExtension
