import IU921TypicalConstantSelection

open MeasureTheory Set Filter Topology
open scoped ENNReal
open InvariantsUniversality.RowPermutation (Ω μ)

namespace InvariantsUniversality.TypicalConstantSelection

/-- The successive finite restrictions in the compact witness argument
lose at most half the probability in total. -/
theorem summable_losses (R : Ω → Baire → Prop) (h : ∀ᵐ x ∂μ, ∃ w, R x w) :
    ∃ b : Baire, let M := fun n : ℕ => μ {x | ∃ w, R x w ∧ ∀ i < n, w i ≤ b i}
                 (∀ n, 1/2 < M n) ∧ (∑' n, (M n - M (n+1))) ≤ 1/2 := by
  have full : μ {x | ∃ w, R x w} = 1 := by
    rw [← measure_univ (μ := μ)]
    apply measure_congr
    filter_upwards [h] with x hx
    exact propext ⟨fun _ => mem_univ _,fun _ => hx⟩
  obtain ⟨b,hb⟩ := bound_witness R (1/2) (by
    rw [full]; exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)
  let M := fun n : ℕ => μ {x | ∃ w, R x w ∧ ∀ i < n, w i ≤ b i}
  have le (i : ℕ) : M (i+1) ≤ M i := by
    apply measure_mono
    rintro x ⟨w,hr,hw⟩
    exact ⟨w,hr,fun k hk => hw k (by omega)⟩
  have e (n : ℕ) : (∑ i ∈ Finset.range n, (M i - M (i+1))) + M n = 1 := by
    induction n with
    | zero => simpa [M] using full
    | succ n ih => rw [Finset.sum_range_succ,add_assoc,tsub_add_cancel_of_le (le n),ih]
  refine ⟨b,hb,ENNReal.tsum_le_of_sum_range_le fun n => ?_⟩
  apply ENNReal.le_of_add_le_add_right (show (1/2 : ℝ≥0∞) ≠ ⊤ by finiteness)
  rw [ENNReal.add_halves]
  exact (add_le_add_right (hb n).le _).trans_eq (e n)

def refines (g : ℕ → Node) (i j : ℕ) : Prop := ∃ a, Extends (g i) a (g j)

def denseOpen (g : ℕ → Node) (i : ℕ) : Set Ω :=
  (cell (g i).1)ᶜ ∪ ⋃ j ∈ {j | refines g i j}, cell (g j).1

variable {T : Test} {y : Baire} {g : ℕ → Node}

theorem refinements_dense (h : DenseCode T y g) (i : ℕ) :
    IsOpen (denseOpen g i) ∧ Dense (denseOpen g i) := by
  refine ⟨(cell_closed _).isOpen_compl.union (isOpen_biUnion fun j _ => cell_open _),
    dense_iff_inter_open.mpr ?_⟩
  rintro U hu ⟨x,hx⟩
  by_cases hs : x ∈ cell (g i).1
  · obtain ⟨_,⟨a,rfl⟩,_,ht⟩ := smaller_patch hu hx hs 0
    obtain ⟨j,hj⟩ := (h i).2 a
    obtain ⟨z,hz⟩ := cell_ne (g j).1
    exact ⟨z,ht (cell_sub hj.1 hz),Or.inr (mem_iUnion₂.mpr ⟨j,⟨a,hj⟩,hz⟩)⟩
  · exact ⟨x,hx,Or.inl hs⟩

def domain (g : ℕ → Node) := cell (g 0).1 ∩ ⋂ i, denseOpen g i

theorem continuous_witness (h : DenseCode T y g) :
    ∃ W : domain g → Baire, Continuous W ∧ ∀ x n, Pass T x.val y (W x) n := by
  classical
  let D := domain g
  let C (x : D) (i : ℕ) := x.val ∈ cell (g i).1
  let A (x : D) (i j : ℕ) := (¬C x i ∧ j = 0) ∨ (refines g i j ∧ C x j)
  have ex (x : D) (i : ℕ) : ∃ j, A x i j := by
    by_cases hi : C x i
    · obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp
        ((mem_iInter.mp x.property.2 i).resolve_left (fun e => e hi))
      exact ⟨j,Or.inr ⟨hj,hc⟩⟩
    · exact ⟨0,Or.inl ⟨hi,rfl⟩⟩
  let next (x : D) (i : ℕ) := Nat.find (ex x i)
  have same (x : D) (i : ℕ) : ∀ᶠ z in 𝓝 x, C z i ↔ C x i := by
    by_cases hi : C x i
    · filter_upwards [((cell_open (g i).1).preimage continuous_subtype_val).mem_nhds hi]
        with z hz using iff_of_true hz hi
    · filter_upwards [((cell_closed (g i).1).isOpen_compl.preimage
        continuous_subtype_val).mem_nhds hi] with z hz using iff_of_false hz hi
  have stay (x : D) (i : ℕ) : ∀ᶠ z in 𝓝 x, next z i = next x i := by
    have all := (eventually_all_finite (finite_Iic (next x i))
      (p := fun j (z : D) => C z j ↔ C x j)).mpr (fun j _ => same x j)
    filter_upwards [all,same x i] with z hz hi
    have eq (j : ℕ) (hj : j ≤ next x i) : A z i j ↔ A x i j := by
      unfold A
      rw [hi,hz j hj]
    exact (Nat.find_eq_iff (ex z i)).mpr ⟨(eq _ le_rfl).mpr (Nat.find_spec (ex x i)),
      fun j hj a => Nat.find_min (ex x i) hj ((eq j hj.le).mp a)⟩
  let f (x : D) (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ => next x) n
  have local_f (x : D) (n : ℕ) : ∀ᶠ z in 𝓝 x, f z n = f x n := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih,stay x (f x n)] with z he hs
      exact (congrArg (next z) he).trans hs
  let v (x : D) (n : ℕ) := (g (f x n)).2
  let W (x : D) (i : ℕ) := (v x (i+1)).getD i 0
  refine ⟨W,continuous_pi fun i => continuous_iff_continuousAt.mpr fun x => ?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [local_f x (i+1)] with z hz
    exact congrArg (fun j => (g j).2.getD i 0) hz.symm
  intro x n
  have inside (i : ℕ) : C x (f x i) := by
    induction i with
    | zero => exact x.property.1
    | succ i ih => exact ((Nat.find_spec (ex x (f x i))).resolve_left fun e => e.1 ih).2
  have hs (i : ℕ) : v x i <+: v x (i+1) ∧ (v x (i+1)).length = (v x i).length + 1 := by
    obtain ⟨_,he⟩ := ((Nat.find_spec (ex x (f x i))).resolve_left fun e => e.1 (inside i)).1
    exact he.2
  have hl := grow (v := v x) fun i => (hs i).2
  obtain ⟨w,hw⟩ := union_words (v x) (fun i => (hs i).1) hl
  have ew : W x = w := by
    funext i
    exact (congrArg (fun l => List.getD l i 0) (hw (i+1))).symm.trans
      (pref_getD w 0 (hl (i+1)))
  obtain ⟨le,check⟩ := (h (f x n)).1
  have eq : pref (flat x.val) (g (f x n)).1.length = (g (f x n)).1 := inside n
  have e1 := congrArg (List.take n) eq
  have e2 := congrArg (List.take n) (hw n)
  rw [ptake _ ((hl n).trans le)] at e1
  rw [ptake _ (hl n)] at e2
  unfold Pass
  rw [ew,e1,e2]
  exact check n (hl n)

theorem certified_patch (h : DenseCode T y g) :
    (cell (g 0).1).Nonempty ∧ IsOpen (cell (g 0).1) ∧
    (∀ i, IsOpen (denseOpen g i) ∧ Dense (denseOpen g i)) ∧
    (⋂ i, denseOpen g i) ∈ residual Ω ∧ (domain g).Nonempty ∧
    ∃ W : domain g → Baire, Continuous W ∧ ∀ x n, Pass T x.val y (W x) n := by
  have ev : ∀ᶠ x in residual Ω, ∀ i, x ∈ denseOpen g i :=
    eventually_countable_forall.mpr fun i =>
      residual_of_dense_open (refinements_dense h i).1 (refinements_dense h i).2
  have ne : ∃ᶠ x in residual Ω, x ∈ cell (g 0).1 :=
    not_isMeagre_of_isOpen (cell_open _) (cell_ne _)
  obtain ⟨x,hx,he⟩ := (ne.and_eventually ev).exists
  exact ⟨cell_ne _,cell_open _,refinements_dense h,ev.mono fun _ a => mem_iInter.mpr a,
    ⟨x,hx,mem_iInter.mpr he⟩,continuous_witness h⟩

end InvariantsUniversality.TypicalConstantSelection
