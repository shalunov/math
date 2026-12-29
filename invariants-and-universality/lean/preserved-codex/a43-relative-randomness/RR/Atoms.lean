import RR.Universal
open MeasureTheory Filter Set
open scoped Classical Topology
open RR.Enum RR.Transport
namespace RR.Cube
noncomputable section

theorem rational_between {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ d u : ℕ, (d : ℝ)*x < u ∧ (u : ℝ) < d*y := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(y-x))
  have a := (div_lt_iff₀ (sub_pos.mpr h)).mp hd
  refine ⟨d,⌊(d : ℝ)*x⌋₊+1,?_,?_⟩
  · simpa using Nat.lt_floor_add_one ((d : ℝ)*x)
  push_cast
  linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg d) hx)]

theorem cuts_order {x y : Point} (s : cuts x ⊆ cuts y) : x = y := by
  funext i
  apply Subtype.ext
  rcases lt_trichotomy (x i).val (y i).val with l|e|l
  · obtain ⟨d,u,h,g⟩ := rational_between (x i).property.1 l
    have w := (bound_high y i d u 0).mp (s ((bound_high x i d u 0).mpr (by simpa using h)))
    simp only [Nat.cast_zero,add_zero] at w
    exact False.elim (lt_asymm w g)
  · exact e
  obtain ⟨d,u,h,g⟩ := rational_between (y i).property.1 l
  have w := (bound_low y i d u 0).mp (s ((bound_low x i d u 0).mpr (by simpa using g)))
  simp only [Nat.cast_zero,add_zero] at w
  exact False.elim (lt_asymm w h)

def box (D : Finset ℕ) : Set Point := {x | ∀ i ∈ D, i ∈ cuts x}

theorem box_open (D : Finset ℕ) : IsOpen (box D) := by
  have e : box D = ⋂ i ∈ D, {x | 0 < gap x i} := by ext; simp [box,cuts]
  rw [e]
  apply isOpen_biInter_finset
  intro i _
  have u : Continuous (fun x : Point => (x (ii i)).val) :=
    continuous_subtype_val.comp (continuous_apply _)
  have d : Continuous (fun x : Point => gap x i) := by
    have h := ((continuous_const (y:=(dd i : ℝ))).mul u).add
      (continuous_const (y:=(vv i : ℝ)))
    have g := h.sub (continuous_const (y:=(uu i : ℝ)))
    unfold gap
    by_cases t : side i = 0
    · simp only [t,ite_true]
      exact g
    simp only [t,ite_false]
    exact g.neg
  exact isOpen_lt continuous_const d

def approx (z : Point) (n : ℕ) := (Finset.range n).filter (fun i => i ∈ cuts z)

theorem shrink (z : Point) : (⋂ n : ℕ, box (approx z n)) = {z} := by
  ext x
  rw [Set.mem_iInter,Set.mem_singleton_iff]
  constructor
  · intro h
    exact (cuts_order (x:=z) (y:=x) (fun i hi =>
      h (i+1) i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi⟩))).symm
  rintro rfl _ _ hi
  exact (Finset.mem_filter.mp hi).2

variable {μ : Measure Point} [IsProbabilityMeasure μ]

theorem isolate {z : Point} (p : 0 < μ.real {z}) :
    ∃ D : Finset ℕ, ∃ q : ℚ, z ∈ box D ∧ μ.real (box D \ {z}) < q ∧ (q : ℝ) < μ.real {z} := by
  let E (n : ℕ) := box (approx z n) \ {z}
  have m (n : ℕ) : MeasurableSet (E n) :=
    (box_open _).measurableSet.diff (measurableSet_singleton _)
  have u : Antitone E := by
    intro i j h x hx
    refine ⟨fun k hk => hx.1 k ?_,hx.2⟩
    obtain ⟨g,b⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp g).trans_le h),b⟩
  have e : (⋂ n, E n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have b : x ∈ ⋂ n : ℕ, box (approx z n) :=
      Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hx n).1
    rw [shrink] at b
    exact (Set.mem_iInter.mp hx 0).2 b
  have h := tendsto_measure_iInter_atTop (μ:=μ) (s:=E)
    (fun n => (m n).nullMeasurableSet) u ⟨0,measure_ne_top _ _⟩
  rw [e,measure_empty] at h
  have g := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at g
  obtain ⟨q,hq,l⟩ := exists_rat_btwn p
  obtain ⟨n,v⟩ := (g.eventually (gt_mem_nhds hq)).exists
  exact ⟨approx z n,q,fun _ hi => (Finset.mem_filter.mp hi).2,v,l⟩

def boxTest (μ : Measure Point) (D : Finset ℕ) (q : ℚ) : Record :=
  {k | (q : ℝ) < μ.real (box (insert k D))}

theorem atom_recovery {z : Point} (p : 0 < μ.real {z}) :
    ∃ (D : Finset ℕ) (q : ℚ), boxTest μ D q = cuts z := by
  obtain ⟨D,q,h,l,g⟩ := isolate p
  refine ⟨D,q,?_⟩
  ext k
  constructor
  · intro m
    by_contra t
    have s : box (insert k D) ⊆ box D \ {z} := by
      intro x hx
      refine ⟨fun i hi => hx i (Finset.mem_insert_of_mem hi),?_⟩
      rintro (rfl : x = z)
      exact t (hx _ (by simp))
    exact (not_lt_of_ge ((measureReal_mono s).trans l.le)) m
  intro u
  apply g.trans_le
  refine measureReal_mono ?_
  rintro x (rfl : x = z) i hi
  rcases Finset.mem_insert.mp hi with rfl|v
  · exact u
  exact h _ v

theorem no_atom {a z : Point} (strict : ¬ Reduces (cuts z) (cuts a))
    (coded : ∀ D q, Reduces (boxTest μ D q) (cuts a)) : μ.real {z} = 0 := by
  by_contra u
  obtain ⟨D,q,h⟩ := atom_recovery (lt_of_le_of_ne measureReal_nonneg (Ne.symm u))
  exact strict (h ▸ coded D q)

end
end RR.Cube
