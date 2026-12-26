import IU921Cells
open Set Filter MeasureTheory Topology
open scoped ENNReal
open InvariantsUniversality.RowPermutation (Ω μ C)

namespace InvariantsUniversality.TypicalConstantSelection

/-- Keep the measure strictly above the threshold at every finite stage. -/
theorem bound_witness (R : Ω → Baire → Prop) (r : ℝ≥0∞)
    (hr : r < μ {x | ∃ w, R x w}) :
    ∃ b : Baire, ∀ n : ℕ, r < μ {x | ∃ w, R x w ∧ ∀ i < n, w i ≤ b i} := by
  let A (n : ℕ) (b : Baire) : Set Ω := {x | ∃ w, R x w ∧ ∀ i < n, w i ≤ b i}
  have step (n : ℕ) (b : Baire) (hb : r < μ (A n b)) :
      ∃ k : ℕ, r < μ (A (n+1) (Function.update b n k)) := by
    let B (k : ℕ) := A (n+1) (Function.update b n k)
    have E (k : ℕ) (x : Ω) :
        x ∈ B k ↔ ∃ w, R x w ∧ (∀ i < n, w i ≤ b i) ∧ w n ≤ k := by
      unfold B A
      simp only [mem_ofPred_eq, Nat.forall_lt_succ_right,Function.update_self]
      exact exists_congr fun w => and_congr_right' <| and_congr_left' <|
        forall_congr' fun i => forall_congr' fun hi => by rw [Function.update_of_ne hi.ne]
    have inc : Monotone B := by
      intro i j hij x hx
      obtain ⟨w, hw, h, hi⟩ := (E i x).mp hx
      exact (E j x).mpr ⟨w,hw,h,hi.trans hij⟩
    have U : ⋃ k, B k = A n b := by
      ext x
      simp only [mem_iUnion,E]
      exact ⟨fun ⟨_,w,hw,h,_⟩ => ⟨w,hw,h⟩, fun ⟨w,hw,h⟩ => ⟨w n,w,hw,h,le_rfl⟩⟩
    rw [← U] at hb
    exact ((tendsto_measure_iUnion_atTop inc).eventually (lt_mem_nhds hb)).exists
  let V (n : ℕ) := {b : Baire // r < μ (A n b)}
  let k (n : ℕ) (b : V n) := (step n b.val b.property).choose
  let next (n : ℕ) (b : V n) : V (n+1) :=
    ⟨Function.update b.val n (k n b),(step n b.val b.property).choose_spec⟩
  let a : ∀ n, V n := Nat.rec (motive := V) ⟨fun _ => 0,by simpa [A] using hr⟩ next
  let b (n : ℕ) := k n (a n)
  have same (n : ℕ) : ∀ i < n, (a n).val i = b i := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi
      change Function.update (a n).val n (b n) i = b i
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · rw [Function.update_of_ne h.ne, ih i h]
      · exact Function.update_self _ _ _
  refine ⟨b, fun n => lt_of_lt_of_le (a n).property (measure_mono ?_)⟩
  rintro x ⟨w,hw,h⟩
  exact ⟨w,hw,fun i hi => by rw [← same n i hi]; exact h i hi⟩

abbrev Test := (Bits × Word) × Word → Prop

def Pass (T : Test) (x : Ω) (y w : Baire) (n : ℕ) : Prop :=
  T ((pref (flat x) n,pref y n),pref w n)

def feasible (T : Test) (y b : Baire) (n : ℕ) : Set Ω :=
  {x | ∃ w : Baire, (∀ i < n, w i ≤ b i) ∧ ∀ i ≤ n, Pass T x y w i}

theorem feasible_anti (T : Test) (y b : Baire) : Antitone (feasible T y b) := by
  intro n m h x hx
  obtain ⟨w,hw,hp⟩ := hx
  exact ⟨w,fun i hi => hw i (hi.trans_le h),fun i hi => hp i (hi.trans h)⟩

theorem feasible_open (T : Test) (y b : Baire) (n : ℕ) : IsOpen (feasible T y b n) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨w,hw,hp⟩
  refine ⟨_,?_,cell_open _,cell_pref x n⟩
  intro z hz
  refine ⟨w,hw,fun i hi => ?_⟩
  have e : pref (flat z) i = pref (flat x) i :=
    pref_eq.mpr fun j hj => cell_mem.mp hz j (hj.trans_le hi)
  unfold Pass
  rw [e]
  exact hp i hi

theorem feasible_limit (T : Test) (y b : Baire) (x : Ω)
    (h : ∀ n, x ∈ feasible T y b n) : ∃ w : Baire, ∀ i, Pass T x y w i := by
  let B := (Set.univ : Set ℕ).pi (fun i => Set.Iic (b i))
  have hb : IsCompact B := isCompact_univ_pi fun i => (finite_Iic (b i)).isCompact
  let W (n : ℕ) := B ∩ {w | ∀ i ≤ n, Pass T x y w i}
  have cl (n : ℕ) : IsCompact (W n) := by
    apply hb.inter_right
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro w hw
    refine ⟨_,?_, PiNat.isOpen_cylinder (fun _ => ℕ) w n, PiNat.self_mem_cylinder _ _⟩
    intro u hu hyp
    apply hw
    intro i hi
    have e : pref u i = pref w i :=
      pref_eq.mpr fun j hj => (PiNat.mem_cylinder_iff.mp hu) j (hj.trans_le hi)
    unfold Pass
    rw [← e]
    exact hyp i hi
  have ne (n : ℕ) : (W n).Nonempty := by
    obtain ⟨w,hw,hp⟩ := h n
    let u (i : ℕ) := if i < n then w i else 0
    refine ⟨u,?_,fun i hi => ?_⟩
    · intro i _
      change u i ≤ b i
      unfold u
      split
      · exact hw _ ‹_›
      · exact Nat.zero_le _
    · have e : pref u i = pref w i :=
        pref_eq.mpr fun j hj => ite_eq_left (hj.trans_le hi)
      unfold Pass
      rw [e]
      exact hp i hi
  have dec (n : ℕ) : W (n+1) ⊆ W n :=
    fun _ hx => ⟨hx.1, fun i hi => hx.2 i (hi.trans (Nat.le_succ _))⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    W dec ne (cl 0) (fun i => (cl i).isClosed)
  exact ⟨w, fun i => (mem_iInter.mp hw i).2 i le_rfl⟩

theorem frequent_of_levels (T : Test) (y b : Baire)
    (h : ∀ n, 1 / 2 ≤ μ (feasible T y b n)) :
    ∃ᶠ x in ae μ, ∃ w : Baire, ∀ i, Pass T x y w i := by
  have lower : 1 / 2 ≤ μ (⋂ n, feasible T y b n) :=
    ge_of_tendsto' (tendsto_measure_iInter_atTop
      (fun n => (feasible_open T y b n).measurableSet.nullMeasurableSet)
      (feasible_anti T y b) ⟨0,measure_ne_top _ _⟩) h
  intro he
  apply (ENNReal.half_pos (a := 1) one_ne_zero).not_ge
  refine lower.trans ?_
  apply le_of_eq
  rw [measure_eq_zero_iff_ae_notMem]
  exact he.mono fun x hx hmem => hx (feasible_limit T y b x (mem_iInter.mp hmem))

end InvariantsUniversality.TypicalConstantSelection
