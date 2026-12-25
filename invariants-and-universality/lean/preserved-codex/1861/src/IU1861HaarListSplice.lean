import IU743TwoPrescribedDiffuseMarginals

/-! InvariantChoice, typical constant selection in measure, as used in
return.tex §18.6.1. The list has E₃ symmetry. Replacing a whole row
preserves the field, without any such assumption on the enumeration. -/

open Set Function Filter MeasureTheory Topology MeasurableSpace
open scoped Classical ENNReal symmDiff

namespace InvariantsUniversality.PrimeExtension

noncomputable section
namespace HaarListSplice

private abbrev μ := JPCube.fairHaar

variable {Y : Type*} (g : ℕ → Cantor → Y)

/-- Compare an actual label with the first n entries of the other list. -/
private def hit (i n : ℕ) (t : Cantor) : Set Cantor :=
  {x | ∃ k : Fin n, g i (bitShift t x) = g k x}

private def prefixHit (c : Y → Cantor) (i n r : ℕ) (t : Cantor) : Set Cantor :=
  {x | ∃ k : Fin n, ∀ j : Fin r, c (g i (bitShift t x)) j = c (g k x) j}

private theorem hit_eq (c : Y → Cantor) (hc : Injective c) (i n : ℕ) (t : Cantor) :
    hit g i n t = ⋂ r, prefixHit g c i n r t := by
  ext x
  rw [mem_iInter]
  constructor
  · rintro ⟨k,hk⟩ r
    exact ⟨k,fun j => congrFun (congrArg c hk) j.val⟩
  · intro h
    by_contra hn
    have b (k : Fin n) : ∃ j, c (g i (bitShift t x)) j ≠ c (g k x) j := by
      by_contra! no
      exact hn ⟨k,hc (funext no)⟩
    choose j hj using b
    obtain ⟨k,hk⟩ := h (Finset.univ.sup j + 1)
    exact hj k (hk ⟨j k,Nat.lt_succ_of_le (Finset.le_sup (f := j) (Finset.mem_univ k))⟩)

variable [MeasurableSpace Y] (mg : ∀ i, Measurable (g i))

include mg in
private theorem prefix_cont (c : Y → Cantor) (mc : Measurable c) (i n r : ℕ) :
    Continuous (fun t => μ.real (prefixHit g c i n r t)) ∧
      ∀ t, MeasurableSet (prefixHit g c i n r t) := by
  let read (k : ℕ) (x : Cantor) (j : Fin r) := c (g k x) j
  have mr (k : ℕ) : Measurable (read k) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply j.val).comp (mc.comp (mg k))
  have mh (t) : MeasurableSet (prefixHit g c i n r t) := by
    have e : prefixHit g c i n r t = ⋃ k : Fin n, {x | read i (bitShift t x) = read k x} := by
      ext x
      simp only [prefixHit,mem_ofPred_eq,mem_iUnion,funext_iff,read]
    rw [e]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_eq_fun ((mr i).comp (continuous_fixed_bitShift t).measurable) (mr k)
  refine ⟨continuous_iff_continuousAt.mpr ?_,mh⟩
  intro t
  let T : Cantor → C(Cantor,Cantor) := fun s => ⟨bitShift s,continuous_fixed_bitShift s⟩
  have ct : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T continuous_bitShift
  let S (w : Fin r → Bool) := {x | read i x = w}
  let D (w : Fin r → Bool) (s : Cantor) := (bitShift s ⁻¹' S w) ∆ (bitShift t ⁻¹' S w)
  have small (w) : Tendsto (fun s => μ.real (D w s)) (𝓝 t) (𝓝 0) := by
    have m : MeasurableSet (S w) := measurableSet_eq_fun (mr i) measurable_const
    have a := tendsto_measure_symmDiff_preimage_nhds_zero
      (ct.tendsto t) (.of_forall fun z => shift_preserving z)
      (shift_preserving t) m.nullMeasurableSet (measure_ne_top μ (S w))
    have b := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp a
    rw [ENNReal.toReal_zero] at b
    exact b
  have lim := tendsto_finsetSum Finset.univ (fun w _ => small w)
  rw [Finset.sum_const_zero] at lim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with s hs
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hs
  apply (abs_measureReal_sub_le_measureReal_symmDiff
    (mh s).nullMeasurableSet (mh t).nullMeasurableSet).trans
  apply le_trans _ (measureReal_iUnion_fintype_le (fun w => D w s))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have ne : read i (bitShift s x) ≠ read i (bitShift t x) := by
    intro h
    have e : x ∈ prefixHit g c i n r s ↔ x ∈ prefixHit g c i n r t :=
      exists_congr fun k => forall_congr' fun j => iff_of_eq (congrArg
        (fun v => v = read k x j) (congrFun h j))
    exact (Set.mem_symmDiff.mp hx).elim (fun b => b.2 (e.mp b.1)) (fun b => b.2 (e.mpr b.1))
  exact mem_iUnion.mpr ⟨read i (bitShift s x),Set.mem_symmDiff.mpr (.inl ⟨rfl,ne.symm⟩)⟩

variable [StandardBorelSpace Y]

include mg in
private theorem hit_closed (i n : ℕ) (q : ℝ) :
    IsClosed {t | q ≤ μ.real (hit g i n t)} := by
  obtain ⟨c,mc,hc⟩ := measurable_injection_nat_bool_of_countablySeparated Y
  have e : {t | q ≤ μ.real (hit g i n t)} =
      ⋂ r, {t | q ≤ μ.real (prefixHit g c i n r t)} := by
    ext t
    rw [mem_iInter]
    simp only [mem_ofPred_eq, hit_eq g c hc]
    constructor
    · exact fun h r => h.trans (measureReal_mono (iInter_subset _ r))
    · intro h
      let A (r : ℕ) := prefixHit g c i n r t
      have anti : Antitone A := by
        rintro a b hab x ⟨k,hk⟩
        exact ⟨k,fun j => hk (Fin.castLE hab j)⟩
      have ha : Tendsto (fun r => μ (A r)) atTop (𝓝 (μ (⋂ r, A r))) :=
        tendsto_measure_iInter_atTop (fun r =>
          ((prefix_cont g mg c mc i n r).2 t).nullMeasurableSet)
          anti ⟨0,measure_ne_top _ _⟩
      exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ha) (.of_forall h)
  rw [e]
  exact isClosed_iInter fun r => isClosed_le continuous_const (prefix_cont g mg c mc i n r).1

/-- Only finitely many individual bits, even in the flattened row. -/
private def approx (t : Cantor) (d : ℕ → ℕ) : Cantor :=
  fun j => if j < d (jpRow j) then t j else false

private theorem approx_cont (t : Cantor) : Continuous (approx t) :=
  continuous_pi fun j =>
    (continuous_of_discreteTopology :
      Continuous (fun k : ℕ => if j < k then t j else false)).comp
        (continuous_apply (jpRow j))

variable (hrows : ∀ x y : Cantor, (∀ n, {i : ℕ | jpRow i = n ∧ i ∈ bitsDiff x y}.Finite) →
    Set.range (fun k => g k x) = Set.range (fun k => g k y))

include mg hrows in
private theorem capture (i : ℕ) (t : Cantor) (q : ℝ) (hq : q < 1) :
    ∃ (k n : ℕ) (w : Cantor), (∀ j, k ≤ jpRow j → w j = t j) ∧
      q ≤ μ.real (hit g i n w) := by
  let F (n : ℕ) := {d : ℕ → ℕ | q ≤ μ.real (hit g i n (approx t d))}
  have closed (n) : IsClosed (F n) := (hit_closed g mg i n q).preimage (approx_cont t)
  have cover : (⋃ n,F n) = univ := by
    apply eq_univ_of_forall
    intro d
    let A (n : ℕ) := hit g i n (approx t d)
    have hA : Monotone A := by
      rintro a b hab x ⟨k,hk⟩
      exact ⟨Fin.castLE hab k,hk⟩
    have full : (⋃ n,A n) = univ := by
      apply eq_univ_of_forall
      intro x
      have hr : ∀ n, {j : ℕ | jpRow j = n ∧ j ∈ bitsDiff x (bitShift (approx t d) x)}.Finite := by
        intro n
        apply (Set.finite_Iio (d n)).subset
        rintro j ⟨hj,hd⟩
        change j < d n
        by_contra hn
        apply hd
        simp [bitShift,approx,hj,hn]
      have h : g i (bitShift (approx t d) x) ∈ Set.range (fun j => g j x) := by
        rw [hrows _ _ hr]
        exact ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := h
      exact mem_iUnion.mpr ⟨j+1,⟨j,Nat.lt_succ_self _⟩,hj.symm⟩
    have h := tendsto_measure_iUnion_atTop (μ := μ) hA
    rw [full,measure_univ] at h
    have h' : Tendsto (fun n => μ.real (A n)) atTop (𝓝 1) := by
      simpa only [ENNReal.toReal_one,comp_def,Measure.real] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
    obtain ⟨n,hn⟩ := (h'.eventually (lt_mem_nhds hq)).exists
    exact mem_iUnion.mpr ⟨n,le_of_lt hn⟩
  obtain ⟨n,u,hu⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨_,⟨z,k,rfl⟩,_,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
      hu isOpen_interior
  let d (m j : ℕ) := if j < k then z j else m
  let w (j : ℕ) := if jpRow j < k then approx t z j else t j
  refine ⟨k,n,w,fun j hj => ite_eq_right (not_lt.mpr hj),?_⟩
  have tend : Tendsto (fun m => approx t (d m)) atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with m hm
    by_cases h : jpRow j < k <;> simp [d,w,approx,h,hm]
  apply (hit_closed g mg i n q).mem_of_tendsto tend
  apply Eventually.of_forall
  intro m
  have hd : d m ∈ PiNat.cylinder z k :=
    PiNat.mem_cylinder_iff.mpr fun j hj => ite_eq_left hj
  exact (show d m ∈ F n from interior_subset (sub hd))

end HaarListSplice

variable {Y : Type*} (P : Cantor → Set Y)

private theorem field_same_off_head
    (inv : ∀ n x y, P x = P (rawRowSplice (boolCode {n}) y x))
    (k : ℕ) (x y : Cantor) (agree : ∀ j, k ≤ jpRow j → x j = y j) :
    P x = P y := by
  induction k generalizing x y with
  | zero => rw [show x = y from funext fun j => agree j (Nat.zero_le _)]
  | succ k ih =>
    rw [inv k x y]
    apply ih
    intro j hj
    by_cases he : jpRow j = k
    · simp [rawRowSplice,boolCode,he]
    · simp [rawRowSplice,boolCode,he,agree j (by omega)]

variable [MeasurableSpace Y] [StandardBorelSpace Y]
    (m : MeasurableSet {p : Cantor × Y | p.2 ∈ P p.1})
    (inv : ∀ n x y, P x = P (rawRowSplice (boolCode {n}) y x))
    (g : ℕ → Cantor → Y) (mg : ∀ i, Measurable (g i))
    (sub : ∀ x i, g i x ∈ P x)
    (hrows : ∀ x y : Cantor, (∀ n, {i : ℕ | jpRow i = n ∧ i ∈ bitsDiff x y}.Finite) →
      Set.range (fun k => g k x) = Set.range (fun k => g k y))

include m inv mg sub hrows

private theorem field_after_shift (i : ℕ) (t : Cantor) :
    ∀ᵐ x ∂JPCube.fairHaar, g i x ∈ P (bitShift t x) := by
  let μ := JPCube.fairHaar
  let S := {x | g i x ∈ P (bitShift t x)}
  have ms : MeasurableSet S := m.preimage
    ((continuous_fixed_bitShift t).measurable.prodMk (mg i))
  have bound : 1 ≤ μ.real S := by
    apply le_of_forall_lt
    intro q hq
    obtain ⟨q',hqq,hq'⟩ := exists_between hq
    obtain ⟨k,n,w,hw,hit⟩ := HaarListSplice.capture g mg hrows i t q' hq'
    apply lt_of_lt_of_le hqq
    have he : μ.real (bitShift w ⁻¹' S) = μ.real S :=
      congrArg ENNReal.toReal ((shift_preserving w).measure_preimage ms.nullMeasurableSet)
    rw [← he]
    apply hit.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro x ⟨j,hj⟩
    change g i (bitShift w x) ∈ P (bitShift t (bitShift w x))
    have agree : ∀ m, k ≤ jpRow m → x m = bitShift t (bitShift w x) m := by
      intro m hm
      rw [← bitShift_assoc]
      simp [bitShift,hw m hm]
    rw [← field_same_off_head P inv k x _ agree,hj]
    exact sub x j
  change S ∈ ae μ
  rw [mem_ae_iff,← measureReal_eq_zero_iff]
  have total := measureReal_add_measureReal_compl (μ := μ) ms
  rw [probReal_univ] at total
  have non := measureReal_nonneg (μ := μ) (s := Sᶜ)
  linarith

/-- On one conull set of independent pairs, every enumerated member at
the first parameter belongs to the field at the second. -/
theorem haar_list_splice_pair :
    ∀ᵐ p ∂fairPair, ∀ i, g i p.1 ∈ P p.2 := by
  apply eventually_countable_forall.mpr
  intro i
  let S := {p : CantorPair | g i p.2 ∈ P (bitShift p.1 p.2)}
  have ms : MeasurableSet S :=
    m.preimage (continuous_bitShift.measurable.prodMk ((mg i).comp measurable_snd))
  have hs : ∀ᵐ p ∂fairPair, p ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae ms).mpr
    exact Eventually.of_forall (field_after_shift P m inv g mg sub hrows i)
  have h : ∀ᵐ p ∂fairPair, g i p.2 ∈ P p.1 := by
    filter_upwards [fairPair_rawShear_ae ms hs] with p hp
    change g i p.2 ∈ P (bitShift (bitShift p.2 p.1) p.2) at hp
    rwa [bitShift_comm _ p.2,bitShift_twice] at hp
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h

/-- The fixed answer for the Kσ branch of §18.6.1 after taking a Borel
E₃-invariant list of members, with arbitrary standard Borel labels. -/
theorem haar_list_splice :
    ∃ y, ∀ᵐ x ∂JPCube.fairHaar, y ∈ P x := by
  have h : ∀ᵐ p ∂fairPair, g 0 p.1 ∈ P p.2 :=
    (haar_list_splice_pair P m inv g mg sub hrows).mono (fun _ hp => hp 0)
  have ms : MeasurableSet {p : CantorPair | g 0 p.1 ∈ P p.2} :=
    m.preimage (measurable_snd.prodMk ((mg 0).comp measurable_fst))
  obtain ⟨z,hz⟩ := ((Measure.ae_prod_iff_ae_ae ms).mp h).exists
  exact ⟨g 0 z,hz⟩

#print axioms haar_list_splice_pair
#print axioms haar_list_splice

end
end InvariantsUniversality.PrimeExtension
