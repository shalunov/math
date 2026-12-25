import IUPrintedDiffuse743NativePrimeControls
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

open Set Function Filter MeasureTheory Topology
open scoped Classical ENNReal symmDiff
namespace InvariantsUniversality.PrimeExtension

noncomputable section

private abbrev μ := JPCube.fairHaar

private theorem rowShift_inter_cont {S B : Set Cantor}
    (ms : MeasurableSet S) (mb : MeasurableSet B) :
    Continuous (fun t => μ.real (B ∩ (bitShift t ⁻¹' S))) := by
  let T : Cantor → C(Cantor,Cantor) := fun t => ⟨bitShift t, continuous_fixed_bitShift t⟩
  have c : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T continuous_bitShift
  have m (t : Cantor) := (continuous_fixed_bitShift t).measurable ms
  apply continuous_iff_continuousAt.mpr
  intro t
  have a := tendsto_measure_symmDiff_preimage_nhds_zero
    (c.tendsto t) (.of_forall fun z => shift_preserving z)
    (shift_preserving t) ms.nullMeasurableSet (measure_ne_top μ S)
  have b : Tendsto (fun z => μ.real ((bitShift z ⁻¹' S) ∆ (bitShift t ⁻¹' S))) (𝓝 t) (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp a
    rw [ENNReal.toReal_zero] at h
    exact h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [b.eventually (gt_mem_nhds hε)] with z hz
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hz
  apply (abs_measureReal_sub_le_measureReal_symmDiff
    (mb.inter (m z)).nullMeasurableSet (mb.inter (m t)).nullMeasurableSet).trans
  rw [← Set.inter_symmDiff_distrib_left]
  exact measureReal_mono inter_subset_right

variable (g : ℕ → Cantor → Cantor) (mg : ∀ i, Measurable (g i))

private def rowPrefixHit (i n r : ℕ) (t : Cantor) : Set Cantor :=
  {x | ∃ k : Fin n, ∀ j : Fin r, g i (bitShift t x) j = g k x j}

private def rowHit (i n : ℕ) (t : Cantor) : Set Cantor :=
  {x | ∃ k : Fin n, g i (bitShift t x) = g k x}

include mg in
private theorem rowPrefixHit_cont (i n r : ℕ) :
    Continuous (fun t => μ.real (rowPrefixHit g i n r t)) ∧
    ∀ t, MeasurableSet (rowPrefixHit g i n r t) := by
  let read (k : ℕ) (x : Cantor) (j : Fin r) := g k x j
  have mr (k : ℕ) : Measurable (read k) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply j.val).comp (mg k)
  let B (w : Fin r → Bool) := {x | ∃ k : Fin n, read k x = w}
  let S (w : Fin r → Bool) := {x | read i x = w}
  have mb (w) : MeasurableSet (B w) := by
    rw [show B w = ⋃ k : Fin n, {x | read k x = w} by ext x; simp [B]]
    exact MeasurableSet.iUnion fun k => measurableSet_eq_fun (mr k) measurable_const
  have ms (w) : MeasurableSet (S w) := measurableSet_eq_fun (mr i) measurable_const
  let D (t : Cantor) (w : Fin r → Bool) := B w ∩ (bitShift t ⁻¹' S w)
  have md (t w) : MeasurableSet (D t w) :=
    (mb w).inter ((continuous_fixed_bitShift t).measurable (ms w))
  have e (t) : rowPrefixHit g i n r t = ⋃ w, D t w := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨read k x,⟨k,rfl⟩,funext hk⟩
    · rintro ⟨w,⟨k,hk⟩,h⟩
      exact ⟨k,fun j => congrFun ((show read i (bitShift t x) = w from h).trans hk.symm) j⟩
  have d (t) : Pairwise (Disjoint on D t) := by
    intro w v h
    exact disjoint_left.mpr fun _ hx hy => h
      ((show read i (bitShift t _) = w from hx.2).symm.trans hy.2)
  simp_rw [e]
  constructor
  · simp_rw [fun t => measureReal_iUnion_fintype (μ := μ) (d t) (md t) (fun _ => measure_ne_top _ _)]
    exact continuous_finsetSum _ fun w _ => rowShift_inter_cont (ms w) (mb w)
  · exact fun t => MeasurableSet.iUnion (md t)

private theorem rowHit_eq (i n : ℕ) (t : Cantor) :
    rowHit g i n t = ⋂ r, rowPrefixHit g i n r t := by
  ext x
  rw [mem_iInter]
  constructor
  · rintro ⟨k,hk⟩ r
    exact ⟨k,fun j => congrFun hk j.val⟩
  · intro h
    by_contra hn
    have b (k : Fin n) : ∃ j, g i (bitShift t x) j ≠ g k x j := by
      by_contra! no
      exact hn ⟨k,funext no⟩
    choose j hj using b
    obtain ⟨k,hk⟩ := h (Finset.univ.sup j + 1)
    exact hj k (hk ⟨j k,Nat.lt_succ_of_le (Finset.le_sup (f := j) (Finset.mem_univ k))⟩)

include mg in
private theorem rowHit_closed (i n : ℕ) (q : ℝ) :
    IsClosed {t | q ≤ μ.real (rowHit g i n t)} := by
  have e : {t | q ≤ μ.real (rowHit g i n t)} =
      ⋂ r, {t | q ≤ μ.real (rowPrefixHit g i n r t)} := by
    ext t
    rw [mem_iInter]
    simp only [mem_ofPred_eq, rowHit_eq]
    constructor
    · exact fun h r => h.trans (measureReal_mono (iInter_subset _ r))
    · intro h
      let A (r : ℕ) := rowPrefixHit g i n r t
      have anti : Antitone A := by
        rintro a b hab x ⟨k,hk⟩
        exact ⟨k, fun j => hk (Fin.castLE hab j)⟩
      have ha : Tendsto (fun r => μ (A r)) atTop (𝓝 (μ (⋂ r, A r))) :=
        tendsto_measure_iInter_atTop (fun r =>
          ((rowPrefixHit_cont g mg i n r).2 t).nullMeasurableSet)
          anti ⟨0,measure_ne_top _ _⟩
      exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ha) (.of_forall h)
  rw [e]
  exact isClosed_iInter fun r => isClosed_le continuous_const (rowPrefixHit_cont g mg i n r).1

private def rowApprox (t : Cantor) (d : ℕ → ℕ) : Cantor :=
  fun j => if (jpColumn j).2 < d (jpRow j) then t j else false

private theorem rowApprox_cont (t : Cantor) : Continuous (rowApprox t) :=
  continuous_pi fun j =>
    (continuous_of_discreteTopology :
      Continuous (fun k : ℕ => if (jpColumn j).2 < k then t j else false)).comp
        (continuous_apply (jpRow j))

variable (hrows : ∀ x y : Cantor, (∀ n, (rowTouches (bitsDiff x y) n).Finite) →
    Set.range (fun k => g k x) = Set.range (fun k => g k y))
    (hsingle : ∀ n x y, Set.range (fun k => g k x) =
      Set.range (fun k => g k (rawRowSplice (boolCode {n}) y x)))

include hsingle in
private theorem haar_ignore_initial (k : ℕ) (x y : Cantor)
    (agree : ∀ j, k ≤ jpRow j → x j = y j) :
    Set.range (fun i => g i x) = Set.range (fun i => g i y) := by
  induction k generalizing x y with
  | zero => rw [show x = y from funext fun j => agree j (Nat.zero_le _)]
  | succ k ih =>
    rw [hsingle k x y]
    apply ih
    intro j hj
    by_cases he : jpRow j = k
    · simp [rawRowSplice, boolCode, he]
    · simp [rawRowSplice, boolCode, he, agree j (by omega)]

include hrows mg in
private theorem haar_row_capture (i : ℕ) (t : Cantor) (q : ℝ) (hq : q < 1) :
    ∃ (k n : ℕ) (w : Cantor), (∀ j, k ≤ jpRow j → w j = t j) ∧
      q ≤ μ.real (rowHit g i n w) := by
  let F (n : ℕ) := {d : ℕ → ℕ | q ≤ μ.real (rowHit g i n (rowApprox t d))}
  have closed (n) : IsClosed (F n) := (rowHit_closed g mg i n q).preimage (rowApprox_cont t)
  have cover : (⋃ n, F n) = univ := by
    apply eq_univ_of_forall
    intro d
    let A (n : ℕ) := rowHit g i n (rowApprox t d)
    have hA : Monotone A := by
      rintro a b hab x ⟨k,hk⟩
      exact ⟨Fin.castLE hab k,hk⟩
    have full : (⋃ n, A n) = univ := by
      apply eq_univ_of_forall
      intro x
      have hr : ∀ n, (rowTouches (bitsDiff x (bitShift (rowApprox t d) x)) n).Finite := by
        intro n
        apply (Set.finite_Iio (d n)).subset
        rintro m ⟨k,hk⟩
        change m < d n
        by_contra hn
        apply hk
        simp [bitShift,rowApprox,hn]
      have h : g i (bitShift (rowApprox t d) x) ∈ Set.range (fun j => g j x) := by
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
  let w (j : ℕ) := if jpRow j < k then rowApprox t z j else t j
  refine ⟨k,n,w,fun j hj => ite_eq_right (not_lt.mpr hj),?_⟩
  have tend : Tendsto (fun m => rowApprox t (d m)) atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (jpColumn j).2] with m hm
    by_cases h : jpRow j < k <;> simp [d,w,rowApprox,h,hm]
  apply (rowHit_closed g mg i n q).mem_of_tendsto tend
  apply Eventually.of_forall
  intro m
  have hd : d m ∈ PiNat.cylinder z k :=
    PiNat.mem_cylinder_iff.mpr fun j hj => ite_eq_left hj
  exact (show d m ∈ F n from interior_subset (sub hd))

include mg hrows hsingle in
private theorem haar_entry_survives (t : Cantor) (i : ℕ) :
    ∀ᵐ x ∂μ, g i x ∈ Set.range (fun k => g k (bitShift t x)) := by
  let S := {x | g i x ∈ Set.range (fun k => g k (bitShift t x))}
  have ms : MeasurableSet S := by
    rw [show S = ⋃ k, {x | g k (bitShift t x) = g i x} by ext x; simp [S, Set.mem_range]]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_eq_fun ((mg k).comp (continuous_fixed_bitShift t).measurable) (mg i)
  have bound : 1 ≤ μ.real S := by
    apply le_of_forall_lt
    intro q hq
    obtain ⟨q',hqq,hq'⟩ := exists_between hq
    obtain ⟨k,n,w,hw,hit⟩ := haar_row_capture g mg hrows i t q' hq'
    apply lt_of_lt_of_le hqq
    have he : μ.real (bitShift w ⁻¹' S) = μ.real S :=
      congrArg ENNReal.toReal ((shift_preserving w).measure_preimage ms.nullMeasurableSet)
    rw [← he]
    apply hit.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro x ⟨j,hj⟩
    change g i (bitShift w x) ∈ Set.range (fun l => g l (bitShift t (bitShift w x)))
    have heq : ∀ m, k ≤ jpRow m → x m = bitShift t (bitShift w x) m := by
      intro m hm
      rw [← bitShift_assoc]
      simp [bitShift,hw m hm]
    rw [← haar_ignore_initial g hsingle k x _ heq]
    exact ⟨j,hj.symm⟩
  change S ∈ ae μ
  rw [mem_ae_iff,← measureReal_eq_zero_iff]
  have total := measureReal_add_measureReal_compl (μ := μ) ms
  rw [probReal_univ] at total
  have non := measureReal_nonneg (μ := μ) (s := Sᶜ)
  linarith

private theorem rowRange_borel :
    MeasurableSet {p : (ℕ → Cantor) × (ℕ → Cantor) | Set.range p.1 = Set.range p.2} := by
  let B := {p : (ℕ → Cantor) × (ℕ → Cantor) | Set.range p.1 ⊆ Set.range p.2}
  have mb : MeasurableSet B := by
    have e : B = ⋂ i, ⋃ j, {p : (ℕ → Cantor) × (ℕ → Cantor) | p.2 j = p.1 i} := by
      ext p
      simp only [B,mem_ofPred_eq,mem_iInter,mem_iUnion]
      constructor
      · exact fun h i => h ⟨i,rfl⟩
      · rintro h _ ⟨i,rfl⟩
        exact h i
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
      measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_fst)
  have e : {p : (ℕ → Cantor) × (ℕ → Cantor) | Set.range p.1 = Set.range p.2} =
      B ∩ Prod.swap ⁻¹' B := by
    ext p
    exact Set.Subset.antisymm_iff
  rw [e]
  exact mb.inter (measurable_swap mb)

/- Erase a Borel enumeration, with arbitrary repetitions. The finite
capture on each row is taken before passing to an unrestricted shift. -/
include mg hrows hsingle in
theorem haar_row_list_erasure :
    ∃ z : Cantor, ∀ᵐ x ∂JPCube.fairHaar,
      Set.range (fun k => g k x) = Set.range (fun k => g k z) := by
  let f (x : Cantor) (i : ℕ) := g i x
  let F (a b : ℕ → Cantor) := Set.range a = Set.range b
  have mf : Measurable f := measurable_pi_iff.mpr mg
  have shifts (t : Cantor) : goodShift (ae μ) f F t := by
    have sub : ∀ᵐ x ∂μ, Set.range (f x) ⊆ Set.range (f (bitShift t x)) := by
      filter_upwards [eventually_countable_forall.mpr
        (haar_entry_survives g mg hrows hsingle t)] with x hx
      rintro _ ⟨i,rfl⟩
      exact hx i
    unfold goodShift
    filter_upwards [sub,(shift_tendsto_ae t).eventually sub] with x hx hy
    rw [bitShift_twice] at hy
    exact Set.Subset.antisymm hx hy
  obtain ⟨a,ha⟩ := full_measure_class_from_allShifts (F := F) mf rowRange_borel shifts
  obtain ⟨z,hz⟩ := ha.exists
  exact ⟨z,ha.mono fun _ hx => Eq.trans hx (Eq.symm hz)⟩

#print axioms haar_row_list_erasure

end
end InvariantsUniversality.PrimeExtension
