import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable

/-! The Baire property of analytic sets. The classification relation itself need
not be Borel. Only the graph of agreement with a *specified* isomorphism needs
to be Borel before projection. -/
open Set Function Filter Topology TopologicalSpace MeasureTheory PiNat
namespace InvariantsUniversality.ShaniFilter

variable {A : Type*} [TopologicalSpace A]

/-- Points at which a set is nonmeagre in every neighborhood. -/
private def supportCat (s : Set A) :=
  {x | ∀ u : Set A, IsOpen u → x ∈ u → ¬ IsMeagre (s ∩ u)}

private lemma supportClosed (s : Set A) : IsClosed (supportCat s) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  change ¬ ∀ u : Set A, IsOpen u → x ∈ u → ¬ IsMeagre (s ∩ u) at hx
  push Not at hx
  obtain ⟨u, ho, hu, hm⟩ := hx
  exact ⟨u, fun _ h h' => h' u ho h hm, ho, hu⟩

variable [SecondCountableTopology A]

private lemma supportCover (s : Set A) : ∀ᵇ x, x ∈ s → x ∈ supportCat s := by
  have H : ∀ᵇ x, ∀ b ∈ countableBasis A, IsMeagre (s ∩ b) → x ∉ s ∩ b := by
    apply (eventually_countable_ball (countable_countableBasis A)).mpr
    intro b _
    by_cases hm : IsMeagre (s ∩ b)
    · exact (show ∀ᵇ x, x ∉ s ∩ b from hm).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hm h).elim
  filter_upwards [H] with x hx hxs u ho hu hm
  obtain ⟨b, hb, hx', hsub⟩ := (isBasis_countableBasis A).exists_subset_of_mem_open hu ho
  exact hx b hb (hm.mono (inter_subset_inter_right s hsub)) ⟨hxs, hx'⟩

/-- Away from a meagre set, support of a union implies support of some piece. -/
private lemma supportSplit (s : ℕ → Set A) :
    ∀ᵇ x, x ∈ supportCat (⋃ i, s i) → ∃ i, x ∈ supportCat (s i) := by
  have bp : BaireMeasurableSet (⋃ i, supportCat (s i)) :=
    .iUnion fun i => (supportClosed (s i)).isOpen_compl.baireMeasurableSet.of_compl
  obtain ⟨u, hu, he⟩ := bp.residualEq_isOpen
  have incl : ∀ᵇ x, x ∈ ⋃ i, s i → x ∈ u := by
    filter_upwards [he.mem_iff, eventually_countable_forall.mpr (fun i => supportCover (s i))]
      with x hx hxs h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hx.mp (mem_iUnion.mpr ⟨i, hxs i hi⟩)
  filter_upwards [he.mem_iff, (closure_residualEq hu.isLocallyClosed).mem_iff] with x hx hc h
  apply mem_iUnion.mp (hx.mpr (hc.mp ?_))
  by_contra hn
  apply h _ isClosed_closure.isOpen_compl hn
  exact incl.mono fun _ h' hh => hh.2 (subset_closure (h' hh.1))

private lemma supportBranches (f : (ℕ → ℕ) → A) :
    ∀ᵇ y, ∀ n (x : ℕ → ℕ), y ∈ supportCat (f '' cylinder x n) →
      ∃ z ∈ cylinder x n, y ∈ supportCat (f '' cylinder z (n+1)) := by
  refine eventually_countable_forall.mpr fun n => ?_
  have ct : (range fun x : ℕ → ℕ => cylinder x n).Countable := by
    apply (countable_range fun l : List ℕ => {z : ℕ → ℕ | res z n = l}).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (cylinder_eq_res x n).symm⟩
  have h : ∀ᵇ y, ∀ t ∈ range (fun x : ℕ → ℕ => cylinder x n), y ∈ supportCat (f '' t) →
      ∃ z ∈ t, y ∈ supportCat (f '' cylinder z (n+1)) := by
    apply (eventually_countable_ball ct).mpr
    rintro _ ⟨x, rfl⟩
    have H := supportSplit (fun k => f '' cylinder (update x n k) (n+1))
    rw [← image_iUnion, iUnion_cylinder_update x n] at H
    filter_upwards [H] with y hy h'
    obtain ⟨k, hk⟩ := hy h'
    exact ⟨_, update_mem_cylinder x n k, hk⟩
  exact h.mono fun _ hy x => hy _ (mem_range_self x)

omit [SecondCountableTopology A] in
private lemma supportRange [T2Space A] {f : (ℕ → ℕ) → A} (hf : Continuous f) {y : A}
    (h : ∀ n (x : ℕ → ℕ), y ∈ supportCat (f '' cylinder x n) →
      ∃ z ∈ cylinder x n, y ∈ supportCat (f '' cylinder z (n+1)))
    (hy : y ∈ supportCat (range f)) : y ∈ range f := by
  choose! F hF hG using h
  let p : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0) F
  have hp (n : ℕ) : y ∈ supportCat (f '' cylinder (p n) n) := by
    induction n with
    | zero => simpa only [cylinder_zero, image_univ] using hy
    | succ n ih => exact hG n (p n) ih
  let x : ℕ → ℕ := fun i => p (i+1) i
  have eq (i n : ℕ) (hi : i + 1 ≤ n) : p n i = x i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hF n (p n) (hp n)) i hn).trans ih
  refine ⟨x, ?_⟩
  by_contra ne
  obtain ⟨u, v, ho, hv, hu, hyv, dis⟩ := t2_separation ne
  obtain ⟨_, ⟨z,n,rfl⟩, hz, sub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show x ∈ f ⁻¹' u from hu) (ho.preimage hf)
  have hx : p n ∈ cylinder x n := fun i hi => eq i n hi
  rw [← mem_cylinder_iff_eq.mp hz, ← mem_cylinder_iff_eq.mp hx] at sub
  obtain ⟨_, ⟨w, hw, rfl⟩, hwv⟩ := nonempty_of_not_isMeagre (hp n v hv hyv)
  exact disjoint_left.mp dis (sub hw) hwv

theorem analytic_baire [T2Space A] {s : Set A} (hs : AnalyticSet s) :
    BaireMeasurableSet s := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact isOpen_empty.baireMeasurableSet
  apply (supportClosed (range f)).isOpen_compl.baireMeasurableSet.of_compl.congr
  rw [eventuallyEqSet_iff]
  filter_upwards [supportBranches f, supportCover (range f)] with y h h'
  exact ⟨supportRange hf h, h'⟩

end InvariantsUniversality.ShaniFilter
