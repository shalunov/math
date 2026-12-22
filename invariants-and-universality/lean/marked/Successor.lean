module

public import Cuts

@[expose] public section

open Set MeasureTheory Function

namespace InvariantsUniversality.HKLSuccessor

open HKLColoring HKLTerminal

noncomputable def oddBits
    {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) (x : X) (k : ℕ) : Bool := by
  classical
  exact if x ∈ cuts.odd k then true else false

theorem oddBits_true
    {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) (x : X) (k : ℕ) :
    oddBits cuts x k = true ↔ x ∈ cuts.odd k := by
  classical
  by_cases h : x ∈ cuts.odd k <;> simp [oddBits,h]

theorem measurable_oddBits
    {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) :
    Measurable (oddBits cuts) := by
  classical
  exact measurable_pi_iff.mpr fun k =>
    (show Measurable (fun x : X => if x ∈ cuts.odd k then true else false) from
      Measurable.ite (cuts.oddBorel k) measurable_const measurable_const)

noncomputable def refined {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) : Setoid X :=
  old.coarse ⊓ Setoid.ker (oddBits cuts)

theorem refined_iff {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) (x y : X) :
    refined cuts x y ↔ old.coarse x y ∧ oddBits cuts x = oddBits cuts y := Iff.rfl

theorem refined_le {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) : refined cuts ≤ old.coarse :=
  inf_le_left

/-- Miller Lemma 9: cutting by all odd separator bits preserves containment
of E, while the refinement remains below the old smooth comparison. -/
theorem E_le_refined {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) : E ≤ refined cuts := by
  classical
  intro x y h
  refine ⟨old.coarsens h,funext fun k => ?_⟩
  have he : x ∈ cuts.odd k ↔ y ∈ cuts.odd k :=
    ⟨fun hx => cuts.oddInvariant k x hx y h,
     fun hy => cuts.oddInvariant k y hy x (E.symm h)⟩
  simp only [oddBits,he]

theorem smooth_refined {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) : Smooth (refined cuts) := by
  classical
  let K := Setoid.ker (oddBits cuts)
  have hK : Smooth K := ⟨oddBits cuts,measurable_oddBits cuts,fun _ _ => Iff.rfl⟩
  let family (n : ℕ) := if n = 0 then old.coarse else K
  have hfa (n : ℕ) : Smooth (family n) := by
    by_cases hn : n = 0
    · simpa [family,hn] using old.smooth
    · simpa [family,hn] using hK
  obtain ⟨f,hf,hs⟩ := measurable_classifier_countable_intersection family hfa
  refine ⟨f,hf, fun x y => (hs x y).trans ?_⟩
  rw [refined_iff]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa [family] using h 0
    · simpa [family,K,Setoid.ker] using h 1
  · rintro ⟨h0,h1⟩ n
    by_cases hn : n = 0
    · have he : family n = old.coarse := by simp [family,hn]
      exact he.symm ▸ h0
    · have he : family n = K := by simp [family,hn]
      have hKxy : K x y := h1
      exact he.symm ▸ hKxy

theorem rawTerminal_preserved
    {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) (a : ApproxIndex)
    (ht : IsTerminal D old.coarse old.live a) :
    IsTerminal D (refined cuts) (liveAfter old.live cuts.even) a := by
  intro q hstep l hl
  exact ht q hstep l (hl.weaken (refined_le cuts) (liveAfter_subset _ _))

/-- Miller Lemma 10, with both actual cuts supplied by the same global
choice. Every immediately terminal child forces its parent terminal at the
next stage. -/
theorem rawTerminal_parent_of_all_children
    {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum) (henum : Surjective enum)
    {n : ℕ} {p : Global n}
    (hchildren : ∀ q : Global (n+1), OneStep p q → Terminal D q old.coarse old.live) :
    Terminal D p (refined cuts) (liveAfter old.live cuts.even) := by
  apply terminal_parent_of_pruned_terminal_children (refined_le cuts)
    (liveAfter_subset _ _) hchildren
  · intro hn q hq
    obtain ⟨k,hk⟩ := henum ⟨n+1,q⟩
    have hp : (enum k).1 % 2 = 0 := by rw [hk]; exact hn
    have hqt : IsTerminal D old.coarse old.live (enum k) := by rw [hk]; exact hq
    have hCov := cuts.evenCover k hp hqt
    rw [hk] at hCov
    exact Set.disjoint_left.mpr fun x hx hY => hY.2 (mem_iUnion.mpr ⟨k,hCov hx⟩)
  · intro hn q hq x hx y hy hxy
    obtain ⟨k,hk⟩ := henum ⟨n+1,q⟩
    have hp : (enum k).1 % 2 ≠ 0 := by rw [hk]; exact hn
    have hqt : IsTerminal D old.coarse old.live (enum k) := by rw [hk]; exact hq
    have hCov := cuts.oddCover k hp hqt
    have hAvoid := cuts.oddAvoid k hp hqt
    rw [hk] at hCov hAvoid
    have hxB : x ∈ cuts.odd k := hCov hx
    have hyB : y ∈ cuts.odd k :=
      (oddBits_true cuts y k).mp
        ((congrFun ((refined_iff cuts x y).mp hxy).2 k).symm.trans
          ((oddBits_true cuts x k).mpr hxB))
    exact Set.disjoint_left.mp hAvoid hyB hy

/-- State update for ANY realization of the cumulative palette. The graph
restriction is weakened only along the already-proved refinement. -/
noncomputable def stateAfter
    {X C K : Type*} [MeasurableSpace X] [MeasurableSpace C] [MeasurableSpace K] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (cuts : Cuts D old enum)
    (color : Coloring (C := K) (graphOf old.coarse ∩ G) (liveAfter old.live cuts.even)ᶜ) :
    State (C := K) E G where
  coarse := refined cuts
  live := liveAfter old.live cuts.even
  coarsens := E_le_refined cuts
  smooth := smooth_refined cuts
  liveBorel := old.liveBorel.diff (MeasurableSet.iUnion cuts.evenBorel)
  color := ⟨color.value,color.measurable_value,
    fun x y he => color.proper x y ⟨refined_le cuts he.1,he.2⟩⟩

/-- Complete successor data with the exact selected cuts and the cumulative
color. The successor state is obtained by stateAfter, so it remains available
with either a tagged palette or a fixed palette preserving the old values. -/
structure Successor {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (D : Diagram X) {E : Setoid X} {G : Set (X × X)}
    (old : State (C := C) E G) (enum : ℕ → ApproxIndex) where
  cuts : Cuts D old enum
  colorStep : Cumulative cuts.even old.color

theorem exists_successor {X C : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C]
    {D : Diagram X} {E : Setoid X} {G : Set (X × X)}
    (P : Context D E G) (old : State (C := C) E G) (enum : ℕ → ApproxIndex) :
    Nonempty (Successor D old enum) := by
  obtain ⟨cuts⟩ := exists_cuts P old enum
  obtain ⟨col⟩ := exists_cumulative_coloring old.liveBorel cuts.even cuts.evenBorel
    cuts.evenIndependent old.color
  exact ⟨⟨cuts,col⟩⟩

noncomputable def Successor.nextState
    {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (step : Successor D old enum) : State (C := C ⊕ ℕ) E G :=
  stateAfter step.cuts step.colorStep.next

/-- The least fresh color is necessarily an active even terminal cut. -/
theorem Successor.fresh_active
    {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {D : Diagram X}
    {E : Setoid X} {G : Set (X × X)} {old : State (C := C) E G}
    {enum : ℕ → ApproxIndex} (step : Successor D old enum)
    (x : ↥(step.nextState.liveᶜ)) (h : x.val ∈ old.live) :
    ∃ k, step.nextState.color.value x = Sum.inr k ∧
      (enum k).1 % 2 = 0 ∧ IsTerminal D old.coarse old.live (enum k) ∧
      x.val ∈ step.cuts.even k ∧ ∀ m < k, x.val ∉ step.cuts.even m := by
  obtain ⟨k,hk,hmin,hcol⟩ := step.colorStep.freshExact x h
  have hactive : (enum k).1 % 2 = 0 ∧ IsTerminal D old.coarse old.live (enum k) := by
    by_contra h
    rw [step.cuts.evenInactive k h] at hk
    exact hk
  exact ⟨k,hcol,hactive.1,hactive.2,hk,hmin⟩

end InvariantsUniversality.HKLSuccessor

end

