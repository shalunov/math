module

public import Transition

@[expose] public section

open Set MeasureTheory Function

namespace InvariantsUniversality.HKLSuccessor

open HKLColoring HKLTerminal

/-- Coherence in one fixed palette along a decreasing chain of live sets
and smooth coarsenings. The color value is preserved, not just reflected. -/
structure Chain {I X C : Type*} [Preorder I] [MeasurableSpace X] [MeasurableSpace C]
    {E : Setoid X} {G : Set (X × X)} (s : I → State (C := C) E G) : Prop where
  coarseAntitone : Antitone (fun i => (s i).coarse)
  liveAntitone : Antitone (fun i => (s i).live)
  colorCoherent : ∀ {i j}, (h : i ≤ j) → ∀ x : ↥((s i).liveᶜ),
    (s j).color.value ⟨x.val,fun hx => x.property (liveAntitone h hx)⟩ =
      (s i).color.value x

def chainCoarse {I X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {E : Setoid X} {G : Set (X × X)} (s : I → State (C := C) E G) : Setoid X where
  r x y := ∀ i, (s i).coarse x y
  iseqv := ⟨fun x i => (s i).coarse.refl x,
    fun h i => (s i).coarse.symm (h i),
    fun h h' i => (s i).coarse.trans (h i) (h' i)⟩

def chainLive {I X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {E : Setoid X} {G : Set (X × X)} (s : I → State (C := C) E G) : Set X :=
  ⋂ i, (s i).live

theorem chainLive_subset {I X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {E : Setoid X} {G : Set (X × X)} (s : I → State (C := C) E G) (i : I) :
    chainLive s ⊆ (s i).live := iInter_subset _ i

/-- The countable limit stage in a fixed palette. The supplied enumeration
need not be increasing. A least enumeration hit yields a Borel color, and
coherence forces the result to equal every already-assigned color. No
transfinite recursion is invoked. -/
theorem exists_countable_chain_limit
    {I X C : Type*} [LinearOrder I] [MeasurableSpace X] [MeasurableSpace C]
    {E : Setoid X} {G : Set (X × X)} (s : I → State (C := C) E G)
    (hs : Chain s) {enum : ℕ → I} (henum : Surjective enum) :
    ∃ state : State (C := C) E G,
      state.coarse = chainCoarse s ∧
      ∃ hLive : state.live = chainLive s,
        ∀ i, ∀ x : ↥((s i).liveᶜ),
          state.color.value ⟨x.val,fun hx => x.property
            (chainLive_subset s i (hLive ▸ hx))⟩ = (s i).color.value x := by
  classical
  have hIC : Countable I := henum.countable
  let Y := chainLive s
  have hY : MeasurableSet Y := MeasurableSet.iInter fun i => (s i).liveBorel
  have found (x : ↥(Yᶜ)) : ∃ n, x.val ∉ (s (enum n)).live := by
    by_contra! hn
    apply x.property
    exact mem_iInter.mpr fun i => by
      obtain ⟨n,rfl⟩ := henum i
      exact hn n
  let first (x : ↥(Yᶜ)) : ℕ := Nat.find (found x)
  have hFirst : Measurable first :=
    measurable_find found (fun n => (s (enum n)).liveBorel.compl.preimage measurable_subtype_coe)
  let Part (n : ℕ) : Set ↥(Yᶜ) := first ⁻¹' {n}
  have hPart (n : ℕ) : MeasurableSet (Part n) := hFirst (measurableSet_singleton n)
  have hAll : ⋃ n, Part n = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨first x,rfl⟩
  have inOld (n : ℕ) (x : Part n) : x.val.val ∉ (s (enum n)).live := by
    have h := Nat.find_spec (found x.val)
    change x.val.val ∉ (s (enum (first x.val))).live at h
    rw [show first x.val = n from x.property] at h
    exact h
  let piece (n : ℕ) (x : Part n) : C := (s (enum n)).color.value ⟨x.val.val,inOld n x⟩
  have hPieceM (n : ℕ) : Measurable (piece n) :=
    (s (enum n)).color.measurable_value.comp ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk)
  have hAgree (i j : ℕ) (x : ↥(Yᶜ)) (hi : x ∈ Part i) (hj : x ∈ Part j) :
      piece i ⟨x,hi⟩ = piece j ⟨x,hj⟩ := by
    have he : i = j := (show first x = i from hi).symm.trans (show first x = j from hj)
    cases he
    rfl
  let color : ↥(Yᶜ) → C := liftCover Part piece hAgree hAll
  have hcM : Measurable color := measurable_liftCover Part hPart piece hPieceM hAgree hAll
  have atHit (x : ↥(Yᶜ)) :
      color x = (s (enum (first x))).color.value ⟨x.val,Nat.find_spec (found x)⟩ :=
    liftCover_of_mem (show x ∈ Part (first x) from rfl)
  have correct (x : ↥(Yᶜ)) (i : I) (hi : x.val ∉ (s i).live) :
      color x = (s i).color.value ⟨x.val,hi⟩ := by
    let j := enum (first x)
    have hj : x.val ∉ (s j).live := Nat.find_spec (found x)
    rcases le_total j i with h | h
    · exact (atHit x).trans (hs.colorCoherent h ⟨x.val,hj⟩).symm
    · exact (atHit x).trans (hs.colorCoherent h ⟨x.val,hi⟩)
  have proper : ∀ x y : ↥(Yᶜ), (x.val,y.val) ∈ graphOf (chainCoarse s) ∩ G →
      color x ≠ color y := by
    intro x y hxy he
    let i := enum (first x)
    let j := enum (first y)
    let k := max i j
    have hx : x.val ∉ (s k).live := fun hx =>
      Nat.find_spec (found x) (hs.liveAntitone (le_max_left i j) hx)
    have hy : y.val ∉ (s k).live := fun hy =>
      Nat.find_spec (found y) (hs.liveAntitone (le_max_right i j) hy)
    exact (s k).color.proper ⟨x.val,hx⟩ ⟨y.val,hy⟩ ⟨hxy.1 k,hxy.2⟩
      ((correct x k hx).symm.trans (he.trans (correct y k hy)))
  have hSmooth : Smooth (chainCoarse s) := by
    obtain ⟨f,hf,hsep⟩ := measurable_classifier_countable_intersection
      (fun n => (s (enum n)).coarse) (fun n => (s (enum n)).smooth)
    refine ⟨f,hf,fun x y => (hsep x y).trans ⟨?_,?_⟩⟩
    · intro h i
      obtain ⟨n,rfl⟩ := henum i
      exact h n
    · exact fun h n => h (enum n)
  let state : State (C := C) E G :=
    ⟨chainCoarse s,Y,fun _ _ he i => (s i).coarsens he,hSmooth,hY,⟨color,hcM,proper⟩⟩
  refine ⟨state,rfl,rfl,?_⟩
  intro i x
  exact correct ⟨x.val,fun hx => x.property (chainLive_subset s i hx)⟩ i x.property

/-- No local witness lost at an earlier stage can reappear at a countable
limit. This does not assert at which countable stage stability is reached. -/
theorem terminal_at_chain_intersection {I X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {E : Setoid X} {G : Set (X × X)} (s : I → State (C := C) E G)
    {D : Diagram X} {n : ℕ} {p : Global n} (i : I)
    (h : Terminal D p (s i).coarse (s i).live) :
    Terminal D p (chainCoarse s) (chainLive s) := by
  intro q hstep l hl
  exact h q hstep l (hl.weaken (fun _ _ hxy => hxy i) (chainLive_subset s i))

end InvariantsUniversality.HKLSuccessor

end

