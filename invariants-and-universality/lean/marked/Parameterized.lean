module

public import CubeTrace

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.CubeTrace

/-- For a family of Borel sections, the set of parameters for which the
section is nonmeager in the prescribed actual cylinder. -/
def traceParameters {P : Type*} {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    (R : Set (P × (∀ j, X j))) {n : ℕ} (t : ∀ i : Fin n, X i.val) : Set P :=
  {p | ¬ IsMeagre (((fun x => (p,x)) ⁻¹' R) ∩ actualCylinder t)}

private theorem prefix_basisHere {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    {O : Set (∀ j, X j)} (hO : IsOpen O) {x : ∀ j, X j} (hx : x ∈ O) :
    ∃ (n : ℕ) (t : ∀ i : Fin n, X i.val),
      x ∈ actualCylinder t ∧ actualCylinder t ⊆ O := by
  obtain ⟨I,V,hV,hVsub⟩ := isOpen_pi_iff.mp hO x hx
  obtain ⟨N,hN⟩ := Finset.bddAbove I
  refine ⟨N+1, fun i => x i.val, fun _ => rfl, fun y hy => hVsub ?_⟩
  intro i hi
  have hlt : i < N+1 := Nat.lt_succ_of_le (hN hi)
  have he : y i = x i := hy ⟨i,hlt⟩
  exact he.symm ▸ (hV i hi).2

private theorem open_nonmeagreHere {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) : ¬ IsMeagre U := by
  intro hm
  obtain ⟨x,hx,hxc⟩ := (dense_of_mem_residual hm).exists_mem_open ho hne
  exact hx hxc

private theorem complement_test {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, DiscreteTopology (X j)] [BaireSpace (∀ j, X j)]
    [MeasurableSpace (∀ j, X j)] [BorelSpace (∀ j, X j)]
    {Q U : Set (∀ j, X j)} (hQ : MeasurableSet Q) (hU : IsOpen U) :
    ¬ IsMeagre (Qᶜ ∩ U) ↔
      ∃ (n : ℕ) (t : ∀ i : Fin n, X i.val),
        (actualCylinder t).Nonempty ∧ actualCylinder t ⊆ U ∧
        IsMeagre (Q ∩ actualCylinder t) := by
  constructor
  · intro hn
    obtain ⟨O,hO,hEq⟩ := (hQ.compl.inter hU.measurableSet).residualEq_isOpen
    have hne : ((Qᶜ ∩ U) ∩ O).Nonempty := by
      by_contra h
      apply hn
      dsimp [IsMeagre]
      filter_upwards [eventuallyEqSet_iff.mp hEq] with x hx
      exact fun hd => h ⟨x,hd,hx.mp hd⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨n,t,ht,hs⟩ := prefix_basisHere (hO.inter hU) ⟨hx.2,hx.1.2⟩
    refine ⟨n,t,⟨x,ht⟩,hs.trans inter_subset_right,?_⟩
    dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp hEq] with y hy
    intro he
    exact (hy.mpr (hs he.2).1).1 he.1
  · rintro ⟨n,t,ht,hs,hm⟩ h
    have hc := hm.union h
    apply open_nonmeagreHere (isOpen_actualCylinder t) ht
    apply hc.mono
    intro x hx
    by_cases hxQ : x ∈ Q
    · exact Or.inl ⟨hxQ,hx⟩
    · exact Or.inr ⟨hxQ,hs hx⟩

/-- Borel-on-Borel category lookup by finite discrete-product prefixes.
This is the measurable-table step, separately from obtaining an anchored
classifier or presenting a varying quotient class by a countable enumeration. -/
theorem measurableSet_traceParameters
    {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)] [∀ j, DiscreteTopology (X j)]
    [∀ j, Countable (X j)] [BaireSpace (∀ j, X j)]
    [MeasurableSpace (∀ j, X j)] [BorelSpace (∀ j, X j)]
    [BorelSpace (P × (∀ j, X j))]
    {R : Set (P × (∀ j, X j))} (hR : MeasurableSet R) :
    ∀ (n : ℕ) (t : ∀ i : Fin n, X i.val), MeasurableSet (traceParameters R t) := by
  induction R, hR using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    intro n t
    have h : traceParameters U t = Prod.fst '' (U ∩ (univ ×ˢ actualCylinder t)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨x,hx⟩ := nonempty_of_not_isMeagre hp
        exact ⟨(p,x),⟨hx.1,Set.mem_univ _,hx.2⟩,rfl⟩
      · rintro ⟨⟨p',x⟩,hx,hpp⟩
        change p' = p at hpp
        subst p'
        exact open_nonmeagreHere
          ((hU.preimage (continuous_const.prodMk continuous_id)).inter (isOpen_actualCylinder t))
          ⟨x,hx.1,hx.2.2⟩
    rw [h]
    exact (isOpenMap_fst _ (hU.inter (isOpen_univ.prod (isOpen_actualCylinder t)))).measurableSet
  | compl R hR ih =>
    intro n t
    classical
    let D (m : ℕ) (u : ∀ i : Fin m, X i.val) : Set P :=
      if (actualCylinder u).Nonempty ∧ actualCylinder u ⊆ actualCylinder t then
        (traceParameters R u)ᶜ else ∅
    have h : traceParameters Rᶜ t = ⋃ m, ⋃ u, D m u := by
      ext p
      let Q := (fun x : (∀ j, X j) => (p,x)) ⁻¹' R
      have hQ : MeasurableSet Q := hR.preimage measurable_prodMk_left
      change ¬ IsMeagre (Qᶜ ∩ actualCylinder t) ↔ p ∈ ⋃ m, ⋃ u, D m u
      rw [complement_test hQ (isOpen_actualCylinder t)]
      constructor
      · rintro ⟨m,u,hne,hsub,hm⟩
        refine mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨u,?_⟩⟩
        simpa [D,hne,hsub,traceParameters,Q] using hm
      · intro hp
        obtain ⟨m,hm⟩ := mem_iUnion.mp hp
        obtain ⟨u,hu⟩ := mem_iUnion.mp hm
        by_cases hu' : (actualCylinder u).Nonempty ∧ actualCylinder u ⊆ actualCylinder t
        · refine ⟨m,u,hu'.1,hu'.2,?_⟩
          simpa [D,hu',traceParameters,Q] using hu
        · simp [D,hu'] at hu
    rw [h]
    apply MeasurableSet.iUnion
    intro m
    apply MeasurableSet.iUnion
    intro u
    dsimp [D]
    split_ifs
    · exact (ih m u).compl
    · exact MeasurableSet.empty
  | iUnion R _ _ ih =>
    intro n t
    have h : traceParameters (⋃ r, R r) t = ⋃ r, traceParameters (R r) t := by
      ext p
      let Z (r : ℕ) : Set (∀ j, X j) := ((fun x => (p,x)) ⁻¹' R r) ∩ actualCylinder t
      have hZ : ((fun x => (p,x)) ⁻¹' (⋃ r, R r)) ∩ actualCylinder t = ⋃ r, Z r := by
        rw [preimage_iUnion, iUnion_inter]
      change ¬ IsMeagre (((fun x => (p,x)) ⁻¹' (⋃ r, R r)) ∩ actualCylinder t) ↔
        p ∈ ⋃ r, traceParameters (R r) t
      rw [hZ]
      constructor
      · intro h'
        by_contra! hnone
        apply h'
        apply isMeagre_iUnion
        intro r
        have hnrm : p ∉ traceParameters (R r) t :=
          fun hp => hnone (mem_iUnion.mpr ⟨r,hp⟩)
        exact Classical.byContradiction hnrm
      · intro h' hm
        obtain ⟨r,hr⟩ := mem_iUnion.mp h'
        exact hr (hm.mono (subset_iUnion Z r))
    rw [h]
    exact MeasurableSet.iUnion (fun r => ih r n t)

/-- The actual finite-table comparison from the smooth-fiber proof, once
an anchored Borel classifier on the common nonempty anchor product is given. -/
theorem anchored_trace_classifier
    {P : Type*} {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)] [∀ j, DiscreteTopology (X j)]
    [Nonempty (∀ j, X j)] [BaireSpace (∀ j, X j)]
    [MeasurableSpace (∀ j, X j)] [BorelSpace (∀ j, X j)]
    (E : P → P → Prop) (c : P → (∀ j, X j) → JPCube.Cantor)
    (hc : ∀ p, Measurable (c p))
    (hsep : ∀ p q y, c p y = c q y ↔ E p q)
    (p q : P) :
    (∀ (n k : ℕ) (t : ∀ i : Fin n, X i.val), trace (c p) k t ↔ trace (c q) k t) ↔ E p q := by
  rw [trace_iff_residual_eq (hc p) (hc q)]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (dense_of_mem_residual h).nonempty
    exact (hsep p q y).mp hy
  · intro h
    exact Filter.Eventually.of_forall (fun y => (hsep p q y).mpr h)

end InvariantsUniversality.CubeTrace

end
