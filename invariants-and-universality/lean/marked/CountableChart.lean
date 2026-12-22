module

public import CubeTrace

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.ChartTable

open CubeTrace

/-- Local reflection as well as preservation: the set tested upstairs is
intersected with exactly one open patch, not with the full preimage of its image. -/
theorem isMeagre_preimage_inter_open_iff
    {X Y : Type*} [TopologicalSpace X] [BaireSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    (hf : Continuous f) (ho : IsOpenMap f)
    {D : Set Y} (hD : MeasurableSet D) {U : Set X} (hU : IsOpen U) :
    IsMeagre (f ⁻¹' D ∩ U) ↔ IsMeagre (D ∩ f '' U) := by
  constructor
  · intro h
    obtain ⟨V,hV,hEq⟩ := hD.residualEq_isOpen
    have hbadY : IsMeagre {y | ¬ (y ∈ D ↔ y ∈ V)} := by
      dsimp [IsMeagre]
      filter_upwards [eventuallyEqSet_iff.mp hEq] with y hy
      exact fun hneg => hneg hy
    have hbad : IsMeagre {x | ¬ (f x ∈ D ↔ f x ∈ V)} :=
      hbadY.preimage_of_isOpenMap hf ho
    have h' : IsMeagre (f ⁻¹' V ∩ U) := (h.union hbad).mono (by
      intro x hx
      by_cases hxD : f x ∈ D
      · exact Or.inl ⟨hxD,hx.2⟩
      · exact Or.inr (fun he => hxD (he.mpr hx.1)))
    have hempty : f ⁻¹' V ∩ U = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hne
      obtain ⟨x,hx,hxc⟩ :=
        (dense_of_mem_residual h').exists_mem_open ((hV.preimage hf).inter hU) hne
      exact hx hxc
    dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp hEq] with y hy
    rintro ⟨hyD,x,hx,rfl⟩
    have hx' : x ∈ f ⁻¹' V ∩ U := ⟨hy.mp hyD,hx⟩
    rw [hempty] at hx'
    exact hx'
  · intro h
    apply (h.preimage_of_isOpenMap hf ho).mono
    intro x hx
    change f x ∈ D ∩ f '' U
    exact ⟨hx.1,⟨x,hx.2,rfl⟩⟩

/-- The raw enumeration chart has the stated actual image on each prefix.
Repeated enumeration values cause no ambiguity: the input is ONE prefix. -/
theorem piMap_image_actualCylinder
    {X Y : ℕ → Type*} (f : ∀ i, X i → Y i) (hs : ∀ i, Surjective (f i))
    {n : ℕ} (t : ∀ i : Fin n, X i.val) :
    Pi.map f '' actualCylinder t = actualCylinder (fun i => f i.val (t i)) := by
  classical
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    exact congrArg (f i.val) (hx i)
  · intro hy
    let x : ∀ i, X i := fun i => if h : i < n then t ⟨i,h⟩ else (hs i (y i)).choose
    refine ⟨x, ?_, funext fun i => ?_⟩
    · intro i
      simp [x,i.isLt]
    · by_cases hi : i < n
      · simpa [Pi.map,x,hi] using (hy ⟨i,hi⟩).symm
      · simpa [Pi.map,x,hi] using (hs i (y i)).choose_spec

/-- Finite-prefix category flags agree with those in the actual
discrete-row chart. Neither the row maps nor the prefix coding need be injective. -/
theorem trace_countable_chart
    {X Y : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, DiscreteTopology (X i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, DiscreteTopology (Y i)] [BaireSpace (∀ i, X i)]
    [MeasurableSpace (∀ i, Y i)] [BorelSpace (∀ i, Y i)]
    (e : ∀ i, X i → Y i) (hs : ∀ i, Surjective (e i))
    {f : (∀ i, Y i) → JPCube.Cantor} (hf : Measurable f)
    (k : ℕ) {n : ℕ} (t : ∀ i : Fin n, X i.val) :
    trace (f ∘ Pi.map e) k t ↔ trace f k (fun i => e i.val (t i)) := by
  have hc : Continuous (Pi.map e) := Continuous.piMap (fun _ => continuous_of_discreteTopology)
  have ho : IsOpenMap (Pi.map e) :=
    IsOpenMap.piMap (fun _ _ _ => isOpen_discrete _) (.of_forall hs)
  have hm : MeasurableSet {y | f y k = true} :=
    (measurable_pi_apply k).comp hf (measurableSet_singleton true)
  unfold trace
  apply not_congr
  have hh := isMeagre_preimage_inter_open_iff hc ho hm (isOpen_actualCylinder t)
  rw [piMap_image_actualCylinder e hs t] at hh
  exact hh

end InvariantsUniversality.ChartTable

end

