module

public import IU1143ChangingTheBaseEssentialStone
public import Solution

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section

def ActualPrincipalCone {V : Type*} [MeasurableSpace V] (r : Measure V) :=
  {u : Measure V // IsFiniteMeasure u ∧ u ≪ r}

instance actualPrincipalCone_finite {V : Type*} [MeasurableSpace V] (r : Measure V)
    (u : ActualPrincipalCone r) : IsFiniteMeasure u.1 := u.2.1

section Projection

variable {S W T : Type*} [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace T]
variable (r : Measure S) [IsFiniteMeasure r] (m : Measure T) [IsFiniteMeasure m]
    {p : S → T} (hp : Measurable p) (hr : r.map p = m)
    (hsep : ∀ u v : ActualPrincipalCone r, u.1.map p = v.1.map p → u.1 = v.1)

def coneProjection : ActualPrincipalCone r ≃ ActualPrincipalCone m where
  toFun u := ⟨u.1.map p, inferInstance, by
    have hu := u.2.2.map_of_aemeasurable hp.aemeasurable
    rwa [hr] at hu⟩
  invFun v := ⟨baseDensityRow p m r v.1, baseDensityRow_finite hp hr v.2.2,
    baseDensityRow_AC p m r v.1⟩
  left_inv u := by
    have hu : u.1.map p ≪ m := by
      rw [← hr]
      exact u.2.2.map_of_aemeasurable hp.aemeasurable
    apply Subtype.ext
    exact hsep _ u (baseDensityRow_map hp hr hu)
  right_inv v := Subtype.ext (baseDensityRow_map hp hr v.2.2)

omit [IsFiniteMeasure r] in
theorem coneProjection_tv (u v : ActualPrincipalCone r) :
    (((coneProjection r m hp hr hsep u).1.toSignedMeasure -
      (coneProjection r m hp hr hsep v).1.toSignedMeasure).totalVariation) univ =
      (u.1.toSignedMeasure - v.1.toSignedMeasure).totalVariation univ := by
  let E := coneProjection r m hp hr hsep
  have h : (((E.symm (E u)).1.toSignedMeasure -
      (E.symm (E v)).1.toSignedMeasure).totalVariation) univ =
      ((E u).1.toSignedMeasure - (E v).1.toSignedMeasure).totalVariation univ :=
    baseDensityRow_TVDistance hp hr (E u).2.2 (E v).2.2
  rw [E.symm_apply_apply, E.symm_apply_apply] at h
  exact h.symm

/-- On two full principal cones, a common observable law and injective
projection on each cone give a lift in both directions preserving signed TV. -/
theorem commonProjectionPrincipal1143
    (r : Measure S) [IsFiniteMeasure r] (s : Measure W) [IsFiniteMeasure s]
    {p : S → T} {q : W → T} (hp : Measurable p) (hq : Measurable q)
    (hm : r.map p = s.map q)
    (hu : ∀ u v : ActualPrincipalCone r, u.1.map p = v.1.map p → u.1 = v.1)
    (hv : ∀ u v : ActualPrincipalCone s, u.1.map q = v.1.map q → u.1 = v.1) :
    ∃ E : ActualPrincipalCone r ≃ ActualPrincipalCone s,
      (∀ u, (E u).1.map q = u.1.map p) ∧
      (∀ u v, ((E u).1.toSignedMeasure - (E v).1.toSignedMeasure).totalVariation univ =
        (u.1.toSignedMeasure - v.1.toSignedMeasure).totalVariation univ) := by
  let F := coneProjection r (s.map q) hp hm hu
  let G := coneProjection s (s.map q) hq rfl hv
  let E := F.trans G.symm
  have hE (u : ActualPrincipalCone r) : G (E u) = F u := G.apply_symm_apply (F u)
  refine ⟨E, fun u => congrArg Subtype.val (hE u), ?_⟩
  intro u v
  have h : ((G (E u)).1.toSignedMeasure - (G (E v)).1.toSignedMeasure).totalVariation univ =
      ((E u).1.toSignedMeasure - (E v).1.toSignedMeasure).totalVariation univ :=
    coneProjection_tv s (s.map q) hq rfl hv (E u) (E v)
  rw [hE, hE] at h
  exact h.symm.trans (coneProjection_tv r (s.map q) hp hm hu u v)

end Projection

section Clopen

/-- Restricting to an auxiliary measurable space separates regular full
Borel laws whenever a compact-open basis can be read there. -/
theorem clopenBasis_projection_separates1143 {W T : Type*}
    [TopologicalSpace W] [CompactSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] (s : Measure W) [IsFiniteMeasure s] [s.Regular]
    {q : W → T} (hq : Measurable q)
    {D : Set (Set W)} (hD : IsTopologicalBasis D)
    (hC : ∀ U ∈ D, IsClopen U)
    (hE : ∀ U ∈ D, ∃ V : Set T, MeasurableSet V ∧ q ⁻¹' V = U)
    (u v : ActualPrincipalCone s) (he : u.1.map q = v.1.map q) : u.1 = v.1 := by
  classical
  let _ : u.1.Regular := finiteAC_regular_of_finite_regular u.2.2
  let _ : v.1.Regular := finiteAC_regular_of_finite_regular v.2.2
  have hB : IsTopologicalBasis {U : Set W | IsClopen U} := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · exact fun _ h => (show IsClopen _ from h).isOpen
    · intro x U hx hU
      obtain ⟨V,hV,hxV,hVU⟩ := hD.exists_subset_of_mem_open hx hU
      exact ⟨V,hC V hV,hxV,hVU⟩
  apply finiteRegular_eq_of_clopen_basis _ _ hB
  intro U hU
  choose B hB₁ hB₂ hB₃ using fun x : U => hD.exists_subset_of_mem_open x.2 hU.isOpen
  choose V hV eV using fun x : U => hE (B x) (hB₁ x)
  obtain ⟨J,hJ⟩ := hU.isClosed.isCompact.elim_finite_subcover B
    (fun x => (hC (B x) (hB₁ x)).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hB₂ ⟨x,hx⟩⟩)
  have hmem : MeasurableSet (⋃ x ∈ J, V x) := J.measurableSet_biUnion (fun x _ => hV x)
  have e : q ⁻¹' (⋃ x ∈ J, V x) = U := by
    simp only [preimage_iUnion, eV]
    exact Subset.antisymm (iUnion₂_subset fun x _ => hB₃ x) hJ
  rw [← e, ← Measure.map_apply hq hmem, ← Measure.map_apply hq hmem, he]

theorem clopenPi1143 (X : Type*) [TopologicalSpace X] :
    IsPiSystem {U : Set X | IsClopen U} :=
  fun _ hA _ hB _ => (show IsClopen _ from hA).inter hB

def clopenSpanning1143 {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] : m.FiniteSpanningSetsIn {U : Set X | IsClopen U} :=
  ⟨fun _ => univ, fun _ => isClopen_univ, fun _ => measure_lt_top _ _, iUnion_const _⟩

end Clopen

#print axioms commonProjectionPrincipal1143
#print axioms clopenBasis_projection_separates1143
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
