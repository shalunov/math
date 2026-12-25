module

public import IU1143ChangingTheBaseActualSummandMarginal
public import MarkedSignedCoordinateL1
public import MeasureGeometry
public import SecondMarginal

@[expose] public section

/-! The forward rebasing step of §11.4.3.
The countably-supported L¹ sum is the actual public coordinate cone.
All sums are over the original unrestricted index type. -/
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

noncomputable section
open InvariantsAndUniversality.StatisticalExperiments
variable {X Y : Type*}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

local instance (priority := 10000) fullBorelPositiveCoordinates {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : MeasurableSpace (U × V) := borel _
local instance (priority := 10000) fullBorelSpacePositiveCoordinates {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : BorelSpace (U × V) := ⟨rfl⟩

/-- Densities supported on a base piece may be rooted in the global
base without changing their pullback. Equalization is on the actual
restricted law and then on the entire physical measure. -/
theorem baseDensityRow_restricted_eq {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {p : U → V} (hp : Measurable p) (m : Measure V) [IsFiniteMeasure m]
    (a : Measure U) (ha : a.map p=m) {A : Set V} (hA : MeasurableSet A)
    (u : Measure V) [IsFiniteMeasure u] (hu : u≪m.restrict A) :
    baseDensityRow p (m.restrict A) (a.restrict (p ⁻¹' A)) u=baseDensityRow p m a u := by
  let f := u.rnDeriv m
  have hUm : u≪m := hu.trans Measure.restrict_le_self.absolutelyContinuous
  have hU : u.restrict A=u := Measure.restrict_eq_self_of_ae_mem (hu.ae_le (ae_restrict_mem hA))
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hloc : (m.restrict A).withDensity f=u := by
    unfold f
    rw [← restrict_withDensity hA,Measure.withDensity_rnDeriv_eq _ _ hUm,hU]
  have hRN : u.rnDeriv (m.restrict A)=ᵐ[m.restrict A] f := by
    have he := Measure.rnDeriv_withDensity (m.restrict A) hf
    rwa [hloc] at he
  have e : (a.restrict (p ⁻¹' A)).map p=m.restrict A := by
    rw [← Measure.restrict_map hp hA,ha]
  have hAE : (u.rnDeriv (m.restrict A) ∘ p)=ᵐ[a.restrict (p ⁻¹' A)] f ∘ p := by
    exact ae_of_ae_map (μ := a.restrict (p ⁻¹' A)) hp.aemeasurable
      (p := fun y => u.rnDeriv (m.restrict A) y = f y) (by rw [e]; exact hRN)
  have hGlobal :
      (baseDensityRow p m a u).restrict (p ⁻¹' A)=baseDensityRow p m a u := by
    apply Measure.restrict_eq_self_of_ae_mem
    have he : ∀ᵐ y ∂(baseDensityRow p m a u).map p,y ∈ A := by
      rw [baseDensityRow_map hp ha hUm]
      exact hu.ae_le (ae_restrict_mem hA)
    exact ae_of_ae_map hp.aemeasurable he
  calc
    _ = (a.restrict (p ⁻¹' A)).withDensity (f ∘ p) := withDensity_congr_ae hAE
    _ = (baseDensityRow p m a u).restrict (p ⁻¹' A) := (restrict_withDensity (hp hA) (f ∘ p)).symm
    _ = _ := hGlobal

theorem map_ac_measurable1143 {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {u v : Measure U} (h : u≪v) {p : U → V} (hp : Measurable p) : u.map p≪v.map p :=
  Measure.AbsolutelyContinuous.mk (fun A hA hz => by
    rw [Measure.map_apply hp hA] at hz ⊢
    exact h hz)

/-- The actual positive map induced by a physical coupling. Its
countable-sum preservation comes from mass preservation and the
published positive-band arrow theorem, not monotone kernel outputs. -/
def couplingChannel (α : Measure (X × Y)) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) (hx : α.map Prod.fst=μ) (hy : α.map Prod.snd=ν) :
    PositiveBandArrow (fun _ : Unit => μ) (fun _ : Unit => ν) where
  map u := (baseDensityRow Prod.fst μ α u).map Prod.snd
  finite := by
    intro u _ hu
    let : IsFiniteMeasure (baseDensityRow Prod.fst μ α u) :=
      baseDensityRow_finite continuous_fst.measurable hx (hu.constant_ac (fun _ => rfl))
    infer_instance
  mem := by
    intro u _ _
    apply (CountablyGeneratedAC.generator (fun _ : Unit => ν) ()).trans_ac
    rw [← hy]
    exact map_ac_measurable1143 (baseDensityRow_AC Prod.fst μ α u) continuous_snd.measurable
  add := by
    intro u v _ _
    rw [baseDensityRow_add continuous_fst.measurable hx u v,Measure.map_add _ _ continuous_snd.measurable]
  smul := by
    intro c u _
    rw [baseDensityRow_smul continuous_fst.measurable hx c u,
      Measure.map_smul _ continuous_snd.measurable.aemeasurable]

omit [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] in
theorem couplingChannel_mass (α : Measure (X × Y)) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) (hx : α.map Prod.fst=μ) (hy : α.map Prod.snd=ν)
    (u : Measure X) [IsFiniteMeasure u] (hu : CountablyGeneratedAC (fun _ : Unit => μ) u) :
    (couplingChannel α μ ν hx hy).map u univ=u univ := by
  change ((baseDensityRow Prod.fst μ α u).map Prod.snd) univ=u univ
  rw [Measure.map_apply continuous_snd.measurable MeasurableSet.univ,preimage_univ]
  exact baseDensityRow_mass continuous_fst.measurable hx (hu.constant_ac (fun _ => rfl))

omit [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] in
theorem couplingChannel_base (α : Measure (X × Y)) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) (hx : α.map Prod.fst=μ) (hy : α.map Prod.snd=ν) :
    (couplingChannel α μ ν hx hy).map μ=ν := by
  change (baseDensityRow Prod.fst μ α μ).map Prod.snd=ν
  rw [baseDensityRow_base_self continuous_fst.measurable hx,hy]

variable {J : Type*} {Z : J → Type*}
variable [∀ j,TopologicalSpace (Z j)] [∀ j,CompactSpace (Z j)] [∀ j,T2Space (Z j)]
variable [∀ j,MeasurableSpace (Z j)] [∀ j,BorelSpace (Z j)]

theorem rebased_coordinate_finite {V : J → Type*} [∀ j,MeasurableSpace (V j)]
    {r : ∀ j,Measure (V j)} (u : CoordinatePositiveL1 r) (j : J) : IsFiniteMeasure (u.1 j) :=
  ⟨(ENNReal.le_tsum j).trans_lt (lt_top_iff_ne_top.2 u.2.2)⟩

/-- The same physically coupled pieces as in the printed (T_alpha).
Every coordinate is an actual finite measure; the total L¹ budget is
preserved, including on uncountable index types. -/
def insertRebasedCoordinates (α : Measure (X × Y)) [IsFiniteMeasure α]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : α.map Prod.fst=μ)
    (A : J → Set X) (hA : ∀ j,MeasurableSet (A j))
    (η : ∀ j,Measure (Z j)) [∀ j,IsProbabilityMeasure (η j)]
    (u : CoordinatePositiveL1 (sourcePieceLaws μ A η)) :
    CoordinatePositiveL1 (targetPieceLaws α A η) := by
  let w (j : J) := insertCoupledSummand α μ (A j) (η j) (u.1 j)
  have hm (j : J) : w j univ=u.1 j univ := by
    let : IsFiniteMeasure (u.1 j) := rebased_coordinate_finite u j
    exact baseDensityRow_mass continuous_forgetCoupledBase.measurable
      (coupledSummand_map_forget α μ hμ (A j) (hA j) (η j)) (u.2.1 j)
  refine ⟨w,fun j => baseDensityRow_AC forgetCoupledBase _ _ _,?_⟩
  simp_rw [hm]
  exact u.2.2

/-- L684's missing whole-sum assertion: every full-lift source law
is still a full lift, now on the target base. This does not require
a globally chosen dominating measure or a bound on the slot count. -/
theorem insertRebasedCoordinates_target_marginal (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (ν : Measure Y)
    (hx : α.map Prod.fst=μ) (hy : α.map Prod.snd=ν)
    (A : J → Set X) (hA : ∀ j,MeasurableSet (A j))
    (η : ∀ j,Measure (Z j)) [∀ j,IsProbabilityMeasure (η j)] [∀ j,(η j).Regular]
    (u : CoordinatePositiveL1 (sourcePieceLaws μ A η))
    (hU : Measure.sum (fun j => (u.1 j).map Prod.fst)=μ) :
    Measure.sum (fun j => ((insertRebasedCoordinates α μ hx A hA η u).1 j).map coupledTargetBase)=ν := by
  let L := couplingChannel α μ ν hx hy
  let m (j : J) := (u.1 j).map Prod.fst
  let (j : J) : IsFiniteMeasure (u.1 j) := rebased_coordinate_finite u j
  let (j : J) : IsFiniteMeasure (m j) := inferInstanceAs (IsFiniteMeasure ((u.1 j).map Prod.fst))
  have hSum : Measure.sum m = μ := hU
  let : IsFiniteMeasure (Measure.sum m) := by rw [hSum]; infer_instance
  have hm : CountablyGeneratedAC (fun _ : Unit => μ) (Measure.sum m) :=
    by rw [hSum]; exact CountablyGeneratedAC.generator (fun _ : Unit => μ) ()
  have hMap (j : J) :
      ((insertRebasedCoordinates α μ hx A hA η u).1 j).map coupledTargetBase=L.map (m j) := by
    have hM : m j≪μ.restrict (A j) := by
      let : (μ.restrict (A j)).Regular :=
        Measure.Regular.restrict_of_measure_ne_top (measure_ne_top μ (A j))
      have h := map_ac_measurable1143 (u.2.1 j) (continuous_fst.measurable :
        Measurable (Prod.fst : X × Z j → X))
      change m j≪(coinProduct (μ.restrict (A j)) (η j)).map Prod.fst at h
      rwa [coinProduct_map_fst] at h
    change (insertCoupledSummand α μ (A j) (η j) (u.1 j)).map coupledTargetBase=
      (baseDensityRow Prod.fst μ α (m j)).map Prod.snd
    rw [insertCoupledSummand_target_marginal α μ hx (A j) (hA j) (η j) (u.1 j) (u.2.1 j),
      baseDensityRow_restricted_eq continuous_fst.measurable μ α hx (hA j) (m j) hM]
  calc
    _ = Measure.sum (fun j => L.map (m j)) := congrArg Measure.sum (funext hMap)
    _ = L.map (Measure.sum m) := (L.map_sum_of_mass (couplingChannel_mass α μ ν hx hy) m hm).symm
    _ = L.map μ := finiteDecoder_congr (D := L.map) _ _ hU
    _ = ν := couplingChannel_base α μ ν hx hy

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The inserted coordinates preserve signed total variation separately
at each slot, including zero-mass slots. -/
theorem insertRebasedCoordinates_slotTV (α : Measure (X × Y)) [IsFiniteMeasure α]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : α.map Prod.fst=μ)
    (A : J → Set X) (hA : ∀ j,MeasurableSet (A j))
    (η : ∀ j,Measure (Z j)) [∀ j,IsProbabilityMeasure (η j)]
    (u v : CoordinatePositiveL1 (sourcePieceLaws μ A η)) (j : J) :
    let U := insertRebasedCoordinates α μ hμ A hA η u
    let V := insertRebasedCoordinates α μ hμ A hA η v
    let _ := rebased_coordinate_finite U j
    let _ := rebased_coordinate_finite V j
    let _ := rebased_coordinate_finite u j
    let _ := rebased_coordinate_finite v j
    ((U.1 j).toSignedMeasure - (V.1 j).toSignedMeasure).totalVariation univ =
      ((u.1 j).toSignedMeasure - (v.1 j).toSignedMeasure).totalVariation univ := by
  let _ := rebased_coordinate_finite u j
  let _ := rebased_coordinate_finite v j
  exact baseDensityRow_TVDistance continuous_forgetCoupledBase.measurable
    (coupledSummand_map_forget α μ hμ (A j) (hA j) (η j)) (u.2.1 j) (v.2.1 j)

#print axioms insertRebasedCoordinates_slotTV

end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

#print axioms InvariantsAndUniversality.MeasureGeometry.ChangingBase1143.insertRebasedCoordinates_target_marginal
