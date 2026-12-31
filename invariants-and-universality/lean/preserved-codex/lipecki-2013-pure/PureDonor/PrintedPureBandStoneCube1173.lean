import PureDonor.PrintedPureBandCylinder1173
import PureDonor.Base

open Set Function Filter MeasureTheory Topology
open scoped ENNReal

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section CompactCarrier
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- The closed carrier intrinsic to a regular measure, using all
closed conull sets rather than a countable topology. -/
def rawPureClosedCarrier (ν : Measure Y) : Set Y :=
  ⋂ C : {C : Set Y // IsClosed C ∧ ν Cᶜ = 0}, C.1

theorem rawPureClosedCarrier_closed (ν : Measure Y) :
    IsClosed (rawPureClosedCarrier ν) :=
  isClosed_iInter fun C=>C.2.1

theorem rawPureClosedCarrier_subset (ν : Measure Y) {C : Set Y} (hC : IsClosed C) (hνC : ν Cᶜ = 0) :
    rawPureClosedCarrier ν ⊆ C :=
  iInter_subset (fun D : {D : Set Y // IsClosed D ∧ ν Dᶜ = 0} => D.1) ⟨C,hC,hνC⟩

theorem rawPureClosedCarrier_conull (ν : Measure Y) [ν.Regular] :
    ν (rawPureClosedCarrier ν)ᶜ = 0 := by
  classical
  by_contra hn
  obtain ⟨K,hKU,hK,hpos⟩ := Measure.Regular.innerRegular
    (μ := ν) (rawPureClosedCarrier_closed ν).isOpen_compl 0 (pos_iff_ne_zero.mpr hn)
  have h0 : ν K = 0 := by
    refine hK.induction_on measure_empty (fun _ _ hst ht => measure_mono_null hst ht)
      (fun _ _ hs ht => measure_union_null hs ht) ?_
    intro x hx
    have h := hKU hx
    change x ∉ rawPureClosedCarrier ν at h
    simp only [rawPureClosedCarrier,Set.mem_iInter,not_forall] at h
    obtain ⟨C,hC⟩ := h
    exact ⟨C.1ᶜ,mem_nhdsWithin_of_mem_nhds (C.2.1.isOpen_compl.mem_nhds hC),C.2.2⟩
  exact (ne_of_gt hpos) h0

end CompactCarrier

section RawStoneMap
variable {Ω : Type*} {m n : MeasurableSpace Ω}

local instance rawPureStoneBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) :=
  borel _
local instance rawPureStoneBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) :=
  ⟨rfl⟩

abbrev RawPureBaseStone (m : MeasurableSpace Ω) := RawStoneSpace (rawSigmaAlgebra m)
abbrev RawPureJoinStone (m n : MeasurableSpace Ω) := RawStoneSpace (rawSigmaAlgebra (m ⊔ n))

theorem rawPureStoneInclusion (m n : MeasurableSpace Ω) :
    (rawSigmaAlgebra m).events ⊆ (rawSigmaAlgebra (m ⊔ n)).events :=
  fun Z hZ => (le_sup_left : m ≤ m ⊔ n) Z hZ

noncomputable def rawPureStoneBaseMap (m n : MeasurableSpace Ω) :
    C(RawPureJoinStone m n,RawPureBaseStone m) :=
  rawStoneRestrict (rawSigmaAlgebra m) (rawPureStoneInclusion m n)

variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

/-- Full Borel regular Radon realization of the original base law
restricted to the original measurable patch. -/
noncomputable def rawPureBaseRadon (U : Set Ω) : CompactRadonFiniteMeasure (RawPureBaseStone m) :=
  rawChargeRadon (rawBaseMeasureCharge (m := m) (μ.restrict U))

theorem rawPureBaseRadon_hat (U : Set Ω) (C : (rawSigmaAlgebra m).Event) :
    ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m)) (rawStoneHat (rawSigmaAlgebra m) C) =
      μ (C.1 ∩ U) := by
  rw [rawPureBaseRadon,rawChargeRadon_hat]
  exact @Measure.restrict_apply Ω m μ U C.1 C.2

theorem rawPureBaseRadon_mass (U : Set Ω) :
    ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m)) univ = μ U := by
  simpa only [rawStoneHat_univ,univ_inter] using rawPureBaseRadon_hat μ U
    (⟨univ,(rawSigmaAlgebra m).univ_mem⟩ : (rawSigmaAlgebra m).Event)

/-- An actual whole-hull event projects onto the entire closed carrier
of the original base law on that patch. The projection is compact and
the hull formula is on the raw original algebra. -/
theorem rawPureStoneBase_cover_of_fullHull {U R : Set Ω} (hR : RawMS (m ⊔ n) R)
    (hull : rawBaseHull (m := m) μ R =ᵐ[μ] U) :
    rawPureClosedCarrier ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m)) ⊆
      rawPureStoneBaseMap m n '' rawStoneHat (rawSigmaAlgebra (m ⊔ n)) ⟨R,hR⟩ := by
  let ν := (rawPureBaseRadon μ U).1.val
  let : ν.Regular := (rawPureBaseRadon μ U).2
  let K := rawPureStoneBaseMap m n '' rawStoneHat (rawSigmaAlgebra (m ⊔ n)) ⟨R,hR⟩
  have hc : IsClosed K := (((rawStoneHat_isClopen (rawSigmaAlgebra (m ⊔ n)) ⟨R,hR⟩).isClosed.isCompact).image
    (rawPureStoneBaseMap m n).continuous).isClosed
  have ht : ν univ ≤ ν K := by
    have hFormula := actualStone_outer_mass_formula (rawSigmaAlgebra m) (rawSigmaAlgebra (m ⊔ n))
      (rawPureStoneInclusion m n) ν ⟨R,hR⟩
    change ν univ ≤ ν K
    rw [show ν K = _ from hFormula]
    refine le_iInf (fun C => le_iInf (fun hC => ?_))
    have hAE : C.1 ∩ U =ᵐ[μ] U := by
      filter_upwards [rawBaseHull_least_ae (m := m) μ (show RawMS m C.1 from C.2) hC,hull] with x hx he
      exact propext ⟨And.right,fun hu=>⟨hx ((Iff.of_eq he).mpr hu),hu⟩⟩
    exact ((rawPureBaseRadon_mass μ U).trans
      ((measure_congr hAE).symm.trans (rawPureBaseRadon_hat μ U C).symm)).le
  have hm : ν K = ν univ := le_antisymm (measure_mono (subset_univ _)) ht
  exact rawPureClosedCarrier_subset ν hc (by rw [measure_compl hc.measurableSet (measure_ne_top _ _),hm,tsub_self])

#print axioms rawPureClosedCarrier_conull
#print axioms rawPureStoneBase_cover_of_fullHull

noncomputable def rawPureStoneTailCell (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (N : ℕ) : Set (RawPureJoinStone m n) :=
  rawStoneHat (rawSigmaAlgebra (m ⊔ n)) ⟨rawPureTail V N,rawPureTail_measurable V hV N⟩

noncomputable def rawPureStoneTail (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j)) :
    Set (RawPureJoinStone m n) :=
  ⋂ N, rawPureStoneTailCell V hV N

theorem rawPureStoneTail_closed (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j)) :
    IsClosed (rawPureStoneTail V hV) :=
  isClosed_iInter fun N => (rawStoneHat_isClopen (rawSigmaAlgebra (m ⊔ n)) ⟨rawPureTail V N,rawPureTail_measurable V hV N⟩).isClosed

theorem rawPureStoneTailCell_antitone (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j)) :
    Antitone (rawPureStoneTailCell V hV) := by
  intro i j hij
  exact (rawStoneHat_order_iff (rawSigmaAlgebra (m ⊔ n)) ⟨rawPureTail V j,rawPureTail_measurable V hV j⟩
    ⟨rawPureTail V i,rawPureTail_measurable V hV i⟩).mpr (rawPureTail_antitone V hij)

noncomputable def rawPureStoneColumnToken (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) (c : RawPureCubeColumn) :
    (rawSigmaAlgebra (m ⊔ n)).Event :=
  ⟨rawPureColumnEvent V A c,rawPureColumnEvent_measurable V hV A c⟩

/-- The joint Stone readout uses the original base map and the continuum
many original Boolean columns. Continuity is in the full cube topology. -/
noncomputable def rawPureStoneCubeReadout (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) :
    C(RawPureJoinStone m n,RawPureBaseStone m × (RawPureCubeColumn → Bool)) :=
  ⟨fun z => (rawPureStoneBaseMap m n z,fun c => z.1 (rawPureStoneColumnToken V hV A c)),
    (rawPureStoneBaseMap m n).continuous.prodMk
      (continuous_pi fun c=> (continuous_apply (rawPureStoneColumnToken V hV A c)).comp continuous_subtype_val)⟩

private theorem rawPureStonePattern_subset_finite_cylinder
    (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) (N : ℕ) (s : Finset RawPureCubeColumn) (b : s → Bool) :
    rawStoneHat (rawSigmaAlgebra (m ⊔ n))
      ⟨rawPureTailPattern V A N s b,rawPureTailPattern_measurable V hV A N s b⟩ ⊆
      rawPureStoneTailCell V hV N ∩ ⋂ c : s, {z | z.1 (rawPureStoneColumnToken V hV A c.1) = b c} := by
  intro z hz
  let B := rawSigmaAlgebra (m ⊔ n)
  let R : B.Event := ⟨rawPureTailPattern V A N s b,rawPureTailPattern_measurable V hV A N s b⟩
  refine ⟨(rawStoneHat_order_iff B R ⟨rawPureTail V N,rawPureTail_measurable V hV N⟩).mpr
    inter_subset_left hz,Set.mem_iInter.mpr (fun c => ?_)⟩
  let E := rawPureStoneColumnToken V hV A c.1
  have hSub : R.1 ⊆ if b c then E.1 else E.1ᶜ :=
    fun x hx => Set.mem_iInter.mp hx.2 c
  change z.1 E = b c
  cases hb : b c
  · have hs : R.1 ⊆ E.1ᶜ := by simpa only [hb, Bool.false_eq_true, ite_false] using hSub
    have hh := (rawStoneHat_order_iff B R ⟨E.1ᶜ,B.compl_mem E.2⟩).mpr hs hz
    rw [rawStoneHat_compl] at hh
    change z.1 E ≠ true at hh
    exact Bool.eq_false_of_ne_true hh
  · have hs : R.1 ⊆ E.1 := by simpa only [hb, ite_true] using hSub
    exact (rawStoneHat_order_iff B R E).mpr hs hz

/-- In the full compact topology, the closed tail carries the entire
product of the conull base carrier and the continuum-column cube. All
finite witnesses come from actual original sigma-join events. -/
theorem rawPureStoneTailCube_image_covers (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (hDj : Pairwise (Disjoint on V)) {U : Set Ω} (hU : RawMS m U) (hVU : ∀ j, V j ⊆ U)
    (hHull : ∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U)
    (A : ℕ → RawPureCubeColumn → Bool)
    (hA : ∀ (s : Finset RawPureCubeColumn) (b : s → Bool) (N : ℕ),
      ∃ j ≥ N, ∀ x : s, A j x.1 = b x) :
    rawPureClosedCarrier ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m)) ×ˢ univ ⊆
      rawPureStoneCubeReadout V hV A '' rawPureStoneTail V hV := by
  classical
  intro y hy
  let S : Set (RawPureJoinStone m n) := rawPureStoneBaseMap m n ⁻¹' {y.1}
  have hS : IsCompact S := (isClosed_singleton.preimage (rawPureStoneBaseMap m n).continuous).isCompact
  let C : ℕ ⊕ RawPureCubeColumn → Set (RawPureJoinStone m n) := Sum.elim
    (rawPureStoneTailCell V hV) (fun c=>{z | z.1 (rawPureStoneColumnToken V hV A c) = y.2 c})
  have hC (i : ℕ ⊕ RawPureCubeColumn) : IsClosed (C i) := by
    cases i with
    | inl N =>
      exact (rawStoneHat_isClopen (rawSigmaAlgebra (m ⊔ n))
        ⟨rawPureTail V N,rawPureTail_measurable V hV N⟩).isClosed
    | inr c =>
      exact isClosed_eq ((continuous_apply (rawPureStoneColumnToken V hV A c)).comp continuous_subtype_val)
        continuous_const
  have hFip (F : Finset (ℕ ⊕ RawPureCubeColumn)) : (S ∩ ⋂ i ∈ F, C i).Nonempty := by
    let level : ℕ ⊕ RawPureCubeColumn → ℕ := Sum.elim id (fun _=>0)
    let N := F.sup level
    let s : Finset RawPureCubeColumn := F.preimage (Sum.inr : RawPureCubeColumn → ℕ ⊕ RawPureCubeColumn)
      Sum.inr_injective.injOn
    let b (c : s) := y.2 c.1
    have h := rawPureStoneBase_cover_of_fullHull (m := m) (n := n) μ
      (rawPureTailPattern_measurable V hV A N s b)
      (rawPureTailPattern_fullHull (m := m) μ V hDj hU hVU hHull A hA N s b)
    obtain ⟨z,hz,hzy⟩ := h hy.1
    have hh := rawPureStonePattern_subset_finite_cylinder V hV A N s b hz
    refine ⟨z,hzy,Set.mem_iInter₂.mpr (fun i hi => ?_)⟩
    cases i with
    | inl k =>
      exact rawPureStoneTailCell_antitone V hV (show k ≤ N from Finset.le_sup (f := level) hi) hh.1
    | inr c =>
      have hc : c ∈ s := Finset.mem_preimage.mpr hi
      exact Set.mem_iInter.mp hh.2 ⟨c,hc⟩
  obtain ⟨z,hzS,hz⟩ := hS.inter_iInter_nonempty C hC hFip
  refine ⟨z,Set.mem_iInter.mpr (fun N=>Set.mem_iInter.mp hz (Sum.inl N)),?_⟩
  refine Prod.ext hzS (funext (fun c=>?_))
  exact Set.mem_iInter.mp hz (Sum.inr c)

#print axioms rawPureStoneTailCube_image_covers


/-- Closed original Stone tail lying above the conull closed base carrier. -/
noncomputable def rawPureStoneCubeDomain (U : Set Ω)
    (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j)) : Set (RawPureJoinStone m n) :=
  rawPureStoneTail V hV ∩ (rawPureStoneBaseMap m n) ⁻¹'
    rawPureClosedCarrier ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m))

theorem rawPureStoneCubeDomain_closed (U : Set Ω)
    (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j)) :
    IsClosed (rawPureStoneCubeDomain μ U V hV) :=
  (rawPureStoneTail_closed V hV).inter
    ((rawPureClosedCarrier_closed _).preimage (rawPureStoneBaseMap m n).continuous)

noncomputable def rawPureStoneTailCubeMap (U : Set Ω)
    (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) :
    C(↥(rawPureStoneCubeDomain μ U V hV),
      ↥(rawPureClosedCarrier ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m))) ×
        (RawPureCubeColumn → Bool)) := by
  let f := rawPureStoneCubeReadout V hV A
  let X := ↥(rawPureStoneCubeDomain μ U V hV)
  have h : Continuous (fun z : X=>f z.1) := f.continuous.comp continuous_subtype_val
  exact ⟨fun z=>(⟨(f z.1).1,z.2.2⟩,(f z.1).2), (h.fst.subtype_mk _).prodMk h.snd⟩

theorem rawPureStoneTailCubeMap_surjective (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (hDj : Pairwise (Disjoint on V)) {U : Set Ω} (hU : RawMS m U) (hVU : ∀ j, V j ⊆ U)
    (hHull : ∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U)
    (A : ℕ → RawPureCubeColumn → Bool)
    (hA : ∀ (s : Finset RawPureCubeColumn) (b : s → Bool) (N : ℕ),
      ∃ j ≥ N, ∀ x : s, A j x.1 = b x) :
    Surjective (rawPureStoneTailCubeMap μ U V hV A) := by
  intro y
  have hh := rawPureStoneTailCube_image_covers μ V hV hDj hU hVU hHull A hA
  obtain ⟨z,hz,he⟩ := hh (show (y.1.1,y.2) ∈ _ ×ˢ (univ : Set (RawPureCubeColumn → Bool)) from ⟨y.1.2,trivial⟩)
  have hp : rawPureStoneBaseMap m n z = y.1.1 := congrArg Prod.fst he
  have hBase : z ∈ (rawPureStoneBaseMap m n) ⁻¹'
      rawPureClosedCarrier ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m)) := by
    change rawPureStoneBaseMap m n z ∈ rawPureClosedCarrier
      ((rawPureBaseRadon μ U).1 : Measure (RawPureBaseStone m))
    rw [hp]
    exact y.1.2
  refine ⟨⟨z,hz,hBase⟩,?_⟩
  have hSnd : (rawPureStoneCubeReadout V hV A z).2 = y.2 := congrArg Prod.snd he
  exact Prod.ext (Subtype.ext hp) hSnd

#print axioms rawPureStoneTailCubeMap_surjective

end RawStoneMap
end
end InvariantsAndUniversality.MeasureGeometry
