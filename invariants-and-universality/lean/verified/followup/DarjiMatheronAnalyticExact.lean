module
public import OrbitAnalyticSeparationExact
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
open Set Function Cardinal
open scoped Topology Classical Cardinal
universe u v w
namespace IU.CompactDynamics
noncomputable section

theorem card_le_continuum_second_countable (X : Type u) [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] : Cardinal.mk X ≤ 𝔠 := by
  obtain ⟨U,hU,_hU',hB⟩ := TopologicalSpace.exists_countable_basis X
  let f (x : X) : Set U := {V | x ∈ V.val}
  have hi : Function.Injective f := by
    intro a b he
    by_contra hn
    obtain ⟨S,T,hS,hT,ha,hb,hdis⟩ := t2_separation hn
    obtain ⟨V,hV,ha',hVS⟩ := hB.exists_subset_of_mem_open ha hS
    have hV' : (⟨V,hV⟩ : U) ∈ f a := ha'
    rw [he] at hV'
    exact (Set.disjoint_left.mp hdis) (hVS hV') hb
  exact (Cardinal.mk_le_of_injective hi).trans ((Cardinal.mk_set.trans_le
    (Cardinal.power_le_power_left (by simp) (Cardinal.mk_le_aleph0_iff.mpr hU))).trans_eq rfl)

theorem card_cantorAlphabet : Cardinal.mk CantorAlphabet = 𝔠 := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,Cardinal.mk_bool,Cardinal.continuum]

structure FactorDynamicsHost where
  carrier : Type w
  top : TopologicalSpace carrier
  compact : @CompactSpace carrier top
  metrizable : @TopologicalSpace.MetrizableSpace carrier top
  evolve : @ContinuousMap carrier carrier top top

def FactorDynamicsHost.covers {K : Type u} [TopologicalSpace K]
    (H : FactorDynamicsHost.{w}) (T : C(K,K)) : Prop :=
  @Factors H.carrier K H.top _ H.evolve T

def CompactFactorFamilyCovers {K : Type u} [TopologicalSpace K] {I : Type v}
    (F : Set C(K,K)) (H : I → FactorDynamicsHost.{w}) : Prop :=
  ∀ T ∈ F, ∃ i, (H i).covers T

variable {K : Type u} [MetricSpace K] [CompactSpace K] [Nonempty K]

theorem one_compact_host_covers_countably_many_separated (H : FactorDynamicsHost.{w})
    (f : CantorAlphabet → C(K,K)) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ a b, a ≠ b → ε < orbitDelta (f a) (f b)) :
    Set.Countable {a : CantorAlphabet | H.covers (f a)} := by
  let _ : TopologicalSpace H.carrier := H.top
  let _ : CompactSpace H.carrier := H.compact
  let _ : TopologicalSpace.MetrizableSpace H.carrier := H.metrizable
  let U : Set CantorAlphabet := {a : CantorAlphabet | H.covers (f a)}
  have hU := compactFactors_give_orbitSeparable H.evolve (f '' U)
    (by rintro _ ⟨a,ha,rfl⟩; exact ha)
  obtain ⟨D,hD,_hDU,h⟩ := hU
  have hc (a : U) : ∃ T : D, orbitDelta T.val (f a.val) < ε/3 := by
    obtain ⟨T,hT,hclose⟩ := h (f a.val) ⟨a.val,a.property,rfl⟩ (ε/3) (by positivity)
    exact ⟨⟨T,hT⟩,hclose⟩
  let j (a : U) : D := (hc a).choose
  have hj : Function.Injective j := by
    intro a b he
    apply Subtype.ext
    by_contra hn
    have ha := (hc a).choose_spec
    have hb := (hc b).choose_spec
    change orbitDelta (j a).val (f a.val) < _ at ha
    change orbitDelta (j b).val (f b.val) < _ at hb
    rw [← he] at hb
    have htri := orbitDelta_triangle (f a.val) (j a).val (f b.val)
    rw [orbitDelta_comm (f a.val) (j a).val] at htri
    linarith [hs _ _ hn]
  let _ : Countable D := hD.to_subtype
  exact hj.countable.to_set

theorem separated_cantor_host_lower {F : Set C(K,K)} (hF : SeparatedCantorFamily F)
    {I : Type v} {H : I → FactorDynamicsHost.{w}} (hH : CompactFactorFamilyCovers F H) :
    (𝔠 : Cardinal.{v}) ≤ Cardinal.mk I := by
  obtain ⟨ε,f,hε,_hi,hf,hs⟩ := hF
  let U (i : I) := {a : CantorAlphabet | (H i).covers (f a)}
  have hU : (⋃ i, U i) = Set.univ := by
    ext a
    exact ⟨fun _ => trivial,fun _ => Set.mem_iUnion.mpr (hH _ (hf (Set.mem_range_self a)))⟩
  have hc (i : I) : Cardinal.mk (U i) ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.mpr (one_compact_host_covers_countably_many_separated (H i) f hε hs)
  have hl := Cardinal.mk_iUnion_le_lift.{0,v} U
  rw [hU,Cardinal.mk_univ,card_cantorAlphabet,Cardinal.lift_continuum,Cardinal.lift_id'] at hl
  have hm : (𝔠 : Cardinal.{v}) ≤ Cardinal.mk I * ℵ₀ :=
    hl.trans (mul_le_mul' le_rfl (ciSup_le' fun i => by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr (hc i)))
  by_contra hh
  exact (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum (lt_of_not_ge hh)
    Cardinal.aleph0_lt_continuum).not_ge hm

omit [Nonempty K] in
theorem every_family_has_continuum_compact_host_upper (F : Set C(K,K)) :
    ∃ (I : Type u) (H : I → FactorDynamicsHost.{u}), Cardinal.mk I ≤ 𝔠 ∧
      CompactFactorFamilyCovers F H := by
  let H (T : F) : FactorDynamicsHost.{u} := ⟨K,inferInstance,inferInstance,inferInstance,T.val⟩
  refine ⟨F,H,(Cardinal.mk_subtype_le _).trans (card_le_continuum_second_countable C(K,K)),?_⟩
  intro T hT
  exact ⟨⟨T,hT⟩,ContinuousMap.id K,Function.surjective_id,fun _ => rfl⟩

/-- Corollary 17.12.2, with actual continuum-size attainment and the lower bound
    for every indexed family of compact metrizable hosts. -/
theorem darji_matheron_analytic_dichotomy (F : Set C(K,K)) (hA : MeasureTheory.AnalyticSet F) :
    CommonCantorHost F ∨
      (SeparatedCantorFamily F ∧
       (∃ (I : Type u) (H : I → FactorDynamicsHost.{u}), Cardinal.mk I = 𝔠 ∧ CompactFactorFamilyCovers F H) ∧
       (∀ (I : Type v) (H : I → FactorDynamicsHost.{w}),
          CompactFactorFamilyCovers F H → (𝔠 : Cardinal.{v}) ≤ Cardinal.mk I)) := by
  by_cases h : OrbitSeparable F
  · exact Or.inl ((darji_matheron_common_extensions F).2.2.mpr h)
  · have hs := analytic_nonseparable_separated_cantor F hA h
    obtain ⟨I,H,hI,hH⟩ := every_family_has_continuum_compact_host_upper F
    exact Or.inr ⟨hs,⟨I,H,le_antisymm hI (separated_cantor_host_lower hs hH),hH⟩,
      fun _ _ hh => separated_cantor_host_lower hs hh⟩

#print axioms darji_matheron_analytic_dichotomy
end
end IU.CompactDynamics
