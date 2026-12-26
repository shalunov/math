module
public import OmittedMetrizableGroupsExact
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Mathlib.Topology.Metrizable.Basic

/-!
# Corollary 16.4.11, Beyond metrizable hosts

Boundary-of-Universality.tex, lines 3786–3791 at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.
The simultaneous obstruction is unconditional. The two model implications
are relative to the ambient hypotheses of §16.4.10. In the positive branch
only the metrizable SIN host is an input. No forcing model is introduced.
-/

@[expose] public section
universe u
namespace InvariantsUniversality.OmittedGroup.Metric

section
open Topology TopologicalSpace

/-- The conjugation-invariant neighborhoods form a basis at the identity. -/
def IsSIN (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), V ⊆ U ∧ ∀ g x : G, x ∈ V → g * x * g⁻¹ ∈ V

/-- A continuous homomorphism to an arbitrary Hausdorff metrizable group.
There is no weight or cardinality bound on the target. -/
structure MetricDetector (G : Type u) [Group G] [TopologicalSpace G] where
  T : Type u
  [grp : Group T]
  [top : TopologicalSpace T]
  [tg : IsTopologicalGroup T]
  [met : MetrizableSpace T]
  f : G →* T
  cont : Continuous f

attribute [instance] MetricDetector.grp MetricDetector.top MetricDetector.tg MetricDetector.met

def ResiduallyMetrizable (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ x : G, x ≠ 1 → ∃ d : MetricDetector G, d.f x ≠ 1

end

section
open IU.FixedGroupHosts
open TopologicalSpace UniformSpace
open scoped Cardinal Uniformity SetRel

variable {H T : Type u} [Group H] [TopologicalSpace H] [Group T] [TopologicalSpace T]
  [MetrizableSpace T]

/-- A continuous surjection onto a metrizable space preserves an infinite
weight bound. Use the image of a small dense set as centers for balls from
a countable base of a compatible uniformity. -/
theorem metrizable_weight_of_surjective (f : H →* T) (hf : Continuous f)
    (hs : Function.Surjective f) {K : Cardinal.{u}} (hK : ℵ₀ ≤ K)
    (hW : WeightAtMost H K) : WeightAtMost T K := by
  obtain ⟨D, hD, hcard⟩ := dense_set_of_small_basis hW
  have hd : Dense (f '' D) := hs.denseRange.dense_image hf hD
  let := pseudoMetrizableSpaceUniformity T
  have := pseudoMetrizableSpaceUniformity_countably_generated T
  obtain ⟨U : ℕ → SetRel T T, hu, hb⟩ :=
    (@uniformity_hasBasis_open_symmetric T _).exists_antitone_subbasis
  let B (p : (f '' D) × ℕ) := ball p.1.val (U p.2)
  refine ⟨Set.range B, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, Cardinal.mk_range_le.trans ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact isOpen_ball _ (hu p.2).2.1
  · intro x V hx hV
    obtain ⟨W, hW', hsub⟩ := UniformSpace.mem_nhds_iff.mp (hV.mem_nhds hx)
    obtain ⟨W', hw', _, hcomp⟩ := comp_symm_of_uniformity hW'
    obtain ⟨n, _, hn⟩ := hb.toHasBasis.mem_iff.mp hw'
    obtain ⟨y, hxy, hy⟩ := hd.inter_open_nonempty (ball x (U n)) (isOpen_ball x (hu n).2.1)
      ⟨x, UniformSpace.mem_ball_self _ (hu n).1⟩
    let := (hu n).2.2
    refine ⟨B (⟨y, hy⟩, n), Set.mem_range_self _, (U n).symm hxy, fun z hz => ?_⟩
    exact hsub (ball_subset_of_comp_subset (hn hxy) hcomp (hn hz))
  · rw [Cardinal.mk_prod]
    simpa using Cardinal.mul_le_of_le hK (Cardinal.mk_image_le.trans hcard :
      #(f '' D) ≤ K) hK

/-- Only the image of a separating homomorphism needs to be small. -/
theorem range_card_le_of_continuous (f : H →* T) (hf : Continuous f)
    {δ K : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) (hK : K = 2 ^ δ)
    (hW : WeightAtMost H K) : #(↥f.range) ≤ K := by
  have hK' : ℵ₀ ≤ K := by rw [hK]; exact hδ.trans (Cardinal.cantor δ).le
  have : MetrizableSpace ↥f.range := MetrizableSpace.subtype (f.range : Set T)
  have hfr : Continuous f.rangeRestrict := hf.subtype_mk _
  have hw := metrizable_weight_of_surjective f.rangeRestrict hfr f.rangeRestrict_surjective hK' hW
  apply (metrizable_card_of_small_basis hw).trans
  rw [hK, ← Cardinal.power_mul, Cardinal.mul_aleph0_eq hδ]

end

section
open IU.FixedGroupHosts
open Topology TopologicalSpace
open scoped Cardinal

/-- Pick one detector for each basic open set lying in the complement of
some detector's kernel. Empty index types are allowed, even for the trivial group. -/
theorem ResiduallyMetrizable.small_family {G : Type u} [Group G] [TopologicalSpace G]
    (h : ResiduallyMetrizable G) {K : Cardinal.{u}} (hW : WeightAtMost G K) :
    ∃ (J : Type u) (d : J → MetricDetector G), #J ≤ K ∧
      ∀ x : G, x ≠ 1 → ∃ j, (d j).f x ≠ 1 := by
  classical
  obtain ⟨B, hB, hcard⟩ := hW
  let usable (U : B) := ∃ d : MetricDetector G, ∀ y ∈ U.val, d.f y ≠ 1
  let J := {U : B // usable U}
  let d (j : J) := Classical.choose j.property
  refine ⟨J, d, (Cardinal.mk_subtype_le usable).trans hcard, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := h x hx
  have ho : IsOpen (a.f ⁻¹' ({1} : Set a.T)ᶜ) :=
    isClosed_singleton.isOpen_compl.preimage a.cont
  obtain ⟨U, hU, hxu, hsub⟩ := hB.exists_subset_of_mem_open (a := x) ha ho
  let j : J := ⟨⟨U, hU⟩, a, fun _ hy => hsub hy⟩
  exact ⟨j, Classical.choose_spec j.property x hxu⟩

end

section
open Set Filter Topology TopologicalSpace
open scoped Pointwise

theorem isSIN_discrete (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    IsSIN G := by
  intro U hU
  refine ⟨{1}, (isOpen_discrete _).mem_nhds (mem_singleton _),
    singleton_subset_iff.mpr (mem_of_mem_nhds hU), ?_⟩
  rintro g x (rfl : x = 1)
  simp

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inside a prescribed identity neighborhood, start a countable chain of invariant
neighborhoods. Their squares and inverses shrink into the preceding term. -/
private theorem IsSIN.countable_basis (h : IsSIN G) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ B : GroupFilterBasis G, B.sets.Countable ∧ U ∈ @nhds G B.topology 1 ∧
      (𝓝 (1 : G)) ≤ @nhds G B.topology 1 ∧ @IsSIN G _ B.topology := by
  let N := {V : Set G // V ∈ 𝓝 (1 : G) ∧ ∀ g x : G, x ∈ V → g * x * g⁻¹ ∈ V}
  have step (V : N) : ∃ W : N, W.val ⊆ V.val ∧
      W.val * W.val ⊆ V.val ∧ W.val ⊆ (fun x : G => x⁻¹) ⁻¹' V.val := by
    obtain ⟨A, ha, hm⟩ := exists_nhds_one_split V.property.1
    obtain ⟨W, hw, hs, hc⟩ := h _ (inter_mem V.property.1
      (inter_mem ha (inv_mem_nhds_one G V.property.1)))
    refine ⟨⟨W, hw, hc⟩, fun _ hx => (hs hx).1, ?_, fun _ hx => (hs hx).2.2⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hm x (hs hx).2.1 y (hs hy).2.1
  obtain ⟨A, ha, hs, hc⟩ := h U hU
  let seq : ℕ → N := Nat.rec ⟨A, ha, hc⟩ (fun _ V => (step V).choose)
  let V (n : ℕ) := (seq n).val
  have dec : Antitone V := antitone_nat_of_succ_le (fun n => (step (seq n)).choose_spec.1)
  let B : GroupFilterBasis G := {
    sets := Set.range V
    nonempty := Set.range_nonempty _
    inter_sets := by
      rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
      exact ⟨V (max n m), mem_range_self _, subset_inter
        (dec (le_max_left _ _)) (dec (le_max_right _ _))⟩
    one' := by
      rintro _ ⟨n, rfl⟩
      exact mem_of_mem_nhds (seq n).property.1
    mul' := by
      rintro _ ⟨n, rfl⟩
      exact ⟨V (n + 1), ⟨n + 1, rfl⟩, (step (seq n)).choose_spec.2.1⟩
    inv' := by
      rintro _ ⟨n, rfl⟩
      exact ⟨V (n + 1), ⟨n + 1, rfl⟩, (step (seq n)).choose_spec.2.2⟩
    conj' := by
      rintro g _ ⟨n, rfl⟩
      exact ⟨V n, mem_range_self _, fun x hx => (seq n).property.2 g x hx⟩ }
  refine ⟨B, Set.countable_range V, B.nhds_one_hasBasis.mem_iff.mpr
    ⟨V 0, ⟨0, rfl⟩, hs⟩, ?_, ?_⟩
  · intro W hW
    obtain ⟨_, ⟨n, rfl⟩, hsub⟩ := B.nhds_one_hasBasis.mem_iff.mp hW
    exact mem_of_superset (seq n).property.1 hsub
  · intro W hW
    obtain ⟨_, ⟨n, rfl⟩, hsub⟩ := B.nhds_one_hasBasis.mem_iff.mp hW
    exact ⟨V n, B.mem_nhds_one (mem_range_self _), hsub, (seq n).property.2⟩

/-- Passing to the separation quotient preserves invariant neighborhoods. -/
private theorem IsSIN.separation (h : IsSIN G) : IsSIN (SeparationQuotient G) := by
  intro U hU
  let q : G →* SeparationQuotient G := SeparationQuotient.mkMonoidHom
  have hmap : map q (𝓝 1) = 𝓝 1 := SeparationQuotient.isOpenQuotientMap_mk.map_nhds_eq (1 : G)
  obtain ⟨V, hV, hsub, hc⟩ := h (q ⁻¹' U) (mem_map.mp (hmap.symm ▸ hU))
  refine ⟨q '' V, hmap ▸ image_mem_map hV, image_subset_iff.mpr hsub, ?_⟩
  rintro g _ ⟨x, hx, rfl⟩
  have hsurj : Function.Surjective q := SeparationQuotient.surjective_mk
  obtain ⟨y, rfl⟩ := hsurj g
  exact ⟨y * x * y⁻¹, hc y x hx, by simp⟩

/-- The right uniformity of the quotient is countably generated. The quotient
map induces the topology on the original, possibly non-Hausdorff group. -/
private theorem IsSIN.countable_refine (h : IsSIN G)
    (hc : (𝓝 (1 : G)).IsCountablyGenerated) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ d : MetricDetector G, IsSIN d.T ∧ Function.Surjective d.f ∧
      ∃ V ∈ 𝓝 (1 : d.T), d.f ⁻¹' V ⊆ U := by
  have hc' : (𝓝 (1 : SeparationQuotient G)).IsCountablyGenerated := by
    rw [← SeparationQuotient.mk_one, ← SeparationQuotient.isOpenQuotientMap_mk.map_nhds_eq]
    infer_instance
  have hp : PseudoMetrizableSpace (SeparationQuotient G) :=
    ⟨⟨IsTopologicalGroup.rightUniformSpace _, rfl, Filter.comap.isCountablyGenerated _ _⟩⟩
  let d : MetricDetector G := {
    T := SeparationQuotient G
    f := SeparationQuotient.mkMonoidHom
    cont := SeparationQuotient.continuous_mk }
  refine ⟨d, h.separation, SeparationQuotient.surjective_mk, ?_⟩
  rw [SeparationQuotient.isInducing_mk.nhds_eq_comap, mem_comap] at hU
  exact hU

/-- Every identity neighborhood of a SIN group contains the pullback of an
identity neighborhood by a continuous surjection to a metrizable SIN group. -/
theorem IsSIN.refine (h : IsSIN G) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ d : MetricDetector G, IsSIN d.T ∧ Function.Surjective d.f ∧
      ∃ V ∈ 𝓝 (1 : d.T), d.f ⁻¹' V ⊆ U := by
  obtain ⟨B, hc, hu, hle, hs⟩ := h.countable_basis U hU
  have hc' : (@nhds G B.topology 1).IsCountablyGenerated :=
    HasCountableBasis.isCountablyGenerated ⟨B.nhds_one_hasBasis, hc⟩
  obtain ⟨@⟨T, gT, tT, cT, mT, f, hcont⟩, ht, hf, hv⟩ :=
    @IsSIN.countable_refine G _ B.topology B.isTopologicalGroup hs hc' U hu
  have cont : Continuous f := by
    apply continuous_of_tendsto_nhds_one f
    rw [← f.map_one]
    exact (@Continuous.tendsto G T B.topology tT f hcont 1).mono_left hle
  exact ⟨{ T := T, f := f, cont := cont }, ht, hf, hv⟩

end

section
open IU.FixedGroupHosts
open Topology TopologicalSpace
open scoped Cardinal

/-- The published §16.4.8 interface, instantiated with actual image groups.
There is no size bound on G or on any original metrizable target. -/
theorem ResiduallyMetrizable.small_groups {G : Type u} [Group G] [TopologicalSpace G]
    (hG : ResiduallyMetrizable G) {δ K : Cardinal.{u}} (hδ : ℵ₀ ≤ δ)
    (hK : K = 2 ^ δ) (hW : WeightAtMost G K) :
    Nonempty (SeparatedBySmallGroups G K) := by
  obtain ⟨J, d, hJ, hsep⟩ := hG.small_family hW
  refine ⟨{
    keys := J
    targets := fun j => ↥(d j).f.range
    groups := fun _ => inferInstance
    keyCard := hJ
    targetCard := fun j => range_card_le_of_continuous (d j).f (d j).cont hδ hK hW
    homs := fun j => (d j).f.rangeRestrict
    detects := ?_ }⟩
  intro x hx
  obtain ⟨j, hj⟩ := hsep x hx
  exact ⟨j, fun he => hj (congrArg Subtype.val he)⟩

/-- A single discrete group with the full profile of §16.4.8 and one
distinguished central involution, killed by *all* abstract homomorphisms. -/
def CommonDiscreteGuest {I : Type u} (H : I → Type u) [∀ i, Group (H i)]
    (θ : Cardinal.{u}) : Prop :=
  ∃ (S : Type u) (gS : Group S) (topS : TopologicalSpace S),
    letI := gS
    letI := topS
    GroupShape (S := S) θ 2 ∧ DiscreteTopology S ∧ IsTopologicalGroup S ∧
      MetrizableSpace S ∧ IsSIN S ∧ WeightExactly S θ ∧
      ∃ z : S, z ∈ Subgroup.center S ∧ orderOf z = 2 ∧
        ∀ (i : I) (f : S →* H i), f z = 1

/-- First sentence of Corollary 16.4.11. The topology is placed on the
very group returned by the simultaneous §16.4.8 theorem at p = 2. -/
theorem central_involution_nonseparation {δ K : Cardinal.{u}}
    (hδ : ℵ₀ ≤ δ) (hK : K = 2 ^ δ) (hsg : K.IsSingular)
    {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (hI : #I ≤ K) (hw : ∀ i, WeightAtMost (H i) K)
    (hr : ∀ i, ResiduallyMetrizable (H i)) :
    CommonDiscreteGuest H (Order.succ K.ord.cof) := by
  let d (i : I) := Classical.choice ((hr i).small_groups hδ hK (hw i))
  obtain ⟨S, gS, shape, z, hz, hord, hkill⟩ :=
    one_central_element_killed_by_separated_receivers hδ hK hsg Nat.prime_two H hI d
  let _ := gS
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := discreteTopology_bot S
  have wt := discrete_weight_is_cardinal S
  rw [shape.card] at wt
  exact ⟨S, gS, ⊥, shape, inferInstance, inferInstance, inferInstance,
    isSIN_discrete S, wt, z, hz, hord, hkill⟩

end

section
open IU.FixedGroupHosts
open Topology TopologicalSpace
open scoped Cardinal

/-- Pull back a basis along an inducing map. -/
theorem weightAtMost_of_isInducing {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsInducing f) {K : Cardinal.{u}} (h : WeightAtMost Y K) :
    WeightAtMost X K := by
  obtain ⟨B, hB, hcard⟩ := h
  exact ⟨_, hf.isTopologicalBasis hB, Cardinal.mk_image_le.trans hcard⟩

/-- A cylinder is specified by finitely many pairs of a coordinate and a basic open set. -/
theorem weightAtMost_power {I H : Type u} [TopologicalSpace H] {K : Cardinal.{u}}
    (hK : ℵ₀ ≤ K) (hI : #I ≤ K) (hW : WeightAtMost H K) :
    WeightAtMost (I → H) K := by
  classical
  obtain ⟨B, hB, hcard⟩ := hW
  let cylinder (c : Finset (I × B)) : Set (I → H) :=
    {x | ∀ p ∈ c, x p.1 ∈ p.2.val}
  refine ⟨_, isTopologicalBasis_pi (X := fun _ : I => H) (fun _ => hB), ?_⟩
  refine (Cardinal.mk_le_mk_of_subset (t := Set.range cylinder) ?_).trans
    (Cardinal.mk_range_le.trans ?_)
  · rintro _ ⟨U, F, hU, rfl⟩
    let coord (i : F) : I × B := (i.val, ⟨U i, hU i i.property⟩)
    refine ⟨F.attach.image coord, ?_⟩
    ext x
    constructor
    · intro hx i hi
      exact hx (coord ⟨i, hi⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
    · intro hx p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hx i i.property
  · refine (Cardinal.mk_le_of_surjective List.toFinset_surjective).trans
      ((Cardinal.mk_list_le_max _).trans (max_le hK ?_))
    rw [Cardinal.mk_prod, Cardinal.lift_id', Cardinal.lift_id']
    exact (mul_le_mul' hI hcard).trans_eq (Cardinal.mul_eq_self hK)

/-- A finite cylinder can be refined coordinatewise by invariant neighborhoods. -/
theorem IsSIN.pi {H : Type u} [Group H] [TopologicalSpace H] (hS : IsSIN H)
    (I : Type u) : IsSIN (I → H) := by
  intro U hU
  rw [nhds_pi] at hU
  obtain ⟨F, hF, V, hV, hsub⟩ := Filter.mem_pi.mp hU
  choose W hW hWV hinv using fun i => hS (V i) (hV i)
  refine ⟨F.pi W, set_pi_mem_nhds hF (fun i _ => hW i), ?_, ?_⟩
  · exact fun x hx => hsub fun i hi => hWV i (hx i hi)
  · exact fun g x hx i hi => hinv i (g i) (x i) (hx i hi)

/-- Doucha's product host retains the exact weight by the constant-function embedding. -/
theorem IsSIN.power {H : Type u} [Group H] [TopologicalSpace H] [T2Space H]
    [IsTopologicalGroup H] (hS : IsSIN H) {K : Cardinal.{u}} (hK : ℵ₀ ≤ K)
    (hW : WeightExactly H K) :
    IsSIN (K.ord.ToType → H) ∧ WeightExactly (K.ord.ToType → H) K := by
  refine ⟨hS.pi _, weightAtMost_power hK (Cardinal.mk_ord_toType K).le hW.1, ?_⟩
  have hne : Nonempty K.ord.ToType := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_ord_toType]
    exact (Cardinal.aleph0_pos.trans_le hK).ne')
  obtain ⟨i⟩ := hne
  have diag : Topology.IsInducing (fun x : H => fun _ : K.ord.ToType => x) :=
    Topology.IsInducing.of_comp (continuous_pi fun _ => continuous_id)
      (continuous_apply i) Topology.IsInducing.id
  exact fun ν hν h => hW.2 ν hν (weightAtMost_of_isInducing diag h)

end

section
open IU.FixedGroupHosts
open Topology TopologicalSpace
open scoped Cardinal

/-- A countable local basis in the product would miss some coordinate.
Changing that coordinate would give a second point in every neighborhood. -/
theorem power_not_metrizable {H : Type u} [Group H] [TopologicalSpace H] [T2Space H]
    {K : Cardinal.{u}} (hK : ℵ₀ < K) (hW : WeightExactly H K) :
    ¬ MetrizableSpace (K.ord.ToType → H) := by
  classical
  intro hmet
  have : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with h | h
    · exact (hW.2 ℵ₀ hK (weightAtMost_aleph0_of_secondCountable H)).elim
    · exact h
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  obtain ⟨B, hB⟩ := (𝓝 (1 : K.ord.ToType → H)).exists_antitone_basis
  choose F hF V hV hsub using fun n =>
    Filter.mem_pi.mp ((nhds_pi (a := (1 : K.ord.ToType → H))) ▸ hB.mem n)
  have small : #(⋃ n, F n) < #K.ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    exact (Set.countable_iUnion (fun n => (hF n).countable)).le_aleph0.trans_lt hK
  obtain ⟨i, hi⟩ := Cardinal.compl_nonempty_of_mk_lt_mk small
  let y : K.ord.ToType → H := fun j => if j = i then a else 1
  have hne : (1 : K.ord.ToType → H) ≠ y := by
    intro he
    exact ha (by simpa [y] using congrFun he.symm i)
  obtain ⟨n, hn⟩ := hB.mem_iff.mp ((isOpen_compl_singleton (x := y)).mem_nhds hne)
  have hy : y ∈ B n := by
    apply hsub
    intro j hj
    have hji : j ≠ i := fun h => hi (Set.mem_iUnion.mpr ⟨n, h ▸ hj⟩)
    change (if j = i then a else 1) ∈ V n j
    rw [ite_eq_right hji]
    exact mem_of_mem_nhds (hV n j)
  exact hn hy rfl

end

section
open IU.FixedGroupHosts
open Topology TopologicalSpace Filter
open scoped Cardinal

/-- The metrizable class in §16.4.10. Host restrictions are imposed
separately, as in the published definition of UniversalMetrizableGroupAt. -/
def UniversalMetrizableSINGroupAt (H : Type u) [Group H] [TopologicalSpace H]
    (K : Cardinal.{u}) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MetrizableSpace G],
    IsSIN G → WeightAtMost G K → ∃ f : G →* H, IsEmbedding f

/-- The full class in §16.4.11, with topological group embeddings. -/
def UniversalSINGroupAt (H : Type u) [Group H] [TopologicalSpace H]
    (K : Cardinal.{u}) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    IsSIN G → WeightAtMost G K → ∃ f : G →* H, IsEmbedding f

def HasUniversalMetrizableSIN (K : Cardinal.{u}) : Prop :=
  ∃ (H : Type u) (g : Group H) (t : TopologicalSpace H),
    letI := g
    letI := t
    IsTopologicalGroup H ∧ MetrizableSpace H ∧ IsSIN H ∧ WeightExactly H K ∧
      UniversalMetrizableSINGroupAt H K

def HasUniversalSIN (K : Cardinal.{u}) : Prop :=
  ∃ (H : Type u) (g : Group H) (t : TopologicalSpace H),
    letI := g
    letI := t
    IsTopologicalGroup H ∧ T2Space H ∧ IsSIN H ∧ WeightExactly H K ∧
      UniversalSINGroupAt H K

/-- An additional property of the specific power host in the positive case. -/
def HasNonmetrizableUniversalSIN (K : Cardinal.{u}) : Prop :=
  ∃ (H : Type u) (g : Group H) (t : TopologicalSpace H),
    letI := g
    letI := t
    IsTopologicalGroup H ∧ T2Space H ∧ IsSIN H ∧ WeightExactly H K ∧
      UniversalSINGroupAt H K ∧ ¬ MetrizableSpace H

theorem IsSIN.residuallyMetrizable {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (h : IsSIN G) : ResiduallyMetrizable G := by
  intro x hx
  obtain ⟨d, _, _, V, hv, hs⟩ := h.refine ({x}ᶜ)
    (isClosed_singleton.isOpen_compl.mem_nhds hx.symm)
  refine ⟨d, fun he => ?_⟩
  have hmem : d.f x ∈ V := he.symm ▸ mem_of_mem_nhds hv
  exact hs hmem rfl

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] {K : Cardinal.{u}}

/-- Use the metric quotient for a neighborhood, followed by its embedding. -/
theorem UniversalMetrizableSINGroupAt.coordinate
    (univ : UniversalMetrizableSINGroupAt H K) (hK : ℵ₀ ≤ K)
    (hG : IsSIN G) (hW : WeightAtMost G K) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ f : G →* H, Continuous f ∧ ∃ W ∈ 𝓝 (1 : H), f ⁻¹' W ⊆ U := by
  obtain ⟨d, hsin, hsurj, V, hv, hsub⟩ := hG.refine U hU
  obtain ⟨e, he⟩ := univ d.T hsin
    (metrizable_weight_of_surjective d.f d.cont hsurj hK hW)
  rw [he.toIsInducing.nhds_eq_comap, map_one, mem_comap] at hv
  obtain ⟨W, hw, hwv⟩ := hv
  exact ⟨e.comp d.f, he.continuous.comp d.cont, W, hw, fun _ hx => hsub (hwv hx)⟩

/-- At most K coordinates recover the entire guest topology. All other
coordinates are trivial. -/
theorem UniversalMetrizableSINGroupAt.power [IsTopologicalGroup H]
    (univ : UniversalMetrizableSINGroupAt H K) (hK : ℵ₀ ≤ K) :
    UniversalSINGroupAt (K.ord.ToType → H) K := by
  classical
  intro X gX tX tgX sepX hX hW
  obtain ⟨B, hB, hcard⟩ := hW
  let J := {U : B // (1 : X) ∈ U.val}
  have hJ : #J ≤ #K.ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    exact (Cardinal.mk_subtype_le _).trans hcard
  obtain ⟨i⟩ := (Cardinal.le_def _ _).mp hJ
  choose f hf W hw hsub using fun j : J =>
    univ.coordinate hK hX ⟨B, hB, hcard⟩ ((hB.isOpen j.val.property).mem_nhds j.property)
  let p : K.ord.ToType → X →* H := Function.extend i f (fun _ => 1)
  have hp (j : J) : p (i j) = f j := i.injective.extend_apply _ _ _
  let F : X →* (K.ord.ToType → H) := MonoidHom.pi p
  have hc : Continuous F := by
    apply continuous_pi
    intro k
    change Continuous (p k)
    by_cases he : ∃ j, i j = k
    · obtain ⟨j, rfl⟩ := he
      rw [hp]
      exact hf j
    · simp only [p, Function.extend, dite_eq_right he]
      exact continuous_const
  refine ⟨F, IsInducing.isEmbedding (IsTopologicalGroup.isInducing_iff_nhds_one.mpr ?_)⟩
  apply le_antisymm
  · simpa only [map_one] using (hc.tendsto 1).le_comap
  · intro U hU
    obtain ⟨A, ha, h1, has⟩ := hB.mem_nhds_iff.mp hU
    let j : J := ⟨⟨A, ha⟩, h1⟩
    refine mem_comap.mpr ⟨{y | y (i j) ∈ W j},
      (continuous_apply (i j)).tendsto 1 (hw j), ?_⟩
    intro x hx
    change p (i j) x ∈ W j at hx
    rw [hp] at hx
    exact has (hsub j hx)

/-- Upgrade the positive metrizable SIN assertion of §16.4.10 to all
Hausdorff SIN groups, retaining the exact weight of the host. -/
theorem HasUniversalMetrizableSIN.toSIN (h : HasUniversalMetrizableSIN K)
    (hK : ℵ₀ < K) : HasUniversalSIN K ∧ HasNonmetrizableUniversalSIN K := by
  obtain ⟨H, g, t, tg, met, hs, hw, hu⟩ := h
  let _ := g
  let _ := t
  let _ := tg
  let _ := met
  obtain ⟨hp, hwp⟩ := hs.power hK.le hw
  have univ := hu.power hK.le
  exact ⟨⟨K.ord.ToType → H, inferInstance, inferInstance, inferInstance, inferInstance,
      hp, hwp, univ⟩,
    ⟨K.ord.ToType → H, inferInstance, inferInstance, inferInstance, inferInstance,
      hp, hwp, univ, power_not_metrizable hK hw⟩⟩

end

section
open scoped Cardinal Ordinal

/-- Arithmetic of the fixed weight in the two ambient universes of §16.4.10. -/
theorem aleph_omega_one_profile :
    (ℵ_ (ω_ 1) : Cardinal.{u}).IsSingular ∧
    (ℵ_ (ω_ 1) : Cardinal.{u}).ord.cof = ℵ_ 1 ∧
    Order.succ (ℵ_ (ω_ 1) : Cardinal.{u}).ord.cof = ℵ_ 2 ∧
    (ℵ_ 2 : Cardinal.{u}) < ℵ_ (ω_ 1) := by
  have hcof : (ℵ_ (ω_ 1) : Cardinal.{u}).ord.cof = ℵ_ 1 := by
    rw [Cardinal.ord_aleph, Ordinal.cof_omega (Cardinal.isSuccLimit_omega 1),
      Cardinal.cof_omega_one]
  refine ⟨Cardinal.isSingular_aleph_iff.mpr ⟨Cardinal.isSuccLimit_omega 1, ?_⟩,
    hcof, ?_, Cardinal.aleph_lt_aleph.mpr ?_⟩
  · rw [Cardinal.cof_omega_one, Cardinal.aleph_lt_aleph]
    exact Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  · rw [hcof, Cardinal.succ_aleph, one_add_one_eq_two]
  · exact (Ordinal.natCast_lt_omega0 (n := 2)).trans Ordinal.omega0_lt_omega_one

end

section
open IU.FixedGroupHosts
open Topology TopologicalSpace
open scoped Cardinal Ordinal

/-- Under the continuum equality in the extension of §16.4.10, the common
guest against a family of Hausdorff SIN hosts has size and weight exactly ℵ₂. -/
theorem continuum_aleph_omega_one_SIN_guest
    (hc : (Cardinal.continuum : Cardinal.{u}) = ℵ_ (ω_ 1))
    {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (hI : #I ≤ ℵ_ (ω_ 1)) (hw : ∀ i, WeightAtMost (H i) (ℵ_ (ω_ 1)))
    (hs : ∀ i, IsSIN (H i)) : CommonDiscreteGuest H (ℵ_ 2) := by
  obtain ⟨hsg, _, he, _⟩ := aleph_omega_one_profile.{u}
  rw [← he]
  exact central_involution_nonseparation le_rfl
    (hc.symm.trans Cardinal.two_power_aleph0.symm) hsg H hI hw
    (fun i => (hs i).residuallyMetrizable)

/-- Negative branch in the ambient universe of the extension. -/
theorem continuum_aleph_omega_one_no_universal_SIN
    (hc : (Cardinal.continuum : Cardinal.{u}) = ℵ_ (ω_ 1)) :
    ¬ HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) := by
  rintro ⟨H, gH, tH, tgH, sepH, hsH, hwH, hu⟩
  let _ := gH
  let _ := tH
  let _ := tgH
  let _ := sepH
  obtain ⟨hsg, _, _, hlt⟩ := aleph_omega_one_profile.{u}
  have hone : #(ULift.{u} Unit) ≤ (ℵ_ (ω_ 1) : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_unit, Cardinal.lift_one]
    exact Cardinal.one_le_aleph0.trans hsg.aleph0_le
  obtain ⟨S, gS, tS, _, hdS, tgS, _, hsS, hwS, z, _, hz, kill⟩ :=
    continuum_aleph_omega_one_SIN_guest hc (fun _ : ULift.{u} Unit => H)
      hone (fun _ => hwH.1) (fun _ => hsH)
  let _ := gS
  let _ := tS
  let _ := hdS
  let _ := tgS
  obtain ⟨B, hB, hb⟩ := hwS.1
  obtain ⟨f, hf⟩ := hu S hsS ⟨B, hB, hb.trans hlt.le⟩
  have he : z = 1 := hf.injective ((kill (ULift.up ()) f).trans (map_one f).symm)
  exact Nat.prime_two.ne_one (hz.symm.trans (by rw [he, orderOf_one]))

/-- The ground hypothesis of §16.4.10 in the form used by the pinned
small-forcing sources. -/
def GCH : Prop := ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal.{u}) ^ c = Order.succ c

/-- Positive branch. Only the preceding corollary's *metrizable* GCH result
is used as input. The unrestricted host and its embeddings are constructed. -/
theorem gch_universal_SIN_of_metrizable
    (hmetric : GCH.{u} → HasUniversalMetrizableSIN (ℵ_ (ω_ 1) : Cardinal.{u})) :
    GCH.{u} → HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) ∧
      HasNonmetrizableUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) := by
  intro h
  exact (hmetric h).toSIN (Cardinal.aleph0_lt_aleph_one.trans (Cardinal.aleph_lt_aleph.mpr
    (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)))

/-- Corollary 16.4.11, Boundary-of-Universality.tex:3786–3791.
The two implications are evaluated in their respective ambient universes.
The §16.4.10 metrizable existence result is an explicit parameter.
This theorem does not construct the ground or extension models. -/
theorem beyond_metrizable_hosts :
    (∀ {δ K : Cardinal.{u}}, ℵ₀ ≤ δ → K = 2 ^ δ → K.IsSingular →
      ∀ {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
        [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)], #I ≤ K →
        (∀ i, WeightAtMost (H i) K) → (∀ i, ResiduallyMetrizable (H i)) →
        CommonDiscreteGuest H (Order.succ K.ord.cof)) ∧
    ((Cardinal.continuum : Cardinal.{u}) = ℵ_ (ω_ 1) →
      ¬ HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) ∧
    ((GCH.{u} → HasUniversalMetrizableSIN (ℵ_ (ω_ 1) : Cardinal.{u})) →
      GCH.{u} → HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) ∧
        HasNonmetrizableUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) :=
  ⟨@central_involution_nonseparation.{u}, continuum_aleph_omega_one_no_universal_SIN,
    gch_universal_SIN_of_metrizable⟩

end

end InvariantsUniversality.OmittedGroup.Metric
