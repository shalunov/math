import IU931FiniteTurbulenceWindow
import IUTailTurbulenceLabelledPathsStock
import IUPermutationFiniteFixStock
import IURelationalModelPermutationStock
import IU911Structures

/-! A nonmeagre isomorphism class for countable-structure readings of finite-coordinate motions. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set Function Topology Filter PiNat
open MarkedFreeze.TailTurbulence BorelCategory PolishPermutation

universe u v w
variable {Z : ℕ → Type u} [∀ n, Fintype (Z n)] [∀ n, MetricSpace (Z n)]
variable {Y : Type v} [MulAction (Equiv.Perm ℕ) Y]

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

private def witnesses (f : (∀ i, Z i) → Y) (C : Set (∀ i, Z i)) (base : Y)
    (n : ℕ) (p : Equiv.Perm ℕ) : Set (∀ i, Z i) :=
  {y | y ∈ C ∧ ∃ q : Equiv.Perm ℕ, TwoPrefixEq n q p ∧ q • base = f y}

/-- A path of closures yields an actual orbit point. At stage n, read a
witness from the n-cylinder of the limit point. These witnesses themselves
agree on the two permutation prefixes needed for convergence. -/
private theorem read_closures [TopologicalSpace Y] [T2Space Y] [ContinuousSMul (Equiv.Perm ℕ) Y]
    {f : (∀ i, Z i) → Y} {C D : Set (∀ i, Z i)} (cd : C ⊆ D) (cf : ContinuousOn f D)
    {base : Y} {x : ∀ i, Z i} (xd : x ∈ D) (p : ℕ → Equiv.Perm ℕ)
    (coh : ∀ n, TwoPrefixEq n (p (n+1)) (p n))
    (cl : ∀ n, x ∈ closure (witnesses f C base n (p n))) :
    sourceOrbit (Equiv.Perm ℕ) base (f x) := by
  have obtainAt (n : ℕ) : ∃ y ∈ cylinder x n, y ∈ C ∧
      ∃ q : Equiv.Perm ℕ, TwoPrefixEq n q (p n) ∧ q • base = f y :=
    mem_closure_iff.mp (cl n) _ (isOpen_cylinder Z x n) (self_mem_cylinder x n)
  choose y near good q eq act using obtainAt
  have coh' (n : ℕ) : TwoPrefixEq n (q (n+1)) (q n) := by
    intro j hj
    obtain ⟨a, a'⟩ := eq (n+1) j (Nat.lt_succ_of_lt hj)
    obtain ⟨b, b'⟩ := coh n j hj
    obtain ⟨c, c'⟩ := eq n j hj
    exact ⟨a.trans (b.trans c.symm), a'.trans (b'.trans c'.symm)⟩
  obtain ⟨g, lim⟩ := exact_two_prefix_chain_converges q coh'
  have ty : Tendsto y atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    exact (mem_cylinder_iff.mp (near n) j hn).symm
  have within : Tendsto y atTop (𝓝[D] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ty, Eventually.of_forall fun n => cd (good n)⟩
  have ta : Tendsto (fun n => q n • base) atTop (𝓝 (g • base)) :=
    lim.smul tendsto_const_nhds
  exact ⟨g, tendsto_nhds_unique (ta.congr' (Eventually.of_forall act)) ((cf x xd).tendsto.comp within)⟩

/-- A label consists only of a permutation and a nonempty open region in
the closure of its witness set. Regions at level n also satisfy the nth
open condition defining the continuity domain. -/
private theorem permutation_labels [TopologicalSpace Y] [T2Space Y]
    [ContinuousSMul (Equiv.Perm ℕ) Y]
    {f : (∀ i, Z i) → Y} {C D : Set (∀ i, Z i)} (cd : C ⊆ D)
    (gd : IsGδ D) (cf : ContinuousOn f D) (a : ∀ i, Z i) (ha : a ∈ C)
    (spread : ∀ n (p : Equiv.Perm ℕ) x, x ∈ C → p • f a = f x →
      x ∈ interior (closure (witnesses f C (f a) n p))) :
    ¬ IsMeagre {x | sourceOrbit (Equiv.Perm ℕ) (f a) (f x)} := by
  obtain ⟨W, op, domain⟩ := gd.eq_iInter_nat
  let A (n : ℕ) := {b : Equiv.Perm ℕ × Set (∀ i, Z i) //
    IsOpen b.2 ∧ b.2.Nonempty ∧ b.2 ⊆ W n ∩ closure (witnesses f C (f a) n b.1)}
  let r (n : ℕ) (b : A n) := b.val.2
  let link (n : ℕ) (b : A n) (d : A (n+1)) := TwoPrefixEq n d.val.1 b.val.1
  have label (n : ℕ) (p : Equiv.Perm ℕ) {x : ∀ i, Z i} (hx : x ∈ C) (e : p • f a = f x)
      {U : Set (∀ i, Z i)} (o : IsOpen U) (xu : x ∈ U) :
      ∃ b : A n, b.val.1 = p ∧ r n b ⊆ U := by
    have xw : x ∈ W n := mem_iInter.mp (domain ▸ cd hx : x ∈ ⋂ j, W j) n
    let L := interior (closure (witnesses f C (f a) n p))
    exact ⟨⟨(p, U ∩ (W n ∩ L)), o.inter ((op n).inter isOpen_interior),
      ⟨x, xu, xw, spread n p x hx e⟩, fun _ h => ⟨h.2.1, interior_subset h.2.2⟩⟩,
      rfl, inter_subset_left⟩
  obtain ⟨first, _⟩ := label 0 1 ha (one_smul _ _) isOpen_univ (mem_univ _)
  have grow (n : ℕ) (b : A n) (U : Set (∀ i, Z i)) (o : IsOpen U) (ne : U.Nonempty)
      (sub : U ⊆ r n b) : ∃ d : A (n+1), link n b d ∧ r (n+1) d ⊆ U := by
    obtain ⟨x, hx⟩ := ne
    obtain ⟨y, yu, yc, p, matchp, act⟩ :=
      mem_closure_iff.mp (b.property.2.2 (sub hx)).2 _ o hx
    obtain ⟨d, eq, inside⟩ := label (n+1) p yc act o yu
    exact ⟨d, show TwoPrefixEq n d.val.1 b.val.1 from eq.symm ▸ matchp, inside⟩
  obtain ⟨Q, large, paths⟩ := nonmeagre_compatible_labelled_paths A r link
    (fun _ b => b.property.1) (fun _ b => b.property.2.1) grow first
  intro small
  apply large (small.mono ?_)
  intro x hx
  obtain ⟨b, _, mem, chain⟩ := paths x hx
  have both (n : ℕ) := (b n).property.2.2 (mem n)
  have xd : x ∈ D := domain.symm ▸ mem_iInter.mpr (fun n => (both n).1)
  exact read_closures cd cf xd (fun n => (b n).val.1) chain (fun n => (both n).2)

variable [∀ n, Nonempty (Z n)] [∀ n, MeasurableSpace (Z n)] [∀ n, BorelSpace (Z n)]
variable {G : Type w} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [MulAction G (∀ n, Z n)] [ContinuousSMul G (∀ n, Z n)]

/-- A Borel reading in countable relational structures which respects
these moves up to isomorphism has a nonmeagre isomorphism fiber. -/
theorem finite_turbulence (moves : FiniteMoves G Z) {arity : ℕ → ℕ}
    (f : (∀ n, Z n) → OrbitCompact.RelModel arity) (mf : Measurable f)
    (hf : ∀ (g : G) x, OrbitCompact.RelIso arity (f x) (f (g • x))) :
    ∃ x, ¬ IsMeagre {y | OrbitCompact.RelIso arity (f x) (f y)} := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : PolishSpace (OrbitCompact.RelModel arity) := relModel_polish arity
  have read (g : G) (x : ∀ n, Z n) : sourceOrbit (Equiv.Perm ℕ) (f x) (f (g • x)) :=
    (relIso_eq_actual_orbit arity _ _).mp (hf g x)
  obtain ⟨e, sur⟩ := exists_surjective_nat (Finset ℕ)
  obtain ⟨C⟩ := motionCore_exists (fun i => fixFinite (e i)) mf read
  obtain ⟨a, ha⟩ := (dense_of_mem_residual C.residual_carrier).nonempty
  refine ⟨a, fun small => ?_⟩
  apply permutation_labels C.carrier_limits C.limit_gdelta C.limit_continuous a ha ?_
  · exact small.mono (fun _ h => (relIso_eq_actual_orbit arity _ _).mpr h)
  intro n p x hx eq
  obtain ⟨i, hi⟩ := sur (Finset.range n ∪ (Finset.range n).image p)
  refine interior_mono (closure_mono ?_) (finite_motion_window moves C i x hx)
  rintro y ⟨yc, g, move⟩
  have fixed : g.val ∈ fixFinite (Finset.range n ∪ (Finset.range n).image p) :=
    hi ▸ g.property
  refine ⟨yc, g.val * p, fixFinite_preserves_corrected_prefix p ⟨g.val, fixed⟩, ?_⟩
  rw [mul_smul, eq]
  exact move

end InvariantsUniversality.ProductsAndOrbit931
