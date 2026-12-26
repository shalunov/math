import IU931HyperDichotomy
import IU931TransportDist
import IU931Chains

/-! Category obstruction for the finite fan. All digits of a sufficiently
late split can be realized simultaneously inside any nonmeager Baire set. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter Function PiNat
open HKLColoring (graphOf)

universe u w
variable {a : ℕ → ℕ} {s : ℕ → Fan a} {X : Type u}

/-- Replacing the digits through m is an open continuous map on the fan. -/
theorem forkAt_continuous_open (s : ℕ → Fan a) (m : ℕ) (i : Fin (a m+2)) :
    Continuous (forkAt s m i) ∧ IsOpenMap (forkAt s m i) := by
  let d (j : ℕ) (z : Fin (a j+2)) := if j ≤ m then update (s m) m i j else z
  have eq : forkAt s m i = Pi.map d := by
    funext x j
    rcases lt_trichotomy j m with h | rfl | h
    · simp [forkAt, d, h, h.le, h.ne]
    · simp [forkAt, d]
    · simp [forkAt, d, h.not_ge, h.not_gt, h.ne']
  rw [eq]
  refine ⟨Continuous.piMap fun j => continuous_of_discreteTopology,
    IsOpenMap.piMap (fun _ _ _ => isOpen_discrete _) ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop m] with j hj
  exact fun y => ⟨y, ite_eq_right hj.not_ge⟩

theorem fan_meagre (rich : ∀ l (x : Fan a), ∃ n ≥ l, ∀ j < l, s n j = x j)
    {A : Set (Fan a)} (bp : BaireMeasurableSet A) (N : ℕ)
    (miss : ∀ m ≥ N, ∀ x, ¬ ∀ i, forkAt s m i x ∈ A) : IsMeagre A := by
  obtain ⟨U, op, eq⟩ := bp.residualEq_isOpen
  have good := eventuallyEqSet_iff.mp eq
  by_contra hn
  have ne : U.Nonempty := by
    by_contra he
    exact hn (good.mono fun x h hx => he ⟨x,h.mp hx⟩)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨_,⟨b,l,rfl⟩,_,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun j => Fin (a j+2))).exists_subset_of_mem_open hx op
  obtain ⟨m,hm,agree⟩ := rich (max N l) b
  have all : ∀ᶠ y in residual (Fan a), ∀ i, forkAt s m i y ∈ A := by
    apply eventually_countable_forall.mpr
    intro i
    obtain ⟨c,o⟩ := forkAt_continuous_open s m i
    filter_upwards [(tendsto_residual_of_isOpenMap c o).eventually good] with y hy
    apply hy.mpr
    apply sub
    refine mem_cylinder_iff.mpr fun j hj => ?_
    have h := hj.trans_le (le_max_right N l)
    exact (ite_eq_left (h.trans_le hm)).trans (agree j h)
  obtain ⟨y,hy⟩ := (dense_of_mem_residual all).nonempty
  exact miss m ((le_max_left _ _).trans hm) y hy

/-- A decreasing family admitting a tree homomorphism cannot have a
countable independent Borel cover, even with a different level on each set. -/
theorem hyper_incompatible [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {H : ℕ → ∀ r : ℕ, Set (Fin (r+2) → X)}
    (anti : ∀ r, Antitone fun m => H m r) (cover : HyperCover H) (hom : TreeHom H) :
    False := by
  obtain ⟨A,m,ma,cov,ind⟩ := cover
  obtain ⟨b,t,φ,cφ,rich,edges⟩ := hom
  have small (j : ℕ) : IsMeagre (φ ⁻¹' A j) := by
    apply fan_meagre rich ((ma j).preimage cφ.measurable).baireMeasurableSet (m j)
    intro n hn x
    exact ind j (b n) _ (anti (b n) hn (edges n x))
  apply not_isMeagre_of_isOpen (isOpen_univ (X := Fan b)) univ_nonempty
  apply (isMeagre_iUnion small).mono
  intro x _
  obtain ⟨j,hj⟩ := cov (φ x)
  exact mem_iUnion.mpr ⟨j,hj⟩

/-- Pulling the genuine orbit relation back along the homomorphism
gives meager classes. A whole split cannot fit inside a piece of
diameter strictly below the forbidden endpoint scale. -/
theorem fan_orbit_meagre {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (ri : ∀ g b c : G, dist (b * g) (c * g) = dist b c)
    {k : ℕ} {φ : Fan a → X} (cφ : Continuous φ)
    (rich : ∀ l (x : Fan a), ∃ n ≥ l, ∀ j < l, s n j = x j)
    (edges : ∀ m x, (fun i => φ (forkAt s m i x)) ∈ HChain G k m (a m))
    (y : X) : IsMeagre {x | orbitRel G y (φ x)} := by
  have pos : 0 < (1/2 : ℝ)^k := by positivity
  obtain ⟨A,ma,cov,diam⟩ := transport_borel_cover bor ri y pos
  have small (j : ℕ) : IsMeagre (φ ⁻¹' A j) := by
    apply fan_meagre rich ((ma j).preimage cφ.measurable).baireMeasurableSet 0
    intro m _ x all
    apply (edges m x).2.2
    exact (transport_lt pos).mp (diam j _ (all 0) _ (all (Fin.last (a m+1))))
  apply (isMeagre_iUnion small).mono
  intro x hx
  have hy : φ x ∈ {z | transportDist G y z < ⊤} := (transport_finite y _).mpr hx
  rw [cov] at hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨j,hj⟩

end InvariantsUniversality.ProductsAndOrbit931
