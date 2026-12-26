import IU931CZeroTurbulence
import IU931HyperDichotomy
import IU931TransportDist

/-! A finite list of distinct points of one orbit carries the real-valued
transporter metric. Its topology is the original discrete topology, so the
product reading and its category statement stay on the given fan. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Filter Set Topology

universe u w

variable {G : Type w} [Group G] [MetricSpace G]
    {X : Type u} [TopologicalSpace X] [T1Space X] [MulAction G X] [ContinuousSMul G X]

private theorem transport_ne_zero {x y : X} (h : x ≠ y) : transportDist G x y ≠ 0 := by
  have c : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
  have u : (1 : G) ∈ (fun g : G => g • x) ⁻¹' ({y}ᶜ : Set X) := by
    simpa using h
  obtain ⟨ε, pos, inside⟩ :=
    Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage c) _ u
  intro eq
  have d : transportDist G x y < ENNReal.ofReal ε :=
    eq.trans_lt (ENNReal.ofReal_pos.mpr pos)
  obtain ⟨g, hg, hit⟩ := (transport_lt pos).mp d
  exact inside hg hit

@[instance_reducible] private noncomputable def pivotMetric {Y : Type} [Finite Y] [TopologicalSpace Y]
    [DiscreteTopology Y] (p : Y → X) (inj : Function.Injective p)
    (orb : ∀ i j, orbitRel G (p i) (p j))
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b) : MetricSpace Y := by
  let d (i j : Y) := (transportDist G (p i) (p j)).toReal
  have fin (i j : Y) : transportDist G (p i) (p j) ≠ ⊤ :=
    ((transport_finite _ _).mpr (orb i j)).ne
  have pos {i j : Y} (ne : i ≠ j) : 0 < d i j :=
    ENNReal.toReal_pos (transport_ne_zero (inj.ne ne)) (fin i j)
  refine MetricSpace.ofDistTopology d ?_ ?_ ?_ ?_ ?_
  · intro i
    simp [d, transport_self]
  · intro i j
    exact congrArg ENNReal.toReal (transport_symm ri (p i) (p j))
  · intro i j k
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin i j, fin j k⟩)
      (transport_triangle ri (p i) (p j) (p k))).trans_eq (ENNReal.toReal_add (fin i j) (fin j k))
  · intro S
    refine ⟨fun _ i hi => ?_, fun _ => isOpen_discrete S⟩
    have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, d i j < ε → j ∈ S := by
      refine eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · exact Eventually.of_forall fun _ _ => h ▸ hi
      · filter_upwards [(eventually_lt_nhds (pos h)).filter_mono nhdsWithin_le_nhds] with ε hε
        exact fun lt => (not_lt_of_ge hε.le lt).elim
    exact ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and near).exists
  · intro i j h
    exact by_contra fun ne => (pos ne).ne' h

variable [MeasurableSpace X] [BorelSpace X]

theorem pivot_turbulence {a : ℕ → ℕ} (p : ∀ n, Fin (a n + 2) → X)
    (pinj : ∀ n, Function.Injective (p n))
    (po : ∀ n i j, orbitRel G (p n i) (p n j))
    (mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (a n + 1),
      transportDist G (p n i.castSucc) (p n i.succ) < ENNReal.ofReal ε)
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (hc : OrbitCompact.Classifiable (orbitRel G (X := X)))
    (ψ : Fan a → X) (cont : Continuous ψ)
    (imp : ∀ x y : Fan a, (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      transportDist G (p n (x n)) (p n (y n)) < ENNReal.ofReal ε) → orbitRel G (ψ x) (ψ y)) :
    ∃ x, ¬ IsMeagre {y | orbitRel G (ψ x) (ψ y)} := by
  obtain ⟨arity, f, mf, classifies⟩ := hc
  have mfψ : Measurable (f ∘ ψ) := mf.comp cont.measurable
  let d : ∀ n, MetricSpace (Fin (a n + 2)) :=
    fun n => pivotMetric (p n) (pinj n) (po n) ri
  have adj (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i j : Fin (a n + 2),
      i.val + 1 = j.val → @dist _ (d n).toDist i j < ε := by
    filter_upwards [mesh ε hε] with n hn
    intro i j hij
    let t : Fin (a n + 1) := ⟨i.val, by omega⟩
    have eqi : i = t.castSucc := Fin.ext rfl
    have eqj : j = t.succ := Fin.ext hij.symm
    rw [eqi, eqj]
    exact ENNReal.toReal_lt_of_lt_ofReal (hn t)
  have rel (x y : Fan a) (h : Tendsto (fun n => @dist _ (d n).toDist (x n) (y n)) atTop (𝓝 0)) :
      OrbitCompact.RelIso arity ((f ∘ ψ) x) ((f ∘ ψ) y) := by
    apply (classifies _ _).mp
    apply imp
    intro ε hε
    filter_upwards [h.eventually_lt_const hε] with n hn
    have fin := ((transport_finite _ _).mpr (po n (x n) (y n))).ne
    apply (ENNReal.toReal_lt_toReal fin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hε.le]
    exact hn
  obtain ⟨x, large⟩ := @czero_turbulence (fun n => Fin (a n + 2)) _ d a _ _ _
    (fun _ => Equiv.refl _) adj arity (f ∘ ψ) mfψ rel
  exact ⟨x, fun small => large (small.mono fun _ h => (classifies _ _).mpr h)⟩

end InvariantsUniversality.ProductsAndOrbit931
