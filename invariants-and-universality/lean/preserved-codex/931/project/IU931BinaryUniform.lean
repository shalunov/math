import IU931TransportLimit
import IU931FanMeagre

/-! The binary uniform pseudometric argument for the transporter distance.
A nonmeager orbit preimage would force all finite truncations of the all-true
point to be Cauchy, and hence force both constant points into that orbit
relation with one another. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function Filter PiNat
open HKLColoring (graphOf)
open JPCube (Cantor)
open scoped Topology

universe u w

private def spliceBits (n : ℕ) (x y : Cantor) : Cantor :=
  fun j => if j < n then x j else y j

private theorem residual_splice (n : ℕ) (x : Cantor) :
    Tendsto (spliceBits n x) (residual Cantor) (residual Cantor) := by
  let d (j : ℕ) (b : Bool) := if j < n then x j else b
  change Tendsto (Pi.map d) _ _
  apply tendsto_residual_of_isOpenMap (Continuous.piMap fun _ => continuous_of_discreteTopology)
  apply IsOpenMap.piMap (fun _ _ _ => isOpen_discrete _)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop n] with j hj
  exact fun b => ⟨b,ite_eq_right (not_lt.mpr hj)⟩

/-- Realize both middle blocks with a common initial segment and a common
tail inside a nonmeager Baire set. -/
private theorem middle_blocks {A : Set Cantor} (bp : BaireMeasurableSet A)
    (large : ¬ IsMeagre A) :
    ∃ (l : ℕ) (a : Cantor), ∀ n ≥ l, ∀ m ≥ n, ∀ x y : Cantor, ∃ t : Cantor,
      spliceBits m (spliceBits n a x) t ∈ A ∧ spliceBits m (spliceBits n a y) t ∈ A := by
  obtain ⟨U,op,eq⟩ := bp.residualEq_isOpen
  have good := eventuallyEqSet_iff.mp eq
  have ne : U.Nonempty := by
    by_contra h
    exact large (good.mono fun x hx ha => h ⟨x,hx.mp ha⟩)
  obtain ⟨a,ha⟩ := ne
  obtain ⟨l,_,sub⟩ := JPCube.exists_prefix op ha 0
  refine ⟨l,a,?_⟩
  intro n hn m hm x y
  have hit (b : Cantor) : ∀ᶠ t in residual Cantor,
      spliceBits m (spliceBits n a b) t ∈ A := by
    filter_upwards [(residual_splice m (spliceBits n a b)).eventually good] with t ht
    apply ht.mpr
    apply sub
    refine mem_cylinder_iff.mpr fun j hj => ?_
    have jl := hj.trans_le hn
    simp only [spliceBits, ite_eq_left jl, ite_eq_left (jl.trans_le hm)]
  exact (dense_of_mem_residual ((hit x).and (hit y))).nonempty

variable {G : Type w} [Group G] [MetricSpace G] [PolishSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {ψ : Cantor → X}

private theorem small_cell (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (cψ : Continuous ψ) (z : X) (large : ¬ IsMeagre {x | orbitRel G z (ψ x)})
    {r : ℝ} (hr : 0 < r) :
    ∃ A : Set Cantor, MeasurableSet A ∧ ¬ IsMeagre A ∧
      ∀ x ∈ A, ∀ y ∈ A, transportDist G (ψ x) (ψ y) < ENNReal.ofReal r := by
  obtain ⟨A,ma,cov,diam⟩ := transport_borel_cover bor ri z hr
  have some : ∃ j, ¬ IsMeagre (ψ ⁻¹' A j) := by
    by_contra! h
    apply large
    apply (isMeagre_iUnion h).mono
    intro x hx
    have hy : ψ x ∈ {y | transportDist G z y < ⊤} := (transport_finite z _).mpr hx
    rw [cov] at hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨j,hj⟩ := some
  exact ⟨ψ ⁻¹' A j, (ma j).preimage cψ.measurable, hj, fun _ hx _ hy => diam j _ hx _ hy⟩

/-- With both uniformity estimates, a single pair of inequivalent constant
branches rules out every nonmeager orbit preimage. -/
theorem binary_meagre [CompleteSpace G]
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (cψ : Continuous ψ)
    (P : ∀ r : ℝ, 0 < r → ∃ N, ∀ n ≥ N, ∀ b c d e : Cantor,
      (∀ j < n, b j = c j) → (∀ j < n, d j = e j) →
      (∀ j ≥ n, b j = d j) → (∀ j ≥ n, c j = e j) →
      transportDist G (ψ b) (ψ c) < ENNReal.ofReal (r/2) →
      transportDist G (ψ d) (ψ e) < ENNReal.ofReal r)
    (T : ∀ r : ℝ, 0 < r → ∃ N, ∀ n ≥ N, ∀ b c d e : Cantor,
      (∀ j ≥ n, b j = c j) → (∀ j ≥ n, d j = e j) →
      (∀ j < n, b j = d j) → (∀ j < n, c j = e j) →
      transportDist G (ψ b) (ψ c) < ENNReal.ofReal (r/2) →
      transportDist G (ψ d) (ψ e) < ENNReal.ofReal r)
    (fo : ∀ (n : ℕ) (b c : Cantor), (∀ j ≥ n, b j = c j) → orbitRel G (ψ b) (ψ c))
    (ne : ¬ orbitRel G (ψ (fun _ => false)) (ψ (fun _ => true))) (z : X) :
    IsMeagre {x | orbitRel G z (ψ x)} := by
  by_contra large
  let u (i : ℕ) : Cantor := fun j => if j < i then true else false
  have lim : Tendsto u atTop (𝓝 (fun _ => true)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop j] with i hi
    exact ite_eq_left hi
  have cau (r : ℝ) (hr : 0 < r) : ∃ n, ∀ i ≥ n, ∀ j ≥ n,
      transportDist G (ψ (u i)) (ψ (u j)) < ENNReal.ofReal r := by
    obtain ⟨N,pre⟩ := P r hr
    obtain ⟨M,tail⟩ := T (r/2) (half_pos hr)
    obtain ⟨A,ma,ha,diam⟩ := small_cell bor ri cψ z large (half_pos (half_pos hr))
    obtain ⟨l,a,hits⟩ := middle_blocks ma.baireMeasurableSet ha
    let n := max N l
    refine ⟨n,?_⟩
    intro i hi j hj
    let m := max M (max i j)
    have im : i ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have jm : j ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨t,ht,ht'⟩ := hits n (le_max_right _ _) m (hi.trans im) (u i) (u j)
    let b := spliceBits n a (u i)
    let c := spliceBits n a (u j)
    apply pre n (le_max_left _ _) b c (u i) (u j)
    · intro k hk
      simp only [b,c,spliceBits,ite_eq_left hk]
    · intro k hk
      simp only [u,ite_eq_left (hk.trans_le hi),ite_eq_left (hk.trans_le hj)]
    · exact fun _ hk => ite_eq_right (not_lt.mpr hk)
    · exact fun _ hk => ite_eq_right (not_lt.mpr hk)
    apply tail m (le_max_left _ _) (spliceBits m b t) (spliceBits m c t) b c
    · intro k hk
      simp only [spliceBits,ite_eq_right (not_lt.mpr hk)]
    · intro k hk
      have nk := not_lt.mpr ((hi.trans im).trans hk)
      simp only [b,c,spliceBits,u,ite_eq_right nk,ite_eq_right (not_lt.mpr (im.trans hk)),
        ite_eq_right (not_lt.mpr (jm.trans hk))]
    · exact fun _ hk => ite_eq_left hk
    · exact fun _ hk => ite_eq_left hk
    · exact diam _ ht _ ht'
  obtain ⟨n,hn⟩ := transport_limit ri ((cψ.tendsto _).comp lim) cau 1 zero_lt_one
  apply ne
  apply (orbitRel G).trans (fo n (fun _ => false) (u n)
    (fun _ h => (ite_eq_right (not_lt.mpr h)).symm))
  exact (transport_finite _ _).mp ((hn n le_rfl).trans ENNReal.ofReal_lt_top)

end InvariantsUniversality.ProductsAndOrbit931
