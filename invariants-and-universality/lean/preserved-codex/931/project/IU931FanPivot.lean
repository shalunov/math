import IU931FanMeagre
import IU931PivotMetric

/-! Prefix connectivity and the category obstruction after thinning a fan. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Filter Set Function Topology
open HKLColoring (graphOf)

universe u w
variable {G : Type w} [Group G] [MetricSpace G] {X : Type u} [MulAction G X]
    {a : ℕ → ℕ} {k : ℕ}

private theorem chain_orbit {m r : ℕ} {t : Fin (r + 2) → X} (h : t ∈ HChain G k m r) :
    ∀ i j, orbitRel G (t i) (t j) := by
  have path (i : Fin (r + 2)) : orbitRel G (t 0) (t i) := by
    induction i using Fin.induction with
    | zero => exact (orbitRel G).refl _
    | succ i ih =>
      obtain ⟨g, _, eq⟩ := h.2.1 i
      exact (orbitRel G).trans ih ⟨g, eq⟩
  exact fun i j => (orbitRel G).trans ((orbitRel G).symm (path i)) (path j)

/-- All finite prefix changes preserve the orbit. At the last changed
coordinate, first move both prefixes to the prescribed fork. -/
theorem fan_prefix_orbit {s : ℕ → Fan a} {φ : Fan a → X}
    (edges : ∀ m x, (fun i => φ (forkAt s m i x)) ∈ HChain G k m (a m)) :
    ∀ p (x y : Fan a), (∀ j ≥ p, x j = y j) → orbitRel G (φ x) (φ y) := by
  intro p
  induction p with
  | zero =>
    intro x y h
    rw [show x = y from funext fun j => h j (Nat.zero_le _)]
  | succ p ih =>
    intro x y h
    refine (orbitRel G).trans (ih x (forkAt s p (x p) x) ?_)
      ((orbitRel G).trans (chain_orbit (edges p x) (x p) (y p))
        (ih (forkAt s p (y p) x) y ?_))
    · intro j hj
      simp only [forkAt, ite_eq_right hj.not_gt, update_eq_self]
    · intro j hj
      rcases hj.eq_or_lt with rfl | lt
      · simp [forkAt]
      · simp [forkAt, lt.not_gt, lt.ne', h j lt]

variable [PolishSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]

/-- Small diameter in a cylinder transfers to the reference prefix.
The forbidden endpoint move then makes every pulled-back orbit meagre.
Classification would give a nonmeagre orbit if all null sequences of
coordinate distances yielded orbit pairs. -/
theorem thinned_turbulence
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (ri : ∀ g b c : G, dist (b * g) (c * g) = dist b c)
    (classif : OrbitCompact.Classifiable (orbitRel G (X := X)))
    (ψ : Fan a → X) (cψ : Continuous ψ) (ρ : Fan a)
    (edge : ∀ m (x : Fan a), (∀ j < m, x j = ρ j) →
      (fun i => ψ (update x m i)) ∈ HChain G k m (a m))
    (P : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ b c d e : Fan a,
      (∀ j < n, b j = c j) → (∀ j < n, d j = e j) →
      (∀ j ≥ n, b j = d j) → (∀ j ≥ n, c j = e j) →
      transportDist G (ψ b) (ψ c) < ENNReal.ofReal (r/2) →
      transportDist G (ψ d) (ψ e) < ENNReal.ofReal r) :
    ∃ x y : Fan a, (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      transportDist G (ψ (update ρ n (x n))) (ψ (update ρ n (y n))) < ENNReal.ofReal ε) ∧
      ¬ orbitRel G (ψ x) (ψ y) := by
  let p (n : ℕ) (i : Fin (a n + 2)) := ψ (update ρ n i)
  have chain (n : ℕ) : p n ∈ HChain G k n (a n) := edge n ρ fun _ _ => rfl
  have mesh (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i : Fin (a n + 1),
      transportDist G (p n i.castSucc) (p n i.succ) < ENNReal.ofReal ε := by
    have lim : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [lim.eventually_lt_const hε] with n hn
    intro i
    obtain ⟨g, hg, eq⟩ := (chain n).2.1 i
    exact (transport_lt hε).mpr ⟨g, Metric.ball_subset_ball hn.le hg, eq⟩
  by_contra no
  have imp (x y : Fan a) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      transportDist G (p n (x n)) (p n (y n)) < ENNReal.ofReal ε) :
      orbitRel G (ψ x) (ψ y) :=
    by_contra fun ne => no ⟨x,y,h,ne⟩
  obtain ⟨x,large⟩ := pivot_turbulence p (fun n => (chain n).1)
    (fun n => chain_orbit (chain n)) mesh ri classif ψ cψ imp
  apply large
  let r := (1/2 : ℝ)^k
  have pos : 0 < r := by unfold r; positivity
  obtain ⟨N,hN⟩ := P r pos
  obtain ⟨A,ma,cov,diam⟩ := transport_borel_cover bor ri (ψ x) (half_pos pos)
  obtain ⟨t,ht⟩ := rich_baire
  let s (m : ℕ) : Fan a := fun j => wrap (a j) (t m j)
  have rich (l : ℕ) (u : Fan a) : ∃ m ≥ l, ∀ j < l, s m j = u j := by
    obtain ⟨m,hm,h⟩ := ht l (toBaire u)
    refine ⟨m,hm,fun j hj => Fin.ext ?_⟩
    change t m j % (a j+2) = (u j).val
    rw [h j hj]
    exact Nat.mod_eq_of_lt (u j).isLt
  have small (i : ℕ) : IsMeagre (ψ ⁻¹' A i) := by
    apply fan_meagre rich ((ma i).preimage cψ.measurable).baireMeasurableSet N
    intro m hm y all
    let z : Fan a := fun j => if j < m then ρ j else y j
    have prefixZ (j : ℕ) (hj : j < m) : z j = ρ j := by
      exact ite_eq_left hj
    have tailZ (j : ℕ) (hj : m ≤ j) : z j = y j := by
      exact ite_eq_right hj.not_gt
    have tail (v : Fin (a m+2)) (j : ℕ) (hj : j ≥ m) :
        forkAt s m v y j = update z m v j := by
      rcases hj.eq_or_lt with rfl | lt
      · simp [forkAt]
      · simp [forkAt, lt.not_gt, lt.ne', tailZ j lt.le]
    let L := Fin.last (a m+1)
    apply (edge m z prefixZ).2.2
    apply (transport_lt pos).mp
    exact hN m hm (forkAt s m 0 y) (forkAt s m L y) (update z m 0) (update z m L)
      (fun j hj => by simp [forkAt, hj]) (fun j hj => by simp [hj.ne])
      (tail 0) (tail L) (diam i _ (all 0) _ (all L))
  apply (isMeagre_iUnion small).mono
  intro y hy
  have h : ψ y ∈ {z | transportDist G (ψ x) z < ⊤} := (transport_finite _ _).mpr hy
  rw [cov] at h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨i,hi⟩

end InvariantsUniversality.ProductsAndOrbit931
