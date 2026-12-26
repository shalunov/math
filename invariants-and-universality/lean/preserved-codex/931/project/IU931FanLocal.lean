import IU931FanTests

/-! Uniform tests at a gap in the finite fan. We stabilize both the
small transporter tests and a pair of nearby actual movers. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter PiNat TopologicalSpace HKLColoring

universe u w
variable {a : ℕ → ℕ} {s : ℕ → Fan a}
  {G : Type w} [Group G] [MetricSpace G] [PolishSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

def gapTest (G : Type w) [Group G] [MetricSpace G] {X : Type u} [MulAction G X]
    (n : ℕ) (x y u v : X) :=
  (∃ g h : G, g • x = y ∧ h • u = v ∧ dist g h < (1/2 : ℝ)^n) ∧
  ∀ j ≤ n, transportDist G x y < ENNReal.ofReal (denseSeq ℝ j) →
    transportDist G u v < ENNReal.ofReal (denseSeq ℝ j)

theorem fan_local (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    {φ : Fan a → X} (cφ : Continuous φ)
    (fo : ∀ p (x y : Fan a), (∀ j ≥ p, x j = y j) → orbitRel G (φ x) (φ y))
    (rich : ∀ l (x : Fan a), ∃ n ≥ l, ∀ j < l, s n j = x j) :
    ∃ (α : Fan a) (U : ℕ → Set (Fan a)) (L : ℕ → ℕ → ℕ),
      (∀ n, IsOpen (U n)) ∧ (∀ p (b : WordAt a p) n, writeFan b α ∈ U n) ∧
      (∀ l, ∃ n ≥ l, ∀ j < n, s n j = α j) ∧
      ∀ p n (b d : WordAt a p) (x y : Fan a), x ∈ ⋂ i, U i → y ∈ ⋂ i, U i →
        (∀ j < L p n, x j = α j) → (∀ j < L p n, y j = α j) →
        gapTest G n (φ (writeFan b x)) (φ (writeFan d x))
          (φ (writeFan b y)) (φ (writeFan d y)) := by
  classical
  let I := Σ p : ℕ, WordAt a p × WordAt a p × (ℕ × ℕ ⊕ ℕ)
  let A (i : ℕ × ℕ ⊕ ℕ) : Set (X × X) := match i with
    | .inl (n,j) => {z | move (Metric.ball (denseSeq G j) ((1/2 : ℝ)^n / 2)) z.1 z.2}
    | .inr j => {z | transportDist G z.1 z.2 < ENNReal.ofReal (denseSeq ℝ j)}
  have ma (i) : MeasurableSet (A i) := by
    rcases i with ⟨n,j⟩ | j
    · exact move_open_borel bor Metric.isOpen_ball
    · exact transport_borel bor _
  let B (i : I) := (fun x => (φ (writeFan i.2.1 x),φ (writeFan i.2.2.1 x))) ⁻¹' A i.2.2.2
  have mb (i) : MeasurableSet (B i) := (ma _).preimage
    (((cφ.comp (writeFan_open _).1).prodMk (cφ.comp (writeFan_open _).1)).measurable)
  let C (i : I × Bool) := if i.2 then B i.1 else (B i.1)ᶜ
  have bp (i) : BaireMeasurableSet (C i) := by
    unfold C
    split
    · exact (mb _).baireMeasurableSet
    · exact (mb _).compl.baireMeasurableSet
  obtain ⟨α,U,op,hit,loc,late⟩ := fan_tests C bp rich
  have cut (i : I) : ∃ N : ℕ, ∀ x ∈ ⋂ j, U j, (∀ j < N, x j = α j) →
      (x ∈ B i ↔ α ∈ B i) := by
    by_cases h : α ∈ B i
    · obtain ⟨N,hN⟩ := loc (i,true) h
      exact ⟨N,fun x hx e => iff_of_true (hN x hx e) h⟩
    · obtain ⟨N,hN⟩ := loc (i,false) h
      exact ⟨N,fun x hx e => iff_of_false (hN x hx e) h⟩
  choose N cuts using cut
  have center (p n : ℕ) (b d : WordAt a p) :
      ∃ j, α ∈ B ⟨p,b,d,.inl (n,j)⟩ := by
    obtain ⟨g,e⟩ := fo p (writeFan b α) (writeFan d α) fun j hj => by
      simp [writeFan,hj.not_gt]
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq G) g
      ((1/2 : ℝ)^n / 2) (by positivity)
    exact ⟨j,g,Metric.mem_ball.mpr hj,e⟩
  choose h mh using center
  have bound (p n : ℕ) : ∃ L, ∀ b d : WordAt a p,
      N ⟨p,b,d,.inl (n,h p n b d)⟩ ≤ L ∧ ∀ j ≤ n, N ⟨p,b,d,.inr j⟩ ≤ L := by
    let F (z : WordAt a p × WordAt a p × Fin (n+1)) :=
      max (N ⟨p,z.1,z.2.1,.inl (n,h p n z.1 z.2.1)⟩) (N ⟨p,z.1,z.2.1,.inr z.2.2⟩)
    obtain ⟨M,m⟩ := Finite.bddAbove_range F
    exact ⟨M,fun b d => ⟨(le_max_left _ _).trans (m (mem_range_self (b,d,(0 : Fin (n+1))))),
      fun j hj => (le_max_right _ _).trans (m (mem_range_self (b,d,(⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1)))))⟩⟩
  choose L hl using bound
  refine ⟨α,U,L,op,hit,late,?_⟩
  intro p n b d x y hx hy ex ey
  have agree (i : I) (le : N i ≤ L p n) : (x ∈ B i ↔ y ∈ B i) :=
    (cuts i x hx fun j hj => ex j (hj.trans_le le)).trans
      (cuts i y hy fun j hj => ey j (hj.trans_le le)).symm
  obtain ⟨l,r⟩ := hl p n b d
  constructor
  · have sx := (cuts _ x hx fun j hj => ex j (hj.trans_le l)).mpr (mh p n b d)
    have sy := (agree _ l).mp sx
    obtain ⟨g,hg,eg⟩ := sx
    obtain ⟨g',hg',eg'⟩ := sy
    exact ⟨g,g',eg,eg',(dist_triangle_right g g' _).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hg) (Metric.mem_ball.mp hg')).trans_eq (add_halves _))⟩
  · exact fun j hj => (agree _ (r j hj)).mp

end InvariantsUniversality.ProductsAndOrbit931
