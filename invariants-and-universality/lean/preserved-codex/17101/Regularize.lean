import HostCategory

/-!
Approximation of the original compact group metric from below by an infimal
convolution with a continuous bi-invariant reference metric.
-/
namespace IU17101

open InvariantsUniversality.LCLower Topology

/-- A continuous positive off-diagonal cost dominates the original metric up to
an additive error after multiplication by a single constant. -/
private theorem exists_scale (Q : MG) [CompactSpace Q] (r : Q → Q → ℝ)
    (hcont : Continuous (Function.uncurry r))
    (hpos : ∀ x y, x ≠ y → 0 < r x y) (hn : ∀ x y, 0 ≤ r x y)
    (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y : Q, dist x y ≤ A * r x y + ε := by
  let c (p : Q × Q) := max (r p.1 p.2) (ε - dist p.1 p.2)
  have hc : Continuous c :=
    hcont.max (continuous_const.sub (continuous_fst.dist continuous_snd))
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hcp : 0 < c p := by
    by_cases h : p.1 = p.2
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      simpa only [h, dist_self, sub_zero]
    · exact (hpos _ _ h).trans_le (le_max_left _ _)
  let A := 1 / c p
  have ha : 0 < A := div_pos zero_lt_one hcp
  refine ⟨A, ha, ?_⟩
  intro x y
  rcases le_total (dist x y) ε with h | h
  · exact h.trans (le_add_of_nonneg_left (mul_nonneg ha.le (hn x y)))
  · have hcp' : c p ≤ r x y := (isMinOn_univ_iff.mp hp (x, y)).trans
      (max_le le_rfl ((sub_nonpos.mpr h).trans (hn x y)))
    calc
      dist x y ≤ 1 := Q.eligible.bounded x y
      _ = A * c p := (div_mul_cancel₀ _ hcp.ne').symm
      _ ≤ A * r x y := mul_le_mul_of_nonneg_left hcp' ha.le
      _ ≤ _ := le_add_of_nonneg_right he.le

/-- A weaker metric on a compact metric space generates the same topology. -/
theorem topology_of_weaker {X : Type} [d : MetricSpace X] [CompactSpace X]
    (m : MetricSpace X) (h : ∀ x y, @dist X m.toDist x y ≤ @dist X d.toDist x y) :
    d.toUniformSpace.toTopologicalSpace = m.toUniformSpace.toTopologicalSpace := by
  let td := d.toUniformSpace.toTopologicalSpace
  let tm := m.toUniformSpace.toTopologicalSpace
  have hc : @Continuous X X td tm id := by
    apply (@Metric.continuous_iff X X d.toPseudoMetricSpace m.toPseudoMetricSpace id).mpr
    exact fun y ε hε => ⟨ε, hε, fun x hxy => (h x y).trans_lt hxy⟩
  have ht : @T2Space X tm := by
    let _ := m
    infer_instance
  have he := @Continuous.isClosedEmbedding X X td tm _ ht id hc Function.injective_id
  have emb := @Topology.IsClosedEmbedding.toIsEmbedding X X td tm id he
  have ind := @Topology.IsEmbedding.toIsInducing X X td tm id emb
  exact (@Topology.IsInducing.eq_induced X X td tm id ind).trans (@induced_id X tm)

/-- Infimal convolution regularization. The new metric is compatible, bounded by
the original metric, and uniformly approximates it to within ε. -/
theorem regularize (Q : MG) [hQ : CompactSpace Q] (r : Q → Q → ℝ)
    (hcont : Continuous (Function.uncurry r))
    (hpos : ∀ x y, x ≠ y → 0 < r x y) (hself : ∀ x, r x x = 0)
    (hsymm : ∀ x y, r x y = r y x) (htri : ∀ x y z, r x z ≤ r x y + r y z)
    (hl : ∀ a x y, r (a * x) (a * y) = r x y)
    (hr : ∀ a x y, r (x * a) (y * a) = r x y)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (K : MG) (_ : CompactSpace K) (e : Q ≃* K) (A : ℝ), 0 < A ∧
      ∀ x y : Q, dist (e x) (e y) ≤ dist x y ∧ dist x y ≤ dist (e x) (e y) + ε ∧
        dist (e x) (e y) ≤ A * r x y := by
  have hn : ∀ x y, 0 ≤ r x y := by
    intro x y
    by_cases h : x = y
    · rw [h, hself]
    · exact (hpos _ _ h).le
  obtain ⟨A, ha, hscale⟩ := exists_scale Q r hcont hpos hn ε he
  let p (x y : Q) := ⨅ z : Q, dist x z + A * r z y
  have hp (x y z : Q) : p x y ≤ dist x z + A * r z y :=
    ciInf_le ⟨0, Set.forall_mem_range.mpr fun w =>
      add_nonneg dist_nonneg (mul_nonneg ha.le (hn w y))⟩ z
  have p_dist (x y : Q) : p x y ≤ dist x y := by
    simpa only [hself, mul_zero, add_zero] using hp x y y
  have p_ref (x y : Q) : p x y ≤ A * r x y := by
    simpa only [dist_self, zero_add] using hp x y x
  have p_loss (x y : Q) : dist x y ≤ p x y + ε := by
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro z
    rw [sub_le_iff_le_add, add_assoc]
    exact (dist_triangle x z y).trans (add_le_add_right (hscale z y) _)
  have p_self (x : Q) : p x x = 0 := by
    refine le_antisymm ((p_dist x x).trans (dist_self x).le) ?_
    exact le_ciInf fun z => add_nonneg dist_nonneg (mul_nonneg ha.le (hn z x))
  have p_sep {x y : Q} (h : p x y = 0) : x = y := by
    have hc : Continuous fun z => dist x z + A * r z y :=
      (continuous_const.dist continuous_id).add
        (continuous_const.mul (hcont.comp (continuous_id.prodMk continuous_const)))
    obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    have heq : dist x z + A * r z y = 0 :=
      (le_antisymm (le_ciInf (isMinOn_univ_iff.mp hz)) (hp x y z)).trans h
    obtain ⟨hx, hy⟩ :=
      (add_eq_zero_iff_of_nonneg dist_nonneg (mul_nonneg ha.le (hn z y))).mp heq
    rw [dist_eq_zero.mp hx]
    by_contra hne
    exact (mul_pos ha (hpos _ _ hne)).ne' hy
  have slideL (x y z : Q) : dist x (x * y⁻¹ * z) = dist y z := by
    rw [← Q.eligible.left x⁻¹ x, inv_mul_cancel, ← mul_assoc, inv_mul_cancel_left,
      ← Q.eligible.left y, mul_one, mul_inv_cancel_left]
  have slideR (x y z : Q) : r (x * y⁻¹ * z) z = r x y := by
    rw [← hr z⁻¹ _ z, mul_inv_cancel_right, mul_inv_cancel,
      ← hr y, inv_mul_cancel_right, one_mul]
  have p_swap (x y : Q) : p x y ≤ p y x := by
    refine le_ciInf fun z => ?_
    simpa only [slideL, slideR, dist_comm z y, hsymm x z] using hp x y (x * z⁻¹ * y)
  have p_tri (x y z : Q) : p x z ≤ p x y + p y z := by
    apply le_ciInf_add_ciInf
    intro u v
    apply (hp x z (u * y⁻¹ * v)).trans
    rw [add_add_add_comm, ← mul_add]
    apply add_le_add
    · simpa only [slideL] using dist_triangle x u (u * y⁻¹ * v)
    · apply mul_le_mul_of_nonneg_left _ ha.le
      simpa only [slideR] using htri (u * y⁻¹ * v) v z
  have p_left (a x y : Q) : p (a * x) (a * y) = p x y := by
    symm
    apply (Equiv.mulLeft a).iInf_congr
    intro z
    change dist (a * x) (a * z) + A * r (a * z) (a * y) = dist x z + A * r z y
    rw [Q.eligible.left, hl]
  have p_right (a x y : Q) : p (x * a) (y * a) = p x y := by
    symm
    apply (Equiv.mulRight a).iInf_congr
    intro z
    change dist (x * a) (z * a) + A * r (z * a) (y * a) = dist x z + A * r z y
    rw [Q.eligible.right, hr]
  obtain ⟨htg, hsep, hcl, hbound, _, _⟩ := Q.eligible
  let m : MetricSpace Q := {
    dist := p
    dist_self := p_self
    dist_comm := fun x y => le_antisymm (p_swap x y) (p_swap y x)
    dist_triangle := p_tri
    eq_of_dist_eq_zero := p_sep }
  let m' := @MetricSpace.replaceTopology Q Q.met.toUniformSpace.toTopologicalSpace m
    (@topology_of_weaker Q Q.met hQ m p_dist)
  have hK : @Eligible Q Q.grp m' :=
    ⟨htg, hsep, hcl,
      fun x y => (p_dist x y).trans (hbound x y), p_left, p_right⟩
  let K : MG := ⟨Q, Q.grp, m', hK⟩
  exact ⟨K, hQ, MulEquiv.refl Q, A, ha, fun x y =>
    ⟨p_dist x y, p_loss x y, p_ref x y⟩⟩

end IU17101
