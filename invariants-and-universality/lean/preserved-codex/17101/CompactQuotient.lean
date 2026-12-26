import HostCategory

/-!
Metric on a compact quotient, obtained by minimizing the original distance
between the two compact fibers. Translation of a minimizing pair allows
one of its representatives to be prescribed.
-/

namespace IU17101

open Topology InvariantsUniversality.LCLower

private theorem quotient_topology {G X : Type} [d : MetricSpace G]
    [t : TopologicalSpace X] [CompactSpace X] {f : G → X} (hf : IsQuotientMap f)
    (m : MetricSpace X) (h : ∀ x y, @dist X m.toDist (f x) (f y) ≤ dist x y) :
    t = m.toUniformSpace.toTopologicalSpace := by
  let tm := m.toUniformSpace.toTopologicalSpace
  have hc : @Continuous X X t tm id := by
    apply (@Topology.IsQuotientMap.continuous_iff G X X f id _ t tm hf).mpr
    apply (@Metric.continuous_iff G X d.toPseudoMetricSpace m.toPseudoMetricSpace f).mpr
    exact fun y ε hε => ⟨ε, hε, fun x hxy => (h x y).trans_lt hxy⟩
  have ht : @T2Space X tm := by
    let _ := m
    infer_instance
  have he := @Continuous.isClosedEmbedding X X t tm _ ht id hc Function.injective_id
  have emb := @Topology.IsClosedEmbedding.toIsEmbedding X X t tm id he
  have ind := @Topology.IsEmbedding.toIsInducing X X t tm id emb
  exact (@Topology.IsInducing.eq_induced X X t tm id ind).trans (@induced_id X tm)

/-- The quotient map is an exact contraction and loses at most the radius of
the kernel. The metric on the new carrier induces the quotient topology. -/
theorem compact_quotient (G : MG) [CompactSpace G] (N : Subgroup G) [N.Normal]
    (hc : IsClosed (N : Set G)) (ε : ℝ) (hsmall : ∀ z ∈ N, dist z 1 ≤ ε) :
    ∃ (Q : MG) (_ : CompactSpace Q) (e : (G ⧸ N) ≃* Q), Continuous e ∧
      (∀ x y : G, dist (e ↑x) (e ↑y) ≤ dist x y ∧
        dist x y ≤ dist (e ↑x) (e ↑y) + ε) := by
  let π := QuotientGroup.mk' N
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hsurj := QuotientGroup.mk'_surjective N
  have hmin (a b : G ⧸ N) : ∃ d : ℝ,
      (∃ x y : G, π x = a ∧ π y = b ∧ dist x y = d) ∧
      ∀ x y : G, π x = a → π y = b → d ≤ dist x y := by
    obtain ⟨x, hx⟩ := hsurj a
    obtain ⟨y, hy⟩ := hsurj b
    let S : Set (G × G) := (π ⁻¹' {a}) ×ˢ (π ⁻¹' {b})
    have hs : IsCompact S := ((isClosed_singleton.preimage hπ).prod
      (isClosed_singleton.preimage hπ)).isCompact
    have hn : S.Nonempty := ⟨(x, y), hx, hy⟩
    obtain ⟨⟨u, v⟩, huv, hm⟩ := hs.exists_isMinOn hn
      (continuous_fst.dist continuous_snd).continuousOn
    refine ⟨dist u v, ⟨u, v, huv.1, huv.2, rfl⟩, ?_⟩
    exact fun x y hx hy => hm (a := (x, y)) ⟨hx, hy⟩
  choose p attain least using hmin
  have hle (x y : G) : p (π x) (π y) ≤ dist x y := least _ _ _ _ rfl rfl
  have hlift (x : G) (b : G ⧸ N) : ∃ y : G, π y = b ∧ dist x y = p (π x) b := by
    obtain ⟨u, v, hu, hv, hd⟩ := attain (π x) b
    refine ⟨x * u⁻¹ * v, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, hu, hv, mul_inv_cancel, one_mul]
    · rw [← G.eligible.left x⁻¹ x, inv_mul_cancel, ← mul_assoc, inv_mul_cancel_left,
        ← G.eligible.left u, mul_one, mul_inv_cancel_left, hd]
  have ploss (x y : G) : dist x y ≤ p (π x) (π y) + ε := by
    obtain ⟨z, hz, hd⟩ := hlift x (π y)
    have hm : z⁻¹ * y ∈ N := QuotientGroup.eq.mp hz
    have hzy : dist z y ≤ ε := by
      rw [dist_comm, ← G.eligible.left z⁻¹ y z, inv_mul_cancel]
      exact hsmall _ hm
    exact (dist_triangle x z y).trans (add_le_add hd.le hzy)
  have pself (a : G ⧸ N) : p a a = 0 := by
    obtain ⟨x, hx⟩ := hsurj a
    obtain ⟨u, v, _, _, hd⟩ := attain a a
    exact le_antisymm ((least _ _ _ _ hx hx).trans (dist_self _).le) (hd ▸ dist_nonneg)
  have pswap (a b : G ⧸ N) : p a b ≤ p b a := by
    obtain ⟨x, y, hx, hy, hd⟩ := attain b a
    exact (least _ _ _ _ hy hx).trans_eq ((dist_comm _ _).trans hd)
  have ptri (a b c : G ⧸ N) : p a c ≤ p a b + p b c := by
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl, hxy⟩ := hlift x b
    obtain ⟨z, rfl, hyz⟩ := hlift y c
    exact (hle x z).trans ((dist_triangle x y z).trans (add_le_add hxy.le hyz.le))
  have psep {a b : G ⧸ N} (h : p a b = 0) : a = b := by
    obtain ⟨x, y, hx, hy, hd⟩ := attain a b
    exact hx.symm.trans ((congrArg π (dist_eq_zero.mp (hd.trans h))).trans hy)
  have pb (a b : G ⧸ N) : p a b ≤ 1 := by
    obtain ⟨x, y, _, _, hd⟩ := attain a b
    exact hd.symm.trans_le (G.eligible.bounded x y)
  have pl (t a b : G ⧸ N) : p (t * a) (t * b) ≤ p a b := by
    obtain ⟨x, y, hx, hy, hd⟩ := attain a b
    obtain ⟨z, hz⟩ := hsurj t
    exact (least _ _ (z * x) (z * y) (by rw [map_mul, hz, hx])
      (by rw [map_mul, hz, hy])).trans_eq ((G.eligible.left z x y).trans hd)
  have pr (t a b : G ⧸ N) : p (a * t) (b * t) ≤ p a b := by
    obtain ⟨x, y, hx, hy, hd⟩ := attain a b
    obtain ⟨z, hz⟩ := hsurj t
    exact (least _ _ (x * z) (y * z) (by rw [map_mul, hx, hz])
      (by rw [map_mul, hy, hz])).trans_eq ((G.eligible.right z x y).trans hd)
  have ple (t a b : G ⧸ N) : p (t * a) (t * b) = p a b := by
    refine le_antisymm (pl t a b) ?_
    simpa only [inv_mul_cancel_left] using pl t⁻¹ (t * a) (t * b)
  have pre (t a b : G ⧸ N) : p (a * t) (b * t) = p a b := by
    refine le_antisymm (pr t a b) ?_
    simpa only [mul_inv_cancel_right] using pr t⁻¹ (a * t) (b * t)
  let tq : TopologicalSpace (G ⧸ N) := inferInstance
  have hQ : CompactSpace (G ⧸ N) := inferInstance
  have hg : IsTopologicalGroup (G ⧸ N) := inferInstance
  have hs : TopologicalSpace.SeparableSpace (G ⧸ N) := inferInstance
  have hl : LocallyCompactSpace (G ⧸ N) := inferInstance
  have hi : @Continuous (G ⧸ N) (G ⧸ N) tq tq id := continuous_id
  have hqm : IsQuotientMap π := QuotientGroup.isQuotientMap_mk N
  let m : MetricSpace (G ⧸ N) := {
    dist := p
    dist_self := pself
    dist_comm := fun a b => le_antisymm (pswap a b) (pswap b a)
    dist_triangle := ptri
    eq_of_dist_eq_zero := psep }
  let m' := @MetricSpace.replaceTopology (G ⧸ N) tq m
    (@quotient_topology G (G ⧸ N) G.met tq hQ π hqm m hle)
  have hK : @Eligible (G ⧸ N) _ m' := ⟨hg, hs, hl, pb, ple, pre⟩
  let K : MG := ⟨G ⧸ N, inferInstance, m', hK⟩
  exact ⟨K, hQ, MulEquiv.refl (G ⧸ N), hi, fun x y => ⟨hle x y, ploss x y⟩⟩

end IU17101
