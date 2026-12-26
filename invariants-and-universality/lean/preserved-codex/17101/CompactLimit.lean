import LCUpper
import UltraGroup
import UltraMap
import UltraCompletion
import Menu

/-!
Compactness reduction for finite menus. For a uniformly totally bounded family,
complete a metric ultraproduct and transfer finite distance and multiplication
tables back to its factors. The Borel maps use actual labels.
-/

namespace IU17101

open Filter Topology

theorem uniform_limit {I : Type} (G : I → MG) (U : Ultrafilter I)
    (ht : UniformTB (Set.range G)) :
    ∃ (K : MG) (_ : CompactSpace K) (q : (∀ i, G i) →* K),
      DenseRange q ∧ (∀ x y : ∀ i, G i,
        Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist (q x) (q y)))) := by
  obtain ⟨X, g, m, p, hp, hlim, hb, htg, hl, hr⟩ := ultra_group U G
  have htb : TotallyBounded (Set.univ : Set X) := by
    apply Metric.totallyBounded_iff.mpr
    intro r hr
    obtain ⟨N, hN⟩ := ht (r / 2) (half_pos hr)
    choose t ht using fun i => hN (G i) (Set.mem_range_self i)
    let v (j : Fin N) : ∀ i, G i := fun i => t i j
    refine ⟨Set.range (p ∘ v), Set.finite_range _, ?_⟩
    intro x _
    obtain ⟨u, rfl⟩ := hp x
    have h : ∀ᶠ i in (U : Filter I), ∃ j, dist (u i) (v j i) < r / 2 :=
      Eventually.of_forall (fun i => ht i (u i))
    obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp h
    exact Set.mem_iUnion₂.mpr ⟨p (v j), Set.mem_range_self (f := p ∘ v) j,
      Metric.mem_ball.mpr ((le_of_tendsto (hlim u (v j)) (hj.mono fun _ h => h.le)).trans_lt
        (half_lt_self hr))⟩
  obtain ⟨K, hK, f, hf, hd⟩ := compact_completion X hb hl hr htb
  refine ⟨K, hK, f.comp p, ?_, fun x y => ?_⟩
  · change DenseRange (f ∘ p)
    simpa only [DenseRange, Set.range_comp, hp.range_eq, Set.image_univ] using hd
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hf.dist_eq]
    exact hlim x y

/-- A local assertion at a single compact centre and fixed tolerance. -/
def LocalContractions : Prop :=
  ∀ K : MG, CompactSpace K → ∀ ε : ℝ, 0 < ε →
    ∃ (Q : CMG) (δ : ℝ), 0 < δ ∧ ∀ G : MG, CompactSpace G →
      ∀ f : G → K, @Measurable G K (borel G) (borel K) f →
      (∀ x y, |dist (f x) (f y) - dist x y| < δ) →
      (∀ x y, dist (f (x * y)) (f x * f y) < δ) → Contracts ε Q.val G

theorem finite_of_ultra {I : Type} {A : Type*} (P : A → I → Prop)
    (h : ∀ U : Ultrafilter I, ∃ a, ∀ᶠ i in (U : Filter I), P a i) :
    ∃ T : Finset A, ∀ i, ∃ a ∈ T, P a i := by
  classical
  by_contra! hn
  let bad (a : A) : Set I := {i | ¬ P a i}
  have hp (s : Finset (Set I)) (hs : (s : Set (Set I)) ⊆ Set.range bad) :
      (⋂₀ (s : Set (Set I))).Nonempty := by
    obtain ⟨t, _, ht, he⟩ := s.finite_toSet.exists_subset_finite_image_eq
      (f := bad) (s := Set.univ) (by rwa [Set.image_univ])
    obtain ⟨i, hi⟩ := hn ht.toFinset
    refine ⟨i, Set.mem_sInter.mpr ?_⟩
    rw [← he]
    rintro _ ⟨a, ha, rfl⟩
    exact hi a (ht.mem_toFinset.mpr ha)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range bad) hp
  obtain ⟨a, ha⟩ := h U
  have hna : ∀ᶠ i in (U : Filter I), ¬ P a i := hU (Set.mem_range_self a)
  obtain ⟨_, hy, hn⟩ := (ha.and hna).exists
  exact hn hy

theorem local_to_menus (h : LocalContractions) {C : Set MG}
    (hc : ∀ G ∈ C, CompactSpace G) (ht : UniformTB C) : FiniteMenus C := by
  intro ε he
  -- Realized codes give a small family of representatives, needed for the ultraproduct.
  let I := LCCode.code '' C
  choose G hG heq using fun i : I => i.property
  have ht' : UniformTB (Set.range G) := by
    intro r hr
    obtain ⟨m, hm⟩ := ht r hr
    refine ⟨m, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hm _ (hG i)
  have hlocal (U : Ultrafilter I) : ∃ Q : CMG,
      ∀ᶠ i in (U : Filter I), Contracts ε Q.val (G i) := by
    obtain ⟨K, hK, q, hd, hl⟩ := uniform_limit G U ht'
    obtain ⟨Q, δ, hδ, hQ⟩ := h K hK ε he
    refine ⟨Q, ?_⟩
    filter_upwards [ultra_borel_approx (U := U) (G := G) (K := K) q hd hl δ hδ] with i hi
    obtain ⟨f, hf, hd, hm⟩ := hi
    exact hQ (G i) (hc _ (hG i)) f hf hd hm
  obtain ⟨T, hT⟩ := finite_of_ultra (fun Q : CMG => fun i => Contracts ε Q.val (G i)) hlocal
  refine ⟨T, fun X hX => ?_⟩
  let i : I := ⟨LCCode.code X, X, hX, rfl⟩
  obtain ⟨Q, hQ, f, hf⟩ := hT i
  obtain ⟨e, he⟩ := LCCode.receives (G := X) (H := G i) (heq i)
  refine ⟨Q, hQ, f.comp e, fun x y => ?_⟩
  simpa only [MonoidHom.comp_apply, he.dist_eq] using hf (e x) (e y)

end IU17101
