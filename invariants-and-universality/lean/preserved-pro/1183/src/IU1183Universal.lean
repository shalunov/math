module
public import IU1183Detect
public import IU1183SeparatedCover
public import IU1183Escape
@[expose] public section
open Set Function Filter Topology TopologicalSpace
open scoped Cardinal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 750000
universe u v
variable {D : Type u} {Y : Type v} [MetricSpace D] [MetricSpace Y]

private abbrev Tests := Bool ⊕ ℕ ⊕ ℕ

/-- At one fixed scale, use a countable family of closed patches.
The first pair of coordinates bounds an active patch number. The next
coordinates detect that patch. The remaining ones distinguish points
in the patch up to the prescribed error. -/
private theorem scale_tests (hY : MetricExtensor.{u} Y) (hr : MetricExtensor.{0} Y)
    (hn : ¬ CompactSpace Y)
    (hd : Cardinal.lift.{v} (metricDensity D) ≤ Cardinal.lift.{u} (metricDensity Y))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Tests → D → Y, (∀ t, Continuous (F t)) ∧
      ∀ u : ℕ → D, (∀ t, ∃ y, Tendsto (F t ∘ u) atTop (𝓝 y)) →
        ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε := by
  have : Nontrivial Y := not_subsingleton_iff_nontrivial.mp fun h => hn (by infer_instance)
  obtain ⟨a,b,hab⟩ := exists_pair_ne Y
  obtain ⟨S,hs,hc,h,hh,hδ⟩ := separated_cover hd ε hε
  obtain ⟨B,hB,p,hp,detect⟩ := detect_patch hY hab S hc
  obtain ⟨γ,hγ,hbound⟩ := escape_pair Y hr hn
  choose g hg he using fun i => hY (hs i) (h i) (hh i)
  let F : Tests → D → Y := Sum.elim
    (fun t x => if t then (γ (B x)).1 else (γ (B x)).2) (Sum.elim p g)
  refine ⟨F,?_,?_⟩
  · rintro (t|n|n)
    · cases t
      · exact (hγ.comp hB).snd
      · exact (hγ.comp hB).fst
    · exact hp n
    · exact hg n
  intro u hu
  obtain ⟨z,hz⟩ := hu (.inl true)
  obtain ⟨z',hz'⟩ := hu (.inl false)
  have lim : Tendsto (γ ∘ (B ∘ u)) atTop (𝓝 (z,z')) := hz.prodMk_nhds hz'
  obtain ⟨k,hk⟩ := detect u (hbound _ _ lim) (fun i => hu (.inr (.inl i)))
  obtain ⟨δ,hpos,near⟩ := hδ k
  obtain ⟨y,hy⟩ := hu (.inr (.inr k))
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq δ hpos
  obtain ⟨M,hM⟩ := eventually_atTop.1 hk
  refine ⟨max M N,fun m hm n hn => ?_⟩
  let x : S k := ⟨_,hM m (le_trans (le_max_left _ _) hm)⟩
  let z₁ : S k := ⟨_,hM n (le_trans (le_max_left _ _) hn)⟩
  apply near x z₁
  rw [← he k x,← he k z₁]
  exact hN m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)

private theorem closed_of_cauchy {W : Type*} [TopologicalSpace W] [T2Space W]
    [FirstCountableTopology W] [CompleteSpace D] {e : D → W} (he : Continuous e)
    (H : ∀ u : ℕ → D, ∀ z, Tendsto (e ∘ u) atTop (𝓝 z) → CauchySeq u) :
    IsClosedEmbedding e := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap he
  · intro x y hxy
    let u (n : ℕ) := if n % 2 = 0 then x else y
    have eq : e ∘ u = fun _ => e y := by
      funext n
      simp only [comp_apply,u]
      split <;> simp [hxy]
    have hu := H u (e y) (by rw [eq]; exact tendsto_const_nhds)
    by_contra hne
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hu _ (dist_pos.mpr hne)
    have h := hk (2*k) (by omega) (2*k+1) (by omega)
    rw [show u (2*k) = x from ite_eq_left (by omega),
      show u (2*k+1) = y from ite_eq_right (by omega)] at h
    exact h.false
  · intro A hA
    apply IsSeqClosed.isClosed
    intro u z hu hz
    choose x hx ex using hu
    have lim : Tendsto (e ∘ x) atTop (𝓝 z) := (show e ∘ x = u from funext ex).symm ▸ hz
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (H x z lim)
    exact ⟨p,hA.isSeqClosed hx hp,tendsto_nhds_unique ((he.tendsto p).comp hp) lim⟩

/-- Closed universality of the countable power at the exact density bound. -/
theorem power_universal [CompleteSpace D] (hY : MetricExtensor.{u} Y)
    (hr : MetricExtensor.{0} Y) (hn : ¬ CompactSpace Y)
    (hd : Cardinal.lift.{v} (metricDensity D) ≤ Cardinal.lift.{u} (metricDensity Y)) :
    ∃ e : D → ℕ → Y, IsClosedEmbedding e := by
  choose F hF hε using fun k : ℕ => scale_tests hY hr hn hd (1 / ((k:ℝ)+1)) (by positivity)
  obtain ⟨q,hq⟩ := exists_surjective_nat (ℕ × Tests)
  let e (x : D) (n : ℕ) := F (q n).1 (q n).2 x
  refine ⟨e,closed_of_cauchy (continuous_pi fun n => hF _ _) ?_⟩
  intro u z hz
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  have hc (t : Tests) : ∃ y, Tendsto (F k t ∘ u) atTop (𝓝 y) := by
    obtain ⟨n,hen⟩ := hq (k,t)
    have h := tendsto_pi_nhds.mp hz n
    simp only [comp_apply,e,hen] at h
    exact ⟨_,h⟩
  obtain ⟨N,hN⟩ := hε k u hc
  exact ⟨N,fun m hm n hn => (hN m hm n hn).trans hk⟩

#print axioms power_universal
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
