import Projection
import Defect
import Iterate
import Retract

namespace IU17101

/-- For each compact linear target, a sufficiently small uniform multiplication
defect of a Borel map on any compact group can be corrected to an exact
homomorphism within the prescribed tolerance in the original target metric. -/
theorem stable (Q : MG) [CompactSpace Q] (hQ : Linear Q) (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : MG), CompactSpace G → ∀ f : G → Q,
      @Measurable G Q (borel G) (borel Q) f →
      (∀ x y, dist (f (x * y)) (f x * f y) < δ) →
      ∃ g : G →* Q, ∀ x, dist (g x) (f x) < τ := by
  obtain ⟨π, hi⟩ := hQ
  -- Compactness gives uniform continuity in both directions on the image.
  let e := (π.cont.isClosedEmbedding hi).toIsEmbedding.toHomeomorph
  have : CompactSpace (Set.range π.map) := isCompact_iff_compactSpace.mp (isCompact_range π.cont)
  obtain ⟨b, hb, hinv⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) τ hτ
  obtain ⟨r, hr, project⟩ := projection π
  let D := min (b / 8) (min r (1 / 16))
  have hD : 0 < D := lt_min (by positivity) (lt_min hr (by norm_num))
  have hDb : 4 * D < b := by
    have h : D ≤ b / 8 := min_le_left _ _
    linarith only [h, hb]
  obtain ⟨δ, hδ, hforward⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous π.cont) D hD
  refine ⟨δ, hδ, ?_⟩
  intro G hG f hf hdef
  have hstart (x y : G) : ‖π.map (f (x * y)) - π.map (f x * f y)‖ ≤ D := by
    rw [← dist_eq_norm]
    exact (hforward (hdef x y)).le
  have hlimit : ∃ g : G →* Q, ∀ x, ‖π.map (g x) - π.map (f x)‖ ≤ 4 * D := by
    refine iterate_defect G Q π hi D hD ?_ f hf hstart
    intro d hd hdD u hu hdu
    have hdr : d ≤ min r (1 / 16) := hdD.trans (min_le_right _ _)
    obtain ⟨A, hm, hc, hhull, ha⟩ := defect_average G Q π u hu d hd hdu
    exact retract_average G Q π u d hd (le_min_iff.mp hdr).2 A hm hc
      (fun x => project d hd (le_min_iff.mp hdr).1 (u x) (A x) (hhull x)) ha
  obtain ⟨g, hg⟩ := hlimit
  refine ⟨g, fun x => ?_⟩
  have hsmall : dist (e (g x)) (e (f x)) < b := by
    change dist (π.map (g x)) (π.map (f x)) < b
    rw [dist_eq_norm]
    exact (hg x).trans_lt hDb
  simpa only [e.symm_apply_apply] using hinv hsmall

end IU17101
