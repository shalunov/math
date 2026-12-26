import IU1077Peak

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter

variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

theorem ergodic_two [Infinite D] (i : D →* G) (hi : Injective i)
    (R : Set (Pair G)) (mr : MeasurableSet R)
    (hr : ∀ d, ∀ᵐ x ∂pairs G, x ∈ R ↔ simultaneous (i d) x ∈ R) :
    pairs G R = 0 ∨ pairs G Rᶜ = 0 := by
  have mp : MeasurePreserving Prod.fst (quads G) (pairs G) := measurePreserving_fst
  rw [← mp.measure_preimage mr.nullMeasurableSet,
    ← mp.measure_preimage mr.compl.nullMeasurableSet,preimage_compl]
  exact ergodic_four i hi _ (mp.measurable mr) (fun d => mp.quasiMeasurePreserving.ae (hr d))

omit [Group K] [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem unique_equiv {P Q : K → Prop} (e : K ≃ K) (h : ∀ k, P k ↔ Q (e k)) :
    (∃! k, P k) ↔ (∃! k, Q k) := by
  constructor
  · rintro ⟨k,hk,hu⟩
    refine ⟨e k,(h k).mp hk,?_⟩
    intro l hl
    obtain ⟨j,rfl⟩ := e.surjective l
    exact congrArg e (hu j ((h j).mpr hl))
  rintro ⟨k,hk,hu⟩
  obtain ⟨j,rfl⟩ := e.surjective k
  exact ⟨j,(h j).mpr hk,fun l hl => e.injective (hu _ ((h l).mp hl))⟩

def translate (i : D →* G) (c : Cocycle G K) (A B : Set (Shots G)) (d : D) (p : Pair G) :
    K ≃ K := (Equiv.mulLeft (c.c (i d) (mix A p))).trans
      (Equiv.mulRight (c.c (i d) (mix B p))⁻¹)

theorem peaks_equivariant (i : D →* G) (c : Cocycle G K) {A B : Set (Shots G)}
    (ma : MeasurableSet A) (mb : MeasurableSet B)
    (w : Lp ℂ 2 (skewMeasure G K)) (h : ∀ d, (skew i c ma mb).koopman d w = w) (d : D) :
    ∀ᵐ p ∂pairs G, ∀ k : K,
      peak w p k ↔ peak w (simultaneous (i d) p) (translate i c A B d p k) := by
  filter_upwards [ae_ae_of_ae_prod ((skew i c ma mb).fixed_ae w h d)] with p hp
  intro k
  have he : w (simultaneous (i d) p,translate i c A B d p k) = w (p,k) := by
    have hh := count_eq_zero_iff.mp (ae_iff.mp hp)
    by_contra he
    exact (show k ∈ (∅ : Set K) from hh ▸ he).elim
  unfold peak
  rw [he]

/-- The unique large matrix entries of a nearby invariant vector form
a measurable equivariant graph over a conull set of rows. -/
theorem invariant_graph [Infinite D] (i : D →* G) (hi : Injective i)
    (c : Cocycle G K) {A B : Set (Shots G)} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (w : Lp ℂ 2 (skewMeasure G K)) (hw : ‖start G K - w‖ < 1/2)
    (h : ∀ d, (skew i c ma mb).koopman d w = w) :
    Joins i c (mix A) (mix B) := by
  have inv (d : D) : ∀ᵐ p ∂pairs G,
      p ∈ uniquePeaks w ↔ simultaneous (i d) p ∈ uniquePeaks w := by
    filter_upwards [peaks_equivariant i c ma mb w h d] with p hp
    exact unique_equiv _ hp
  have hall : ∀ᵐ p ∂pairs G, p ∈ uniquePeaks w :=
    ae_iff.mpr ((ergodic_two i hi _ (measurable_unique w) inv).resolve_left (peaks_positive w hw))
  let R (p : Pair G) (k : K) := p ∈ uniquePeaks w → peak w p k
  have ex (p : Pair G) : ∃ k, R p k := by
    by_cases hp : p ∈ uniquePeaks w
    · obtain ⟨k,hk,_⟩ := hp
      exact ⟨k,fun _ => hk⟩
    exact ⟨1,fun h => (hp h).elim⟩
  have mr (k : K) : MeasurableSet {p | R p k} :=
    (measurable_unique w).imp (measurable_peak w k)
  obtain ⟨φ,mφ,hφ⟩ := select_borel R mr ex
  refine ⟨φ,mφ,fun d => ?_⟩
  filter_upwards [hall,inv d,peaks_equivariant i c ma mb w h d] with p hp he ht
  have hq := he.mp hp
  exact ExistsUnique.unique hq (hφ _ hq) ((ht _).mp (hφ p hp))

end
end IU1077
