import Lipecki2015.Lifts
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ ν : Measure X} {p : S → X} {b : X → ℝ≥0∞} {v w : Measure S}

namespace Lift

variable {G : Y → Measure S}

def Level (G : Y → Measure S) (p : S → X) (μ : Measure X) (j : ℕ) (R : Set X) :=
  ObservationRankLevel (read (G := G) (p := p) (μ := μ)) p μ {C | MeasurableSet C} j R

theorem level_le {j : ℕ} {A B : Set X} (a : Level G p μ j A) (b : Level G p μ j B) :
    A ≤ᵐ[μ] B := by
  have z : μ (Bᶜ ∩ A) = 0 := by
    by_contra hn
    have t := (b.2 _ b.1.compl).mpr ((a.2 _ b.1.compl).mp (pos_iff_ne_zero.mpr hn))
    simp at t
  apply ae_iff.mpr
  refine measure_mono_null ?_ z
  intro x h
  change ¬(x ∈ A → x ∈ B) at h
  exact ⟨fun e => h fun _ => e,by by_contra u; exact h fun k => (u k).elim⟩

theorem probability_model (G : Y → Measure S) (hp : Measurable p)
    [IsProbabilityMeasure μ] [Nonempty (Lift G p μ)]
    (h0 : ∃ R : ℕ → Set X, (∀ n, Level G p μ n (R n)) ∧ μ (⋂ n, R n) = 0) :
    ∃ (N : X → ℕ) (ν : Measure X) (y : Lift G p μ),
      Measurable N ∧ (∀ᵐ x ∂μ, 0 < N x) ∧
      (∀ j, Level G p μ j {x | j ≤ N x} ∧ Level G p ν j {x | j ≤ N x}) ∧
      IsFiniteMeasure ν ∧ Change μ ν (reciprocal N) ∧
      y.read univ = 1 ∧ (∫⁻ x, reciprocal N x * N x ∂μ) = 1 ∧
      (∀ x : Lift G p ν, x.read ≤ y.read) := by
  let P := read (G := G) (p := p) (μ := μ)
  have m : ∀ x, (P x).map p = μ := marginal
  have full := complete G p μ
  obtain ⟨R,r,q,N,hN,⟨M⟩⟩ := dominationModel_exists P hp μ m full
  obtain ⟨R₀,q₀,z⟩ := h0
  have hu : μ (⋂ n, R n) = 0 := by
    have e : ∀ᵐ x ∂μ, ∀ n, x ∈ R n → x ∈ R₀ n :=
      ae_all_iff.mpr fun n => level_le (q n) (q₀ n)
    apply measure_mono_null_ae _ z
    filter_upwards [e] with x hx
    exact fun j => mem_iInter.mpr fun n => hx n (mem_iInter.mp j n)
  obtain ⟨pos,y,u⟩ := reciprocal_bound hp m full M hu
  let ν := μ.withDensity (reciprocal N)
  have l : ν ≤ μ := by
    have t : reciprocal N ≤ᵐ[μ] fun _ => 1 := pos.mono fun x hx =>
      ENNReal.inv_le_one.mpr (by exact_mod_cast hx)
    simpa using (withDensity_mono t)
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le _ l
  have h : Change μ ν (reciprocal N) := by
    refine ⟨reciprocal_measurable M.measurableN,?_,?_,rfl⟩
    · exact Eventually.of_forall fun x => ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (N x))
    · exact pos.mono fun x hx => ENNReal.inv_ne_top.mpr (by exact_mod_cast hx.ne')
  refine ⟨N,ν,y,M.measurableN,pos,?_,inferInstance,h,?_,?_,?_⟩
  · intro j
    suffices t : Level G p μ j {x | j ≤ N x} from ⟨t,(rank G h hp _ _ _).mp t⟩
    have a : MeasurableSet {x | j ≤ N x} :=
      M.measurableN (Set.to_countable {n : ℕ | j ≤ n}).measurableSet
    refine ⟨a,fun D d => ?_⟩
    rw [← (q j).2 D d]
    let L := ⋃ n, R n \ R (n+1)
    have hl : ∀ᵐ x ∂μ, x ∈ L := ae_iff.mpr (Measure.restrict_eq_zero.mp
      (M.complements.trans (Measure.restrict_eq_zero.mpr hu)))
    have eq : D ∩ {x | j ≤ N x} =ᵐ[μ] D ∩ R j := by
      filter_upwards [hl] with x lx
      obtain ⟨a,b⟩ := hN x lx
      exact propext (and_congr_right fun _ => ⟨fun k => r k a,fun k =>
        le_of_not_gt fun t => b (r (Nat.succ_le_of_lt t) k)⟩)
    rw [measure_congr eq]
  · rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,
      y.marginal,measure_univ]
  · have eq : (fun x => reciprocal N x * N x) =ᵐ[μ] fun _ => (1 : ℝ≥0∞) :=
      pos.mono fun x hx => ENNReal.inv_mul_cancel (by exact_mod_cast hx.ne') (by finiteness)
    rw [lintegral_congr_ae eq]
    simp
  · intro x
    obtain ⟨a,rfl⟩ := (equiv G h hp).surjective x
    rw [shift_read]
    exact u a
end Lift

end Lipecki2015
