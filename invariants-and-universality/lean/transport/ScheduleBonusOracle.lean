module

public import ScheduleBonus

/-! Discharge the unrestricted surrogate oracle by the existing compact quota dual. -/

public section

open scoped BigOperators Classical
open Set
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.MomentSchedule

variable {S I : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]

/-- The exact surrogate oracle used by the bonus transfer. The
finite rational compact quota theorem suffices for the lower bound;
all finite nonnegative real deficit prices obey the same upper bound. -/
theorem compact_continuous_surrogate_schedule_bonus
    (u : S → ℝ) (d : I → S → ℝ) (hu : Continuous u)
    (hd : ∀ i, UpperSemicontinuous (fun x => -d i x))
    (hmix : JointQuotaMix (fun i : Option I => i.elim (fun x => -u x) (fun j x => -d j x)))
    (hne : ∃ x : S, ∀ i, d i x ≤ 0) :
    IsLUB (scheduleBonusValues u d) (sInf (u '' {x | ∀ i, d i x ≤ 0})) := by
  let g : I → S → ℝ := fun i x => -d i x
  let w : S → ℝ := fun x => -u x
  have hf : ∃ x : S, ∀ i : I, (0 : ℝ) ≤ g i x :=
    hne.imp fun _ hx i => neg_nonneg.mpr (hx i)
  obtain ⟨p,hp,hpmax,hInf⟩ := compact_quota_constrained_max_eq_rational_inf
    g (fun _ => 0) w hd hu.neg.upperSemicontinuous hmix hf
  have hQ : sInf (u '' {x | ∀ i, d i x ≤ 0}) = u p := by
    apply IsLeast.csInf_eq
    refine ⟨⟨p,(fun i => neg_nonneg.mp (hp i)),rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact neg_le_neg_iff.mp (hpmax x (fun i => neg_nonneg.mpr (hx i)))
  have huBd : BddBelow (range u) := by
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuousOn
    exact ⟨u x, by rintro _ ⟨y,rfl⟩; exact hx (mem_univ y)⟩
  have hdBd (i : I) : BddBelow (range (d i)) := by
    obtain ⟨x,hx,hxmax⟩ := quotaSupport_attained _ (hd i)
    exact ⟨d i x, by
      rintro _ ⟨y,rfl⟩
      rw [← hx] at hxmax
      exact neg_le_neg_iff.mp (hxmax y)⟩
  rw [hQ]
  refine ⟨?_,?_⟩
  · rintro _ ⟨θ,hθ,rfl⟩
    have h1 : schedulePricedInf u d θ ≤ u p + momentPrice θ (fun i => d i p) :=
      csInf_le (schedule_priced_bddBelow huBd hdBd θ hθ) (mem_range_self p)
    have h2 := momentPrice_nonpos_of_deficits hθ (fun i => neg_nonneg.mp (hp i))
    linarith
  · intro b hb
    have hb' : -b ≤ w p := hInf.2 (fun v hv => by
      obtain ⟨r,hr,rfl⟩ := hv
      let θ : I →₀ ℝ := r.mapRange (fun q : ℚ => (q : ℝ)) Rat.cast_zero
      have hθ (i : I) : 0 ≤ θ i := Rat.cast_nonneg.mpr (hr i)
      have heq (P : I → ℝ) : momentPrice θ P = quotaWeight r P := by
        simp only [θ, momentPrice, quotaWeight]
        rw [Finsupp.sum_mapRange_index (h := fun i a => a * P i) (fun _ => zero_mul _)]
        simp only [Rat.smul_def]
      have hNeg (x : S) :
          w x + quotaWeight r (fun i => g i x) = -(u x + momentPrice θ (fun i => d i x)) := by
        have hn : quotaWeight r (fun i => g i x) = -momentPrice θ (fun i => d i x) := by
          rw [heq]
          simp only [quotaWeight, g, Finsupp.sum, Rat.smul_def, mul_neg, Finset.sum_neg_distrib]
        rw [hn]
        change -u x + -momentPrice θ (fun i => d i x) = _
        ring
      let V : S → ℝ := fun x => w x + quotaWeight r (fun i => g i x)
      obtain ⟨x,hx,hxmax⟩ := quotaSupport_attained V
        (hu.neg.upperSemicontinuous.add (quotaWeight_usc g hd r hr))
      have hbest : IsLeast (range fun x => u x + momentPrice θ (fun i => d i x))
          (-(quotaSupport V)) := by
        refine ⟨⟨x,?_⟩,?_⟩
        · have H := (hNeg x).symm.trans hx
          linarith
        · rintro _ ⟨y,rfl⟩
          have H := hxmax y
          change w y + quotaWeight r (fun i => g i y) ≤ _ at H
          rw [hNeg] at H
          linarith
      have hp' : schedulePricedInf u d θ = -quotaSupport V := hbest.csInf_eq
      have hbound : schedulePricedInf u d θ ≤ b := hb ⟨θ,hθ,rfl⟩
      rw [hp'] at hbound
      have hz : quotaWeight r (fun _ => (0 : ℝ)) = 0 := by simp [quotaWeight]
      rw [hz, sub_zero]
      linarith)
    exact neg_le_neg_iff.mp hb'

end InvariantsUniversality.Transport.MomentSchedule

