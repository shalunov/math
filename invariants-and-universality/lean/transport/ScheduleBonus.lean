module

public import ScheduleFixed
import Mathlib.Tactic.Linarith

/-! Transfer an exact unrestricted bonus dual from compact surrogates to
the actual (possibly discontinuous) payoff. -/

public section

open scoped BigOperators Classical
open Set

namespace InvariantsUniversality.Transport.MomentSchedule

variable {S I : Type*}

/-- Actual priced infimum over the entire original law body, with
deficit sign threshold minus mass. -/
@[expose] noncomputable def schedulePricedInf (h : S → ℝ) (d : I → S → ℝ)
    (θ : I →₀ ℝ) : ℝ :=
  sInf (range fun x => h x + momentPrice θ (fun i => d i x))

/-- The admissible values of all finite nonnegative schedule-bonus prices. -/
@[expose] def scheduleBonusValues (h : S → ℝ) (d : I → S → ℝ) : Set ℝ :=
  {v | ∃ θ : I →₀ ℝ, (∀ i, 0 ≤ θ i) ∧ schedulePricedInf h d θ = v}

theorem momentPrice_add_weights (p q : I →₀ ℝ) (s : I → ℝ) :
    momentPrice (p + q) s = momentPrice p s + momentPrice q s := by
  unfold momentPrice
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun i a b => add_mul a b (s i))

theorem momentPrice_mono_nonneg {θ : I →₀ ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {v w : I → ℝ} (h : ∀ i, v i ≤ w i) :
    momentPrice θ v ≤ momentPrice θ w :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hθ i)

theorem momentPrice_nonpos_of_deficits {θ : I →₀ ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {s : I → ℝ} (hs : ∀ i, s i ≤ 0) :
    momentPrice θ s ≤ 0 := by
  unfold momentPrice Finsupp.sum
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hθ i) (hs i)

theorem schedule_priced_bddBelow {h : S → ℝ} {d : I → S → ℝ}
    (hh : BddBelow (range h)) (hd : ∀ i, BddBelow (range (d i))) (θ : I →₀ ℝ)
    (hθ : ∀ i, 0 ≤ θ i) :
    BddBelow (range fun x => h x + momentPrice θ (fun i => d i x)) := by
  obtain ⟨m,hm⟩ := hh
  choose l hl using hd
  refine ⟨m + momentPrice θ l, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact add_le_add (hm (mem_range_self x))
    (momentPrice_mono_nonneg hθ (fun i => hl i (mem_range_self x)))

/-- Exact unrestricted schedule-bonus bridge. A true priced identity is
needed only for each surrogate u, not for the original payoff h. The
surrogate's deficit correction is valid on the entire law body; its
opposite approximation need only hold on scheduled laws. The bonus
is added to any finite nonnegative surrogate price, keeping the
original infimum unrestricted. -/
theorem unrestricted_schedule_bonus_of_surrogates
    (h : S → ℝ) (d : I → S → ℝ) (Q : Set S) (hne : Q.Nonempty)
    (hfeas : ∀ x ∈ Q, ∀ i, d i x ≤ 0)
    (hh : BddBelow (range h)) (hd : ∀ i, BddBelow (range (d i)))
    (happrox : ∀ ε > (0 : ℝ), ∃ (u : S → ℝ) (β : I →₀ ℝ),
      BddBelow (range u) ∧ (∀ i, 0 ≤ β i) ∧
      (∀ x, u x ≤ h x + ε + momentPrice β (fun i => d i x)) ∧
      (∀ x ∈ Q, h x ≤ u x + ε) ∧
      IsLUB (scheduleBonusValues u d) (sInf (u '' Q))) :
    IsLUB (scheduleBonusValues h d) (sInf (h '' Q)) := by
  have hnS : Nonempty S := hne.elim fun x _ => ⟨x⟩
  refine ⟨?_,?_⟩
  · rintro _ ⟨θ,hθ,rfl⟩
    apply le_csInf (hne.image h)
    rintro _ ⟨x,hx,rfl⟩
    have hc : schedulePricedInf h d θ ≤ h x + momentPrice θ (fun i => d i x) :=
      csInf_le (schedule_priced_bddBelow hh hd θ hθ) (mem_range_self x)
    have hp := momentPrice_nonpos_of_deficits hθ (hfeas x hx)
    linarith
  · intro b hb
    apply le_of_forall_pos_le_add
    intro ε hε
    let e := ε / 2
    have he : 0 < e := half_pos hε
    obtain ⟨u,β,hu,hβ,hglob,hloc,hdual⟩ := happrox e he
    have hUpper (θ : I →₀ ℝ) (hθ : ∀ i, 0 ≤ θ i) :
        schedulePricedInf u d θ ≤ b + e := by
      let ψ := θ + β
      have hψ (i : I) : 0 ≤ ψ i := add_nonneg (hθ i) (hβ i)
      have hbase : schedulePricedInf h d ψ ≤ b := hb ⟨ψ,hψ,rfl⟩
      have hshift : schedulePricedInf u d θ - e ≤ schedulePricedInf h d ψ := by
        apply le_csInf (range_nonempty _)
        rintro _ ⟨x,rfl⟩
        have hi : schedulePricedInf u d θ ≤ u x + momentPrice θ (fun i => d i x) :=
          csInf_le (schedule_priced_bddBelow hu hd θ hθ) (mem_range_self x)
        change schedulePricedInf u d θ - e ≤ h x + momentPrice (θ+β) (fun i => d i x)
        rw [momentPrice_add_weights]
        linarith [hglob x]
      linarith
    have hu_upper : sInf (u '' Q) ≤ b + e := hdual.2 (fun v hv => by
      obtain ⟨θ,hθ,heq⟩ := hv
      rw [← heq]
      exact hUpper θ hθ)
    have hQs : sInf (h '' Q) - e ≤ sInf (u '' Q) := by
      apply le_csInf (hne.image u)
      rintro _ ⟨x,hx,rfl⟩
      have hl : sInf (h '' Q) ≤ h x :=
        csInf_le (hh.mono (image_subset_range _ _)) (mem_image_of_mem h hx)
      linarith [hloc x hx]
    dsimp only [e] at hu_upper hQs
    linarith

/-- A uniform strictly positive deficit certificate prices an empty
schedule out: scaling the finite nonnegative weights makes the dual
unbounded, without assigning a finite real value to the empty primal. -/
theorem unrestricted_schedule_bonus_unbounded_of_uniform_deficit [Nonempty S]
    (h : S → ℝ) (d : I → S → ℝ) (hh : BddBelow (range h))
    (θ : I →₀ ℝ) (hθ : ∀ i, 0 ≤ θ i) (δ : ℝ) (hδ : 0 < δ)
    (hdef : ∀ x, δ ≤ momentPrice θ (fun i => d i x)) :
    ∀ B : ℝ, ∃ v ∈ scheduleBonusValues h d, B < v := by
  obtain ⟨l,hl⟩ := hh
  intro B
  let t := max 0 ((B - l + 1) / δ)
  have ht : 0 ≤ t := le_max_left _ _
  have ht1 : B - l + 1 ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  let ψ := θ.mapRange (t * ·) (mul_zero t)
  have hψ (i : I) : 0 ≤ ψ i := mul_nonneg ht (hθ i)
  have hn (p : I → ℝ) : momentPrice ψ p = t * momentPrice θ p := by
    simp only [ψ, momentPrice]
    rw [Finsupp.sum_mapRange_index (h := fun i r => r * p i) (fun _ => zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum, mul_assoc]
  refine ⟨schedulePricedInf h d ψ,⟨ψ,hψ,rfl⟩,(lt_add_of_pos_right B zero_lt_one).trans_le ?_⟩
  apply le_csInf (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  change B + 1 ≤ h x + momentPrice ψ (fun i => d i x)
  rw [hn]
  linarith [hl (mem_range_self x),mul_le_mul_of_nonneg_left (hdef x) ht]

end InvariantsUniversality.Transport.MomentSchedule

