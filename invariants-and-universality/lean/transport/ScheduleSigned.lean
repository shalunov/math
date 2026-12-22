module

public import QuotaDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real signed equality prices from the exact rational compact quota theorem. -/

public section

open scoped BigOperators Classical
open Set
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.MomentSchedule

variable {S J : Type*} [TopologicalSpace S]

/-- A finite signed real moment price. -/
@[expose] noncomputable def momentPrice (m : J →₀ ℝ) (a : J → ℝ) : ℝ :=
  m.sum fun j r => r * a j

theorem momentPrice_continuous (g : J → S → ℝ) (hg : ∀ i, Continuous (g i)) (m : J →₀ ℝ) :
    Continuous (fun x => momentPrice m (fun j => g j x)) := by
  simp only [momentPrice, Finsupp.sum]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (hg j)

/-- A paired family really consists of opposite equalities, not only
one-sided observations. -/
private theorem moment_eq_iff_quotas (a b : J → ℝ) :
    (∀ j, a j = b j) ↔
      ∀ j, (Sum.elim (fun i => -b i) b : J ⊕ J → ℝ) j ≤
        (Sum.elim (fun i => -a i) a) j := by
  constructor
  · intro h j
    cases j <;> simp [h]
  · intro h j
    exact le_antisymm (neg_le_neg_iff.mp (h (Sum.inl j))) (h (Sum.inr j))

/-- Merge a rational pair of opposite quota multipliers into a signed real price. -/
@[expose] noncomputable def mergeMomentPrices (r : (J ⊕ J) →₀ ℚ) : J →₀ ℝ :=
  let p := Finsupp.sumFinsuppEquivProdFinsupp r
  (p.1 - p.2).mapRange (fun v : ℚ => (v : ℝ)) Rat.cast_zero

theorem quotaWeight_opposite_eq_neg_momentPrice (r : (J ⊕ J) →₀ ℚ) (a : J → ℝ) :
    quotaWeight r (Sum.elim (fun j => -a j) a) = -momentPrice (mergeMomentPrices r) a := by
  let p := Finsupp.sumFinsuppEquivProdFinsupp r
  have he : p.1.sumElim p.2 = r := Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply r
  change quotaWeight r (Sum.elim (fun j => -a j) a) =
    -momentPrice ((p.1-p.2).mapRange (fun v : ℚ => (v : ℝ)) Rat.cast_zero) a
  rw [quotaWeight, ← he, Finsupp.sum_sumElim, momentPrice,
    Finsupp.sum_mapRange_index (h := fun j (q : ℝ) => q * a j) (fun _ => zero_mul _),
    Finsupp.sum_sub_index (h := fun j (q : ℚ) => (q : ℝ) * a j)
      (fun _ _ _ => by rw [Rat.cast_sub, sub_mul])]
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Rat.smul_def, mul_neg, Finsupp.sum,
    Finset.sum_neg_distrib, neg_sub]
  ring

/-- Joint mixing of equalities and a convex objective on a compact domain. -/
@[expose] def JointMomentMix (w : S → ℝ) (g : J → S → ℝ) : Prop :=
  ∀ (x y : S) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 → ∃ z : S,
    w z ≤ a*w x+b*w y ∧ ∀ j, g j z = a*g j x+b*g j y

variable [Nonempty S] [CompactSpace S]

private theorem compact_inf_neg_support (u : S → ℝ) (hu : Continuous u) :
    sInf (range u) = -quotaSupport (fun z => -u z) := by
  have huc : UpperSemicontinuous (fun z => -u z) := hu.neg.upperSemicontinuous
  obtain ⟨x,hx,hmax⟩ := quotaSupport_attained _ huc
  have hl : IsLeast (range u) (u x) := ⟨mem_range_self x, by
    rintro _ ⟨y,rfl⟩
    rw [← hx] at hmax
    exact neg_le_neg_iff.mp (hmax y)⟩
  rw [hl.csInf_eq, ← hx, neg_neg]

/-- The fixed compact feasible moment problem equals the supremum of
ordinary signed real finite-support moment prices. The feasible optimum
is attained. This is the first compact price stage of the scheduled dual. -/
theorem compact_moment_min_eq_real_signed_dual
    (g : J → S → ℝ) (c : J → ℝ) (w : S → ℝ)
    (hg : ∀ j, Continuous (g j)) (hw : Continuous w) (hmix : JointMomentMix w g)
    (hf : ∃ x : S, ∀ j, g j x = c j) :
    ∃ x : S, (∀ j, g j x = c j) ∧
      (∀ y : S, (∀ j, g j y = c j) → w x ≤ w y) ∧
      IsLUB {v : ℝ | ∃ m : J →₀ ℝ,
        sInf (range fun y => w y + momentPrice m (fun j => g j y) - momentPrice m c) = v} (w x) := by
  let G : (J ⊕ J) → S → ℝ := Sum.elim (fun j x => -g j x) g
  let C : (J ⊕ J) → ℝ := Sum.elim (fun j => -c j) c
  let W : S → ℝ := fun x => -w x
  have hG (j : J ⊕ J) : UpperSemicontinuous (G j) := by
    cases j with
    | inl j => exact (hg j).neg.upperSemicontinuous
    | inr j => exact (hg j).upperSemicontinuous
  have hMix : JointQuotaMix (fun j : Option (J ⊕ J) => j.elim W G) := by
    intro x y a b ha hb hab
    obtain ⟨z,hz,hEq⟩ := hmix x y a b ha hb hab
    refine ⟨z,fun j => ?_⟩
    cases j with
    | none =>
      change a * (-w x) + b * (-w y) ≤ -w z
      linarith
    | some i =>
      cases i with
      | inl i =>
        change a * (-g i x) + b * (-g i y) ≤ -g i z
        linarith [hEq i]
      | inr i => exact (hEq i).ge
  have hiff (x : S) : (∀ j, g j x = c j) ↔ ∀ j, C j ≤ G j x := by
    have H := moment_eq_iff_quotas (fun j => g j x) c
    exact H.trans ⟨fun h j => by cases j <;> exact h _,
      fun h j => by cases j <;> exact h _⟩
  have hfeas : ∃ x : S, ∀ j, C j ≤ G j x := hf.imp fun x => (hiff x).mp
  obtain ⟨x,hx,hm,hInf⟩ := compact_quota_constrained_max_eq_rational_inf G C W hG
    hw.neg.upperSemicontinuous hMix hfeas
  have hEqX : ∀ j, g j x = c j := (hiff x).mpr hx
  have hCont (m : J →₀ ℝ) :
      Continuous (fun y => w y + momentPrice m (fun j => g j y) - momentPrice m c) :=
    (hw.add (momentPrice_continuous g hg m)).sub continuous_const
  refine ⟨x,hEqX,fun y hy => neg_le_neg_iff.mp
    (hm y ((hiff y).mp hy)),⟨?_,?_⟩⟩
  · rintro _ ⟨m,rfl⟩
    let P : S → ℝ := fun y => w y + momentPrice m (fun j => g j y) - momentPrice m c
    obtain ⟨y,_,hy⟩ := IsCompact.exists_isMinOn isCompact_univ univ_nonempty (hCont m).continuousOn
    have hIs : IsLeast (range P) (P y) := ⟨mem_range_self y, by
      rintro _ ⟨z,rfl⟩
      exact hy (mem_univ z)⟩
    change sInf (range P) ≤ w x
    rw [hIs.csInf_eq]
    have hle : P y ≤ P x := hy (mem_univ x)
    have hPx : P x = w x := by
      change w x + momentPrice m (fun j => g j x) - momentPrice m c = _
      rw [show (fun j => g j x) = c from funext hEqX, add_sub_cancel_right]
    exact hle.trans_eq hPx
  · intro b hb
    have hl : -b ≤ W x := hInf.2 (fun v hv => by
      obtain ⟨r,_,rfl⟩ := hv
      let m := mergeMomentPrices r
      let P : S → ℝ := fun y => w y + momentPrice m (fun j => g j y) - momentPrice m c
      have he (y : S) : W y + quotaWeight r (fun j => G j y) =
          -(w y + momentPrice m (fun j => g j y)) := by
        have h := quotaWeight_opposite_eq_neg_momentPrice r (fun j => g j y)
        have hfun : (fun j => G j y) = Sum.elim (fun j => -g j y) (fun j => g j y) := by
          funext j
          cases j <;> rfl
        change -w y + quotaWeight r (fun j => G j y) = _
        rw [hfun, h]
        ring
      have hc : quotaWeight r C = -momentPrice m c := quotaWeight_opposite_eq_neg_momentPrice r c
      have hS :
          quotaSupport (fun y => -(P y)) =
            quotaSupport (fun y => W y + quotaWeight r (fun j => G j y)) + momentPrice m c := by
        let V : S → ℝ := fun y => W y + quotaWeight r (fun j => G j y)
        have hV (y : S) : -(P y) = V y + momentPrice m c := by
          dsimp only [P,V]
          rw [he]
          ring
        have hVcont : Continuous V := by
          have HE : V = (fun y => -(w y + momentPrice m (fun j => g j y))) := funext he
          rw [HE]
          exact (hw.add (momentPrice_continuous g hg m)).neg
        obtain ⟨y,hy,hmax⟩ := quotaSupport_attained V hVcont.upperSemicontinuous
        have hI : IsGreatest (range fun y => -(P y)) (quotaSupport V + momentPrice m c) := by
          refine ⟨⟨y,(hV y).trans (congrArg (fun v => v + momentPrice m c) hy)⟩,?_⟩
          rintro _ ⟨z,rfl⟩
          change -(P z) ≤ _
          rw [hV]
          exact add_le_add_left (hmax z) _
        exact hI.csSup_eq
      have hb' : sInf (range P) ≤ b := hb ⟨m,rfl⟩
      rw [compact_inf_neg_support P (hCont m),hS] at hb'
      rw [hc]
      linarith)
    exact neg_le_neg_iff.mp hl

end InvariantsUniversality.Transport.MomentSchedule

