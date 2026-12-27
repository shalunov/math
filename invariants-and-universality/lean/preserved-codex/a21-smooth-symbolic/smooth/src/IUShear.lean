import IUFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth periodic step functions, and their area-preserving shear lifts. -/
noncomputable section
open Filter Function Topology Set MeasureTheory
open scoped ContDiff
namespace ToralAbC

/-- Zero near the seams, one on the closed inner kernel. -/
def plateau (ε t : ℝ) := Real.smoothTransition ((t - ε/2) / (ε/2)) *
  Real.smoothTransition ((1 - ε/2 - t) / (ε/2))

theorem plateau_smooth (ε : ℝ) : ContDiff ℝ ∞ (plateau ε) := by
  unfold plateau
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

variable {ε : ℝ}
theorem plateau_zero (he : 0 < ε) {t : ℝ} (h : t ≤ ε/2 ∨ 1-ε/2 ≤ t) :
    plateau ε t = 0 := by
  unfold plateau
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (half_pos he).le),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (half_pos he).le),mul_zero]

theorem plateau_one (he : 0 < ε) {t : ℝ} (h : ε ≤ t ∧ t ≤ 1-ε) :
    plateau ε t = 1 := by
  unfold plateau
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (half_pos he)).mpr
        (show 1 * (ε/2) ≤ t - ε/2 by linarith)),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ (half_pos he)).mpr
        (show 1 * (ε/2) ≤ 1-ε/2-t by linarith)),one_mul]

def stair (ε : ℝ) (a : ℤ → ℝ) (x : ℝ) := a ⌊x⌋ * plateau ε (x - ⌊x⌋)

theorem stair_smooth (he : 0 < ε) (a : ℤ → ℝ) : ContDiff ℝ ∞ (stair ε a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases (Int.floor_le x).eq_or_lt with h|h
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show x - ε/2 < x by linarith)
      (show x < x + ε/2 by linarith)] with y hy
    have hz : y - (⌊y⌋:ℝ) ≤ ε/2 ∨ 1-ε/2 ≤ y - (⌊y⌋:ℝ) := by
      rcases le_or_gt ⌊x⌋ ⌊y⌋ with h'|h'
      · have : (⌊x⌋:ℝ) ≤ ⌊y⌋ := by exact_mod_cast h'
        left; linarith [hy.2]
      · have : (⌊y⌋:ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast (show ⌊y⌋ + 1 ≤ ⌊x⌋ by omega)
        right; linarith [hy.1]
    simp only [stair, plateau_zero he hz,mul_zero]
  · have hs : ContDiff ℝ ∞ (fun y : ℝ => a ⌊x⌋ * plateau ε (y - ⌊x⌋)) :=
      contDiff_const.mul ((plateau_smooth _).comp (contDiff_id.sub contDiff_const))
    apply hs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h (Int.lt_floor_add_one x)] with y hy
    simp [stair,Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩]

theorem stair_shift {a : ℤ → ℝ} {m : ℤ} (ha : Periodic a m) (x : ℝ) :
    stair ε a (x + m) = stair ε a x := by
  unfold stair
  rw [Int.floor_add_intCast, ha _, Int.cast_add,add_sub_add_right_eq_sub]

def Core (ε : ℝ) (i : ℤ) (x : ℝ) := (i:ℝ) + ε ≤ x ∧ x ≤ (i:ℝ) + 1 - ε

theorem stair_on (he : 0 < ε) (a : ℤ → ℝ) {i : ℤ} {x : ℝ} (h : Core ε i x) :
    stair ε a x = a i := by
  unfold Core at h
  have hi : ⌊x⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  unfold stair
  rw [hi,plateau_one he (show ε ≤ x - (i:ℝ) ∧ x - (i:ℝ) ≤ 1-ε by constructor <;> linarith),
    mul_one]

structure Profile where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  periodic : Periodic f 1

namespace Profile
variable (p : Profile)

def opp : Profile := ⟨fun x => -p.f x,p.smooth.neg,fun x => congrArg Neg.neg (p.periodic x)⟩

theorem deck (x : ℝ) (z : ℤ) : p.f (x+z) = p.f x := by
  simpa using p.periodic.int_mul z x

def v (x : V) : V := (x.1,x.2+p.f x.1)
def h (x : V) : V := (x.1+p.f x.2,x.2)
theorem vs : ContDiff ℝ ∞ p.v := contDiff_fst.prodMk (contDiff_snd.add (p.smooth.comp contDiff_fst))
theorem hs : ContDiff ℝ ∞ p.h := (contDiff_fst.add (p.smooth.comp contDiff_snd)).prodMk contDiff_snd
theorem vd : Deck p.v := by
  intro x z
  ext <;> simp [v,vec,deck,add_right_comm]
theorem hd : Deck p.h := by
  intro x z
  ext <;> simp [h,vec,deck,add_right_comm]

private def pC (x : C) : C :=
  p.f (surjInv (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ))) x)

private theorem pC_coe (x : ℝ) : p.pC x = (p.f x : C) := by
  let y := surjInv (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ))) (x:C)
  have he : (y:C) = x := surjInv_eq _ _
  obtain ⟨m,hm⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  have h' : y = x + (m:ℝ) := by
    have : (m:ℝ) = y - x := by simpa using hm
    linarith
  change (p.f y : C) = _
  rw [h',deck]

theorem vlaw : MeasurePreserving (down p.v) area area := by
  have he : down p.v = (fun x : Torus => (x.1,x.2+p.pC x.1)) := by
    funext x
    obtain ⟨y,rfl⟩ := quotientT.surjective x
    rw [p.vd.covers]
    simp [πT,v,pC_coe]
  have hm := (p.vd.cont p.vs.continuous).measurable
  rw [he] at hm ⊢
  exact (MeasurePreserving.id (volume : Measure C)).skew_product
    (g := fun x y : C => y + p.pC x) hm.snd
    (ae_of_all _ fun x => (measurePreserving_add_right volume (p.pC x)).map_eq)

theorem hlaw : MeasurePreserving (down p.h) area area := by
  have he : down p.h = Prod.swap ∘ down p.v ∘ Prod.swap := by
    funext x
    obtain ⟨y,rfl⟩ := quotientT.surjective x
    rw [p.hd.covers,comp_apply,comp_apply,show (πT y).swap = πT y.swap by rfl,p.vd.covers]
    rfl
  have sw : MeasurePreserving Prod.swap area area := Measure.measurePreserving_swap
  rw [he]
  exact sw.comp (p.vlaw.comp sw)

def vertical : Lift :=
  ⟨p.v,p.opp.v,fun x => by simp [v,opp],fun x => by simp [v,opp],
    p.vs,p.opp.vs,p.vd,p.opp.vd,p.vlaw,p.opp.vlaw⟩
def horizontal : Lift :=
  ⟨p.h,p.opp.h,fun x => by simp [h,opp],fun x => by simp [h,opp],
    p.hs,p.opp.hs,p.hd,p.opp.hd,p.hlaw,p.opp.hlaw⟩
end Profile
end ToralAbC
