import KoebeWork.SepWinding
import Mathlib.Topology.Instances.Real.Lemmas

/-! A closed disk of a triangular packing avoids its opposite edge, with a
strict margin. This allows a common point of two closed disks to be
perturbed before ray crossing, including the case of a single tangency. -/
noncomputable section
namespace PlanarHost.PackingData.Sep
open SimpleGraph Filter Topology
open scoped Classical
universe u

private theorem weighted_norm (p q X Y Z W : ℝ) :
    (p*X+q*Z)^2 + (p*Y+q*W)^2 =
      p*(p+q)*(X^2 + Y^2) + q*(p+q)*(Z^2 + W^2) - p*q*((X-Z)^2+(Y-W)^2) := by
  ring

private theorem radius_bound {R S T p q : ℝ}
    (hr : 0 < R) (hs : 0 < S) (ht : 0 < T)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p+q) :
    (p+q)^2 * R^2 < p*(p+q)*(R+S)^2 + q*(p+q)*(R+T)^2 - p*q*(S+T)^2 := by
  have hw : 0 < p*S+q*T := by
    rcases hp.eq_or_lt with e|h
    · rw [← e,zero_add] at hpq
      exact add_pos_of_nonneg_of_pos (mul_nonneg hp hs.le) (mul_pos hpq ht)
    · exact add_pos_of_pos_of_nonneg (mul_pos h hs) (mul_nonneg hq ht.le)
  apply sub_pos.mp
  have h : p*(p+q)*(R+S)^2 + q*(p+q)*(R+T)^2 - p*q*(S+T)^2 - (p+q)^2 * R^2 =
      2*(p+q)*R*(p*S+q*T) + (p*S-q*T)^2 := by ring
  rw [h]
  exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)

variable {V : Type u} {G : SimpleGraph V} {a b c : V}
variable {P : PackingData G a b c} {x y r : V → ℝ}

def Tangent (G : SimpleGraph V) (x y r : V → ℝ) : Prop :=
  ∀ i j, G.Adj i j → (x i-x j)^2 + (y i-y j)^2 = (r i+r j)^2

/-- If the origin is in the closed disk i and in the closed radial sector
of a positive face, it is strictly on the inner side of the opposite edge. -/
theorem opposite (hr : ∀ i, 0 < r i) (he : Tangent G x y r)
    {i j k : V} (ht : P.t i j k) (hA : 0 < area x y i j k)
    (hin : (x i)^2+(y i)^2 ≤ (r i)^2)
    (hq : 0 ≤ side x y i j) (hp : 0 ≤ side x y k i) :
    0 < side x y j k := by
  by_contra! hn
  let A := area x y i j k
  let p := side x y k i
  let q := side x y i j
  have hsum : A ≤ p+q := by unfold A p q; rw [area_eq]; linarith
  have hpq : 0 < p+q := hA.trans_le hsum
  have hx : -(A*x i) = p*(x j-x i) + q*(x k-x i) := by unfold A p q area side; ring
  have hy : -(A*y i) = p*(y j-y i) + q*(y k-y i) := by unfold A p q area side; ring
  have h₁ := he _ _ (P.edge _ _ _ ht).symm
  have h₂ := he _ _ (P.edge _ _ _ (P.cyclic _ _ _ (P.cyclic _ _ _ ht)))
  have h₃ := he _ _ (P.edge _ _ _ (P.cyclic _ _ _ ht))
  rw [add_comm (r j)] at h₁
  rw [add_comm (r k)] at h₂
  have hX : (x j-x i)-(x k-x i) = x j-x k := by ring
  have hY : (y j-y i)-(y k-y i) = y j-y k := by ring
  have hid : A^2 * ((x i)^2+(y i)^2) =
      p*(p+q)*(r i+r j)^2 + q*(p+q)*(r i+r k)^2 - p*q*(r j+r k)^2 := by
    calc
      _ = (-(A*x i))^2 + (-(A*y i))^2 := by ring
      _ = _ := by rw [hx,hy,weighted_norm,hX,hY,h₁,h₂,h₃]
  have hle : A^2 * ((x i)^2+(y i)^2) ≤ (p+q)^2 * (r i)^2 :=
    mul_le_mul (pow_le_pow_left₀ hA.le hsum 2) hin (by positivity) (by positivity)
  rw [hid] at hle
  exact (radius_bound (hr i) (hr j) (hr k) hp hq hpq).not_ge hle

/-- A common point on the center segment, obtained by dividing it in the
ratio of the radii. The centers themselves need not be known distinct. -/
theorem shared {i j : V} (hr : ∀ i, 0 < r i)
    (h : (x i-x j)^2+(y i-y j)^2 ≤ (r i+r j)^2) :
    ∃ u v : ℝ, (x i-u)^2+(y i-v)^2 ≤ (r i)^2 ∧ (x j-u)^2+(y j-v)^2 ≤ (r j)^2 := by
  have hp : 0 < r i+r j := add_pos (hr i) (hr j)
  let m (f : V → ℝ) := (r j*f i+r i*f j)/(r i+r j)
  have hi (f : V → ℝ) : (r i+r j)*(f i-m f) = r i*(f i-f j) := by
    unfold m
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']
    ring
  have hj (f : V → ℝ) : (r i+r j)*(f j-m f) = -(r j*(f i-f j)) := by
    unfold m
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']
    ring
  refine ⟨m x,m y,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
    rw [mul_add,← mul_pow,← mul_pow,hi,hi,mul_pow,mul_pow,← mul_add,mul_comm (_ ^ 2) ((r i)^2)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
    rw [mul_add,← mul_pow,← mul_pow,hj,hj,neg_sq,neg_sq,mul_pow,mul_pow,← mul_add,
      mul_comm (_ ^ 2) ((r j)^2)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

def shift (f : V → ℝ) (s : ℝ) (i : V) := f i - s

theorem Tangent.shifted (he : Tangent G x y r) (s t : ℝ) :
    Tangent G (shift x s) (shift y t) r := by
  intro i j hij
  simpa only [shift,sub_sub_sub_cancel_right] using he i j hij

theorem Oriented.shifted (ho : Oriented P x y) (s t : ℝ) :
    Oriented P (shift x s) (shift y t) := by
  intro i j k ht
  simpa only [area,shift,sub_sub_sub_cancel_right] using ho i j k ht

private theorem perturb_side {i j : V} (h : x i ≠ x j ∨ y i ≠ y j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, side (shift x t) (shift y (t^2)) i j ≠ 0 := by
  by_cases hn : side x y i j = 0
  · have hlin : ∀ᶠ t : ℝ in 𝓝[>] 0, (y i-y j)+t*(x j-x i) ≠ 0 := by
      by_cases hy : y i = y j
      · have hx := h.resolve_right (not_ne_iff.mpr hy)
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hy,sub_self,zero_add]
        exact mul_ne_zero (show 0 < t from ht).ne' (sub_ne_zero.mpr hx.symm)
      · have hc : ContinuousAt (fun t : ℝ => (y i-y j)+t*(x j-x i)) 0 := by fun_prop
        exact (hc.eventually_ne (by simpa using sub_ne_zero.mpr hy)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlin,self_mem_nhdsWithin] with t ht hp
    have heq : side (shift x t) (shift y (t^2)) i j =
        side x y i j + t*((y i-y j)+t*(x j-x i)) := by unfold side shift; ring
    rw [heq,hn,zero_add]
    exact mul_ne_zero (show 0 < t from hp).ne' ht
  · have hc : ContinuousAt (fun t : ℝ => side (shift x t) (shift y (t^2)) i j) 0 := by
      unfold side shift
      fun_prop
    exact (hc.eventually_ne (by simpa only [side,shift,zero_pow (by decide : 2 ≠ 0),sub_zero]
      using hn)).filter_mono nhdsWithin_le_nhds

/-- A small displacement along a parabola avoids every edge line and every
horizontal vertex line simultaneously. -/
theorem generic_near [Finite V] (hr : ∀ i, 0 < r i) (he : Tangent G x y r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Generic G (shift x t) (shift y (t^2)) := by
  unfold Generic
  rw [eventually_and, eventually_all, eventually_all]
  constructor
  · intro i
    by_cases h : y i = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [shift,h,zero_sub]
      exact neg_ne_zero.mpr (sq_pos_of_pos (show 0 < t from ht)).ne'
    · have hc : ContinuousAt (fun t : ℝ => y i-t^2) 0 := by fun_prop
      exact (hc.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds
  · intro i
    rw [eventually_all]
    intro j
    apply eventually_imp_distrib_left.mpr
    intro hij
    apply perturb_side
    by_contra! hc
    have H := he i j hij
    rw [hc.1,hc.2,sub_self,sub_self] at H
    linarith [sq_pos_of_pos (add_pos (hr i) (hr j))]

def Safe (P : PackingData G a b c) (x y : V → ℝ) (i : V) : Prop :=
  ∀ j k, P.t i j k → 0 < area x y i j k →
    0 < side x y i j → 0 < side x y k i → 0 < side x y j k

private theorem strict_near {i j : V} (h : 0 < side x y i j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < side (shift x t) (shift y (t^2)) i j := by
  have hc : ContinuousAt (fun t : ℝ => side (shift x t) (shift y (t^2)) i j) 0 := by
    unfold side shift
    fun_prop
  exact (continuousAt_const.eventually_lt hc
    (by simpa only [side, shift, zero_pow (by decide : 2 ≠ 0), sub_zero] using h)).filter_mono
      nhdsWithin_le_nhds

theorem safe_near [Finite V] (P : PackingData G a b c) (hr : ∀ i, 0 < r i)
    (he : Tangent G x y r) (i : V) (hin : (x i)^2+(y i)^2 ≤ (r i)^2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Safe P (shift x t) (shift y (t^2)) i := by
  unfold Safe
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  apply eventually_imp_distrib_left.mpr
  intro ht
  have harea (t : ℝ) : area (shift x t) (shift y (t^2)) i j k = area x y i j k := by
    simp only [area,shift,sub_sub_sub_cancel_right]
  simp_rw [harea]
  apply eventually_imp_distrib_left.mpr
  intro ha
  by_cases hq : 0 ≤ side x y i j
  · by_cases hp : 0 ≤ side x y k i
    · filter_upwards [strict_near (opposite hr he ht ha hin hq hp)] with t h
      exact fun _ _ => h
    · have hp' : 0 < side x y i k := by rw [reverse x y k i]; linarith
      filter_upwards [strict_near hp'] with t h
      intro _ h'
      rw [reverse _ _ k i] at h
      linarith
  · have hq' : 0 < side x y j i := by rw [reverse x y i j]; linarith
    filter_upwards [strict_near hq'] with t h
    intro h' _
    rw [reverse _ _ i j] at h
    linarith

end PlanarHost.PackingData.Sep
