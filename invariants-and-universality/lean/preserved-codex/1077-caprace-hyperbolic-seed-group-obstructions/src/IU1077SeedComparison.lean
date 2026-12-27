import IU1077RadialOrbit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

open Set

def f (u v : Seed) := gap (orbit u) (orbit v)
abbrev d := seedWords.d

theorem fs (u v) : f u v = f v u := sym _ _
theorem ft (u v w) : f u w ≤ f u v + f v w := tri _ _ _
theorem fl (u v w : Seed) : f (u*v) (u*w) = f v w :=
  tr_gap u.val (orbit v) (orbit w)
theorem f0 (u) : f u u = 0 := zero _
theorem f4 (u v w z) : f u v + f w z ≤ max (f u w + f v z) (f u z + f v w) + 16 :=
  radial_four _ _ _ _

theorem ds (u v) : d u v = d v u := seedWords.d_symm _ _
theorem dt (u v w) : d u w ≤ d u v + d v w := seedWords.d_triangle _ _ _
theorem d0 (u) : d u u = 0 := seedWords.d_zero.mpr rfl

theorem upper : ∃ L : ℕ, ∀ x y, f x y ≤ L * d x y := by
  obtain ⟨L,hL⟩ := ((seedWords.ball_finite 1).image (f 1)).exists_le
  have single (x y) (h : d x y = 1) : f x y ≤ L := by
    have e := hL _ (mem_image_of_mem (f 1) ((seedWords.d_le (u := x) (v := y)).mp h.le))
    rw [← fl x 1 (x⁻¹*y),mul_one,mul_inv_cancel_left] at e
    exact e
  refine ⟨L,fun x y => ?_⟩
  induction h : d x y generalizing y with
  | zero => rw [seedWords.d_zero.mp h,f0,mul_zero]
  | succ n ih =>
    obtain ⟨z,hz,e⟩ := seedWords.geodesic x y n 1 h
    rw [Nat.mul_succ]
    exact (ft x z y).trans (Nat.add_le_add (ih _ hz) (single _ _ e))

theorem small_ball (n : ℕ) : ∃ L : ℕ, ∀ x y, f x y ≤ n → d x y ≤ L := by
  have h : {u | f 1 u ≤ n}.Finite := (finite_ball (orbit 1) n).preimage faithful.injOn
  obtain ⟨L,hL⟩ := (h.image (d 1)).exists_le
  refine ⟨L,fun x y hxy => ?_⟩
  have a : f 1 (x⁻¹*y) ≤ n := by rwa [← fl x,mul_one,mul_inv_cancel_left]
  have b := hL _ (mem_image_of_mem (d 1) (show _ ∈ {u | f 1 u ≤ n} from a))
  unfold d at *
  rwa [← seedWords.d_left x 1 (x⁻¹*y),mul_one,mul_inv_cancel_left] at b

theorem inverse_bound : ∃ L : ℕ, ∀ x y, d x y ≤ L * f x y := by
  obtain ⟨C,hC⟩ := dense
  obtain ⟨L,hL⟩ := small_ball (C+1+C)
  have along {a b n} (h : Steps a b n) (hn : n ≠ 0) :
      ∀ x y, gap a (orbit x) ≤ C → gap b (orbit y) ≤ C → d x y ≤ L*n := by
    induction h with
    | nil => contradiction
    | @cons a b c n e h ih =>
      intro x y hx hy
      have move (z : Seed) (hz : gap b (orbit z) ≤ C) : d x z ≤ L := by
        apply hL
        unfold f
        have := tri (orbit x) a b
        have := tri (orbit x) b (orbit z)
        rw [sym] at hx
        have := e.bound
        omega
      by_cases he : n = 0
      · have eq := eq_zero (Nat.eq_zero_of_le_zero (h.bound.trans he.le))
        rw [he,zero_add,mul_one]
        exact move y (eq.symm ▸ hy)
      obtain ⟨z,hz⟩ := hC b
      rw [Nat.mul_succ,add_comm]
      exact (dt x z y).trans (Nat.add_le_add (move z hz) (ih he _ _ hz hy))
  refine ⟨L,fun x y => ?_⟩
  by_cases h : f x y = 0
  · rw [faithful (eq_zero h),d0]; exact Nat.zero_le _
  exact along (short _ _) h x y (by rw [zero]; omega) (by rw [zero]; omega)

theorem comparison : ∃ L : ℕ, 1 ≤ L ∧ ∀ x y, f x y ≤ L * d x y ∧ d x y ≤ L * f x y := by
  obtain ⟨a,ha⟩ := upper
  obtain ⟨b,hb⟩ := inverse_bound
  exact ⟨a+b+1,by omega,fun x y => ⟨(ha x y).trans (Nat.mul_le_mul_right _ (by omega)),
    (hb x y).trans (Nat.mul_le_mul_right _ (by omega))⟩⟩

end
end IU1077.Cap.Development.Radial
