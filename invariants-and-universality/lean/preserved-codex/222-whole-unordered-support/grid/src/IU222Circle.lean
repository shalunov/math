import IU222Disc
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


def radius (u z : N M) := num (prodN (norm2 u) (S z))
def factor (u z a : N M) := num (prodN (others u a) (S z))
def xAxis (u z a : N M) := factor u z a * (num u * num u - num a * num a)
def yAxis (u z a : N M) := factor u z a * (2 * num u * num a)
def chord (u z a b : N M) := xAxis u z a * xAxis u z b + yAxis u z a * yAxis u z b

theorem factorD (u z : N M) {a : Γ → N M} (v : Num A a) :
    ZV A (fun x => factor u z (a x)) :=
  ZV.nat (prodD (othersD u v) (Num.const _))

theorem xAxisD (u z : N M) {a : Γ → N M} (v : Num A a) :
    ZV A (fun x => xAxis u z (a x)) :=
  (factorD u z v).mul ((ZV.const _).sub ((ZV.nat v).mul (ZV.nat v)))

theorem yAxisD (u z : N M) {a : Γ → N M} (v : Num A a) :
    ZV A (fun x => yAxis u z (a x)) :=
  (factorD u z v).mul ((ZV.const _).mul (ZV.nat v))

variable {u₀ z : N M}
theorem radius_pos (v : 0 < u₀) (z : N M) : 0 < radius u₀ z := by
  rw [radius,← n0,nltZ]
  refine D.ind (r:=fun i => 0 < prodN (norm2 u₀) i) ?_ ?_ ?_ (S z)
  · exact (Num.const _).lt (prodD (FnV.fixed (normD _)) (Num.norm (V.root _)))
  · rw [prod0 (normD _)]; exact next _
  intro i w
  rw [prodS (normD _)]
  exact wt_positive w (tll (wt_positive v v) (leP _ _))

theorem radius_eq (u : N M) (h : a ≤ z) :
    radius u z = factor u z a * (num u * num u + num a * num a) := by
  rw [radius,disc_eq u a,ite_eq_left (ltS.mpr h),nweight,norm2,nadd,Decode.square,
    Decode.square,nweight,nweight]; rfl

theorem prod_bound {r s t : Z M} (x : 0 ≤ r) (y : r ≤ s) (v : r ≤ t) :
    r*r ≤ s*t := by
  have u := mul_le_mul_of_nonneg_left y x
  have w := mul_le_mul_of_nonneg_left v (show 0 ≤ s by grind)
  grind

theorem sq_mono (h : a ≤ b) : num a * num a ≤ num b * num b :=
  prod_bound (nn a) (nle.mpr h) (nle.mpr h)

theorem x_pos (z : N M) (h : a ≤ u₀) : 0 ≤ xAxis u₀ z a :=
  mul_nonneg (nn _) (by have := sq_mono h; grind)

theorem y_pos (u z a : N M) : 0 ≤ yAxis u z a :=
  mul_nonneg (nn _) (mul_nonneg (mul_nonneg (by grind) (nn _)) (nn _))

theorem chord_pos (z : N M) (h : a ≤ u₀) (l : b ≤ u₀) : 0 ≤ chord u₀ z a b := by
  have := mul_nonneg (x_pos z h) (x_pos z l)
  have := mul_nonneg (y_pos u₀ z a) (y_pos u₀ z b)
  unfold chord
  grind

theorem chord_identity (u : N M) (h : a ≤ z) (t : b ≤ z) :
    radius u z * radius u z - chord u z a b =
      2 * (factor u z a * factor u z b) * (num u * num u) *
        ((num a - num b) * (num a - num b)) := by
  have e := congr (congrArg (fun r s : Z M => r * s) (radius_eq u h)) (radius_eq u t)
  unfold chord xAxis yAxis
  rw [e]
  grind

end Switch
end IU222FO.Decode
