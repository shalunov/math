import DDNativeAffine
import IUGeometry
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
theorem addCircle_natural_eq_zero (n : ℕ) :
    (((n : ℝ) : AddCircle (1 : ℝ))) = 0 := by
  rw [show (n : ℝ) = n • (1 : ℝ) by simp, AddCircle.coe_nsmul, AddCircle.coe_period]
  simp
theorem torus_horizontal_address (k l q p i z t : ℕ)
    (hz : z < k) (ht : t < l*q) (hq : 0 < q) (u : ℝ) :
    let W := l*q
    let D := k*W
    let Q := D*q
    let P := p*D+1
    let m := D*i+z*W+t
    (((m : ℝ)*((P : ℝ)/Q)+u/Q : ℝ) : AddCircle (1 : ℝ)) =
      (((((m*p+i)%q : Nat) : ℝ)/q+((z : ℝ)+(t+u)/W)/(k*q) : ℝ) : AddCircle (1 : ℝ)) := by
  intro W D Q P m
  have hh := unwrapped_torus_coordinate k l q p i z t hz ht hq u
  change (m : ℝ)*((P : ℝ)/Q)+u/Q = _ at hh
  rw [hh, add_assoc, AddCircle.coe_add, addCircle_natural_eq_zero, zero_add]
open ToralAbC
theorem step_core_at_address {A : ℕ → Type} {n : ℕ} {a : Angle} {s : Pos}
    (D : Instruction A n a s) (e : Tolerances) (w : Word A (n+1))
    (h : Lift) (hImp : D.Implements e w h) (l i : ℕ)
    (z : Fin (D.grid e).k.val) (j : Fin (D.grid e).s.val)
    (t : ℕ) (ht : t < l*a.q) (u v : ℝ)
    (hu : (D.grid e).inner ((t+u)/(l*a.q))) (hv : (D.grid e).inner v) :
    let q := a.q
    let k := (D.grid e).k.val
    let W := l*q
    let P := a.p*(k*W)+1
    let Q := k*W*q
    let m := (k*W)*i+z.val*W+t
    let sheet := (m*a.p+i)%q
    h.torus (πT ⟨(m : ℝ)*(P/Q)+u/Q, (j.val+v)/(D.grid e).s.val⟩) =
      πT (shift (((sheet : ℝ)+Twist.offset n q (z.val/D.c.val))/q)
        ((D.grid e).point (D.perm w (z,j)) ((t+u)/(l*q)) v)) := by
  intro q k W P Q m sheet
  have hh := torus_horizontal_address k l q a.p i z.val t z.isLt ht a.pos u
  have hvect : πT (⟨(m : ℝ)*(P/Q)+u/Q,(j.val+v)/(D.grid e).s.val⟩ : V) =
      πT (shift ((sheet : ℝ)/a.q) ((D.grid e).point (z,j) ((t+u)/(l*q)) v)) := by
    apply Prod.ext
    · have hw : (D.grid e).width = (k : ℝ)*q := rfl
      show (((m : ℝ)*((P : ℝ)/Q)+u/Q : ℝ) : AddCircle (1 : ℝ)) =
        (((((z.val : ℝ)+(t+u)/(l*q))/(D.grid e).width)+((sheet : ℝ)/a.q) : ℝ) :
          AddCircle (1 : ℝ))
      rw [hw]
      rw [add_comm (((z.val : ℝ)+(t+u)/(l*q))/((k : ℝ)*q))]
      change (((m : ℝ)*((P : ℝ)/Q)+u/Q : ℝ) : AddCircle (1 : ℝ)) =
        ((((sheet : ℝ)/a.q+((z.val : ℝ)+(t+u)/W)/((k : ℝ)*q)) : ℝ) : AddCircle (1 : ℝ)) at hh
      rw [show (W : ℝ) = (l : ℝ)*q by simp [W, Nat.cast_mul]] at hh
      exact hh
    · simp [πT,shift,Grid.point,Grid.pt]
  rw [hvect]
  exact hImp.2 sheet (z,j) ((t+u)/(l*q)) v hu hv
#print axioms step_core_at_address
#print axioms torus_horizontal_address
end ToralAbC.Nested.DualGauge.Native

