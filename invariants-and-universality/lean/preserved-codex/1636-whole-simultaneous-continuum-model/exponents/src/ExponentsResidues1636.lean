import ExponentsLaws1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}

def Modulo (p x y : V.N) := ∃ i j : V.N, x + i*p = y + j*p

namespace Modulo
variable {x y z p r t : V.N}

theorem refl (x p : V.N) : Modulo p x x := ⟨0,0,rfl⟩

theorem symm (h : Modulo p x y) : Modulo p y x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem trans (h : Modulo p x y) (g : Modulo p y z) : Modulo p x z := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨k,l,f⟩ := g
  refine ⟨i+k,l+j,?_⟩
  rw [add_mul,add_mul,←add_assoc,e,←add_assoc,←f,add_right_comm]

theorem shift (h : Modulo p x y) (r : V.N) : Modulo p (x+r) (y+r) := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,by rw [add_right_comm,e,add_right_comm]⟩

theorem scale (h : Modulo p x y) (r : V.N) : Modulo (p*r) (x*r) (y*r) := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,by rw [←mul_assoc,←mul_assoc,←add_mul,e,add_mul]⟩

theorem shrink (h : Modulo (p*r) (x*r) (y*r)) (u : 0 < r) : Modulo p x y := by
  obtain ⟨i,j,e⟩ := h
  rw [←mul_assoc,←mul_assoc,←add_mul,←add_mul] at e
  have a : StrictMono (fun z : V.N => z*r) := fun _ _ h => mul_lt_mul_of_pos_right h u
  exact ⟨i,j,a.injective e⟩

theorem small (h : Modulo p x 0) (l : x < p) : x = 0 := by
  obtain ⟨i,j,e⟩ := h
  rw [zero_add] at e
  have v : j ≤ i := by
    apply le_of_not_gt
    intro t
    have s := mul_le_mul_of_nonneg_right (N.next_le_iff.mpr t) p.nonneg
    rw [N.succM,←e,add_comm x] at s
    exact l.not_ge ((add_le_add_iff_left _).mp s)
  exact le_antisymm ((add_le_add_iff_right (i*p)).mp (by
    rw [zero_add,e]
    exact mul_le_mul_of_nonneg_right v p.nonneg)) x.nonneg

end Modulo

def Cross (x d y e : V.N) := Modulo (d*e) (x*e) (y*d)

namespace Cross
variable {x y z p r t : V.N}
theorem refl (x p : V.N) : Cross x p x p := Modulo.refl _ _
theorem symm (h : Cross x p y r) : Cross y r x p := by
  unfold Cross
  rw [mul_comm r p]
  exact Modulo.symm h
theorem trans (h : Cross x p y r) (g : Cross y r z t) (u : 0 < r) :
    Cross x p z t := by
  apply Modulo.shrink (r:=r) _ u
  have a := Modulo.scale h t
  have b := Modulo.scale g p
  rw [mul_right_comm p r t,mul_right_comm x r t] at a
  rw [show r*t*p = p*t*r by ac_rfl,mul_right_comm y t p,mul_right_comm z r p] at b
  exact a.trans b
theorem exact_value (e : x*r=y*p) : Cross x p y r := by
  unfold Cross
  rw [e]
  exact Modulo.refl _ _
theorem plus (h : Cross x p y r) (z t : V.N) :
    Cross (x*t+z*p) (p*t) (y*t+z*r) (r*t) := by
  have a := (Modulo.scale h (t*t)).shift (z*p*(r*t))
  unfold Cross
  rw [add_mul,add_mul]
  convert a using 1 <;> ac_rfl
end Cross

end Exponents
end Interval
end IU1636.Relative
