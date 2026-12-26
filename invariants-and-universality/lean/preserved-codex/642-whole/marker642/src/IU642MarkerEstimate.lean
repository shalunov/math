import IU642MarkerChart

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

def Price (m r n : N M) (x y u v : Real M) :=
  let b := band u v m r * S n * costScale n
  let t := if bit x n = bit y n then 0 else fac r * costScale n
  let e := fac r * S n
  b < t + e ∧ t < b + e

theorem estimate_num {f k q a b c u t : N M} (pf : 0 < f) (pk : 0 < k)
    (upper : b ≤ a + u + c) (lower : u ≤ a + b + c)
    (left : a * (q*4) ≤ f) (right : c * (q*4) ≤ f)
    (lo' : t ≤ u * k) (hi' : u * k * (q*4) ≤ t * (q*4) + f*k) :
    b*k*q < t*q + f*k ∧ t*q < b*k*q + f*k := by
  have p4 : (0:N M) < 4 := by
    have o : (0:N M) < 2 := by rw [twoDef,addOne]; exact sPos _
    rw [show (4:N M) = 2+2 by ring]; exact add_pos o o
  have e := mul_pos pf pk
  constructor
  · apply (mul_lt_mul_iff_left₀ p4).mp
    calc
      _ ≤ (a+u+c)*k*q*4 := mulMono (mulMono (mulMono upper _) _) _
      _ = a*(q*4)*k + (u*k*(q*4)) + c*(q*4)*k := by ring
      _ ≤ f*k + (t*(q*4)+f*k) + f*k := add_le_add (add_le_add (mulMono left _) hi') (mulMono right _)
      _ < f*k + (t*(q*4)+f*k) + f*k + f*k := lt_add_of_pos_right _ e
      _ = _ := by ring
  apply (mul_lt_mul_iff_left₀ p4).mp
  calc
    _ ≤ (a+b+c)*k*q*4 := mulMono (mulMono (ll lo' (mulMono lower _)) _) _
    _ = a*(q*4)*k + (b*k*(q*4)) + c*(q*4)*k := by ring
    _ ≤ f*k + (b*k*(q*4)) + f*k := add_le_add (add_le_add (mulMono left _) (refl _)) (mulMono right _)
    _ < f*k + (b*k*(q*4)) + f*k + (f*k+f*k) :=
      lt_add_of_pos_right _ (add_pos e e)
    _ = _ := by ring

theorem price_of_center {m r n : N M} {x y u v a b : Real M}
    (mr : m ≤ r) (hu : Tail u a (precision n) m) (hv : Tail v b (precision n) m)
    (d : if bit x n = bit y n then a = b else
      fac r ≤ band a b m r * S n ∧
      band a b m r * S n * precision n ≤ fac r * precision n + fac r * S n) :
    Price m r n x y u v := by
  have p : band u v m r ≤ band u a m r + band a b m r + band v b m r := by
    rw [bandFlip v b mr,add_assoc]
    exact ll (bandTri _ a _ mr) (monoR _ (bandTri _ b _ mr))
  have t : band a b m r ≤ band u a m r + band u v m r + band v b m r := by
    rw [bandFlip u a mr,add_assoc]
    exact ll (bandTri _ u _ mr) (monoR _ (bandTri _ v _ mr))
  unfold Price
  dsimp only
  by_cases h : bit x n = bit y n
  · rw [ite_eq_left h] at d ⊢
    have k := bandZero a b mr (fun _ _ _ => by rw [d])
    have e := estimate_num (t:=0) (k:=S n) (q:=costScale n) (facPos _) (sPos _)
      p t (hu r mr) (hv r mr) (zle _) (by rw [k,zero_mul,zero_mul]; exact zle _)
    rwa [zero_mul] at e
  rw [ite_eq_right h] at d ⊢
  exact estimate_num (facPos _) (sPos _) p t (hu r mr) (hv r mr) d.1 d.2

theorem price_def {r : Γ → N M} {x y a b : Γ → Real M}
    (p : Num A i) (q : Num A r) (l : Num A j)
    (dx : RV A x) (dy : RV A y) (da : RV A a) (db : RV A b) :
    D A (fun z => Price (i z) (r z) (j z) (x z) (y z) (a z) (b z)) := by
  have c := dprod (dprod (dband da db p q) l.s) (dscale l)
  have t := Num.cond ((dx.bit.call l).eq (dy.bit.call l)) (Num.const 0)
    (dprod (dfac q) (dscale l))
  have e := dprod (dfac q) l.s
  exact (c.lt (dplus t e)).and (t.lt (dplus c e))

theorem numLater {x y : Real M} {l r k : N M} (h : l ≤ r) (u : fac l < num x y l * k) :
    fac r ≤ num x y r * k := by
  apply (mul_le_mul_iff_left₀ (facPos l)).mp
  rw [mul_right_comm (num _ _ r),bandSplit _ _ h,mul_comm (fac r)]
  apply ll (mulMono (le_of_lt u) _)
  rw [mulDef,mul_right_comm (num _ _ l)]
  exact mulMono (leP _ _) _
end IU823FO.CM642
