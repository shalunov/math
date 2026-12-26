import IU862NativeClopenCuts
import J821Budget

/-! Ordered semiring arithmetic on the actual finite ordinals of an
arbitrary IU823FO membership model, not on the external standard Nat. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU862.Native.Arithmetic
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4300000
set_option maxRecDepth 5500

def times (a b : N M) : N M := iter 0 (fun _ x => plus x a) b

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus

theorem numTimes {Γ : Type u} {A : Ctx M Γ} {a b : Γ → N M}
    (da : Num A a) (db : Num A b) : Num A (fun t => a t *ₘ b t) :=
  Num.iter (s:=fun t _ x => plus x (a t)) (Num.const 0) db
    ((Num.norm (V.last _)).add da.up.up)

theorem step_times (a : N M) : Step (fun _ x => x +ₘ a) :=
  fun _ dx => dx.add (Num.const a)

@[simp] theorem mul_zero (a : N M) : a *ₘ 0 = 0 := iter_zero _ (step_times a)

theorem mul_succ (a b : N M) : a *ₘ S b = a *ₘ b +ₘ a := iter_succ _ (step_times a) b

@[simp] theorem zero_mul (a : N M) : 0 *ₘ a = 0 := by
  apply D.ind (r:=fun i => 0 *ₘ i = 0) _ (mul_zero _) _ a
  · exact (numTimes (Num.const 0) (Num.norm (V.root M))).eq (Num.const 0)
  · intro i h
    rw [mul_succ,h,p0]

@[simp] theorem mul_one (a : N M) : a *ₘ 1 = a := by
  change a *ₘ S 0 = a
  rw [mul_succ,mul_zero,zp]

theorem add_assoc (a b c : N M) : a +ₘ b +ₘ c = a +ₘ (b +ₘ c) := IU821FO.add_assoc a b c

theorem add_left_comm (a b c : N M) : a +ₘ (b +ₘ c) = b +ₘ (a +ₘ c) := by
  rw [← add_assoc,comm a b,add_assoc]

theorem succ_mul (a b : N M) : S a *ₘ b = a *ₘ b +ₘ b := by
  apply D.ind (r:=fun i => S a *ₘ i = a *ₘ i +ₘ i) _ _ _ b
  · let j := Num.norm (V.root M)
    exact (numTimes (Num.const (S a)) j).eq ((numTimes (Num.const a) j).add j)
  · simp
  · intro i h
    rw [mul_succ,h,mul_succ,ps,ps]
    simp only [add_left_comm,comm]

theorem mul_comm (a b : N M) : a *ₘ b = b *ₘ a := by
  apply D.ind (r:=fun i => a *ₘ i = i *ₘ a) _ _ _ b
  · let j := Num.norm (V.root M)
    exact (numTimes (Num.const a) j).eq (numTimes j (Num.const a))
  · simp
  · intro i h
    rw [mul_succ,succ_mul,h]

@[simp] theorem one_mul (a : N M) : 1 *ₘ a = a := (mul_comm _ _).trans (mul_one _)

theorem mul_add (a b c : N M) : a *ₘ (b +ₘ c) = a *ₘ b +ₘ a *ₘ c := by
  apply D.ind (r:=fun i => a *ₘ (b +ₘ i) = a *ₘ b +ₘ a *ₘ i) _ _ _ c
  · let j := Num.norm (V.root M)
    exact (numTimes (Num.const a) ((Num.const b).add j)).eq
      ((Num.const _).add (numTimes (Num.const a) j))
  · simp
  · intro i h
    rw [ps,mul_succ,h,mul_succ,add_assoc]

theorem add_mul (a b c : N M) : (a +ₘ b) *ₘ c = a *ₘ c +ₘ b *ₘ c := by
  rw [mul_comm _ c,mul_add,mul_comm c a,mul_comm c b]

theorem mul_assoc (a b c : N M) : a *ₘ b *ₘ c = a *ₘ (b *ₘ c) := by
  apply D.ind (r:=fun i => a *ₘ b *ₘ i = a *ₘ (b *ₘ i)) _ _ _ c
  · let j := Num.norm (V.root M)
    exact (numTimes (Num.const (a *ₘ b)) j).eq (numTimes (Num.const a) (numTimes (Num.const b) j))
  · simp
  · intro i h
    rw [mul_succ,h,mul_succ,mul_add]

theorem mul_left_comm (a b c : N M) : a *ₘ (b *ₘ c) = b *ₘ (a *ₘ c) := by
  rw [← mul_assoc,mul_comm a b,mul_assoc]

theorem add_strict_left (a : N M) {b c : N M} (h : b < c) : b +ₘ a < c +ₘ a := by
  rw [comm b a,comm c a]
  exact strictR a h

theorem mul_strict_of_pos_left {a b c : N M} (ha : 0 < a) (h : b < c) : a *ₘ b < a *ₘ c := by
  apply D.ind (r:=fun i => b < i → a *ₘ b < a *ₘ i) _ (fun x => (lt0 _ x).elim) _ c h
  · let j := Num.norm (V.root M)
    exact ((Num.const b).lt j).imp ((Num.const (a *ₘ b)).lt (numTimes (Num.const a) j))
  · intro i ih e
    have up : a *ₘ i < a *ₘ S i := by
      rw [mul_succ]
      simpa only [p0] using strictR (a *ₘ i) ha
    rcases ltS.mp e with rfl|lt
    · exact up
    · exact IU823FO.trans (ih lt) up

theorem mul_strict_of_pos_right {a b c : N M} (hc : 0 < c) (h : a < b) : a *ₘ c < b *ₘ c := by
  rw [mul_comm a c,mul_comm b c]
  exact mul_strict_of_pos_left hc h

theorem mul_pos {a b : N M} (ha : 0 < a) (hb : 0 < b) : 0 < a *ₘ b := by
  simpa only [mul_zero] using mul_strict_of_pos_left ha hb

theorem mul_lt_cancel_left {a b c : N M} (ha : 0 < a) : a *ₘ b < a *ₘ c ↔ b < c := by
  constructor
  · intro h
    apply (split_lt b c).resolve_right
    rintro (e|e)
    · exact ir _ (e ▸ h)
    · exact ir _ (IU823FO.trans (mul_strict_of_pos_left ha e) h)
  · exact mul_strict_of_pos_left ha

theorem mul_lt_cancel_right {a b c : N M} (hc : 0 < c) : a *ₘ c < b *ₘ c ↔ a < b := by
  rw [mul_comm a c,mul_comm b c]
  exact mul_lt_cancel_left hc

theorem mul_eq_cancel_right {a b c : N M} (hc : 0 < c) (h : a *ₘ c = b *ₘ c) : a = b := by
  rcases total a b with (e|l)|r
  · exact e
  · exact (ne_of_lt (mul_strict_of_pos_right hc l) h).elim
  · exact (ne_of_lt (mul_strict_of_pos_right hc r) h.symm).elim

theorem add_pos_left {a b : N M} (h : 0 < a) : 0 < a +ₘ b := tll h (leP _ _)

theorem add_pos_right {a b : N M} (h : 0 < b) : 0 < a +ₘ b := tll h (leQ _ _)

end IU862.Native.Arithmetic
end
