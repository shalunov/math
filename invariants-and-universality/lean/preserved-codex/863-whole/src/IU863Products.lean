import IU863Excess
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def times (a b : N M) := iter 0 (fun _ z => plus z a) b
theorem timesD (h : Num A i) (v : Num A j) : Num A (fun t => times (i t) (j t)) :=
  Num.iter (s:=fun t _ z => plus z (i t)) (Num.const _) v (by fd)
theorem tm0 (a : N M) : times a 0 = 0 :=
  iter_zero _ (s:=fun _ z => plus z a) (fun _ t => t.add (Num.const _))
theorem tms (a b : N M) : times a (S b) = plus (times a b) a :=
  iter_succ _ (s:=fun _ z => plus z a) (fun _ t => t.add (Num.const _)) _

theorem tmz (a : N M) : times 0 a = 0 := by
  apply D.ind (r:=fun n => times 0 n = 0) _ (tm0 _) _ a
  · repeat' first | with_reducible apply timesD | fo2
  intro i h; rw [tms,p0,h]

theorem tma (a b c : N M) : times a (plus b c) = plus (times a b) (times a c) := by
  apply D.ind (r:=fun n => times a (plus b n) = plus (times a b) (times a n)) _ _ _ c
  · repeat' first | with_reducible apply timesD | fo2
  · rw [p0,tm0,p0]
  intro i h; rw [ps,tms,h,tms a i,add_assoc]

theorem tml (a b : N M) : times (S a) b = plus (times a b) b := by
  apply D.ind (r:=fun n => times (S a) n = plus (times a n) n) _ _ _ b
  · repeat' first | with_reducible apply timesD | fo2
  · rw [tm0,tm0,p0]
  intro i h
  rw [tms,tms,h,ps,ps,add_assoc,comm i a,add_assoc]

theorem tmc (a b : N M) : times a b = times b a := by
  apply D.ind (r:=fun n => times a n = times n a) _ _ _ b
  · repeat' first | with_reducible apply timesD | fo2
  · rw [tmz,tm0]
  intro n e; rw [tms,tml,e]

theorem tm_assoc (a b c : N M) : times (times a b) c = times a (times b c) := by
  apply D.ind (r:=fun n => times (times a b) n = times a (times b n)) _ _ _ c
  · repeat' first | with_reducible apply timesD | fo2
  · rw [tm0,tm0,tm0]
  intro n e; rw [tms,e,tms b,tma]

theorem tm_lt {a b c : N M} (d : a < b) (v : 0 < c) : times c a < times c b := by
  obtain ⟨k,rfl⟩ := apart (Sle.mpr d)
  rw [tma,tms]
  exact tll (by simpa only [p0] using strictR (times c a) v) (leP _ _)

def numeral (M : Model.{u}) : Nat → N M
  | 0 => 0
  | n+1 => S (numeral M n)

def powers (x : N M) : Nat → N M
  | 0 => 1
  | n+1 => times (powers x n) x

scoped instance natRing : Lean.Grind.CommSemiring (N M) where
  add := plus
  mul := times
  natCast := ⟨numeral M⟩
  ofNat := fun n => ⟨numeral M n⟩
  nsmul := ⟨fun n a => times (numeral M n) a⟩
  npow := ⟨powers⟩
  add_zero := p0
  add_comm := comm
  add_assoc := IU821FO.add_assoc
  mul_assoc := tm_assoc
  mul_one a := by change times a (S 0) = a; rw [tms,tm0,zp]
  one_mul a := by change times (S 0) a = a; rw [tml,tmz,zp]
  mul_zero := tm0
  right_distrib a b c := by
    change times (plus a b) c = plus (times a c) (times b c)
    rw [tmc,tma,tmc c a,tmc c b]
  left_distrib := tma
  zero_mul := tmz
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ a := by
    change S (numeral M a) = plus (numeral M a) (S 0)
    rw [ps,p0]
  mul_comm := tmc

scoped instance natCancel : Lean.Grind.AddRightCancel (N M) where
  add_right_cancel a b c h := by
    change plus a c = plus b c at h
    rw [comm a,comm b] at h
    exact cancel h

scoped instance natOrder : Std.IsLinearOrder (N M) where
  le_refl := IU823FO.refl
  le_trans _ _ _ := ll
  le_antisymm _ _ := anti
  le_total a b := (total a b).imp_right IU823FO.le_of_lt

scoped instance natLaw : Std.LawfulOrderLT (N M) where
  lt_iff _ _ := ⟨fun h => ⟨.inr h,fun t => nlt t h⟩,fun h => (split_lt _ _).resolve_right h.2⟩

scoped instance natOrdRing : Lean.Grind.OrderedRing (N M) where
  zero_lt_one := next _
  add_le_left_iff := by
    intro a b c
    change a ≤ b ↔ plus a c ≤ plus b c
    rw [comm a,comm b]
    exact ⟨monoR _,drop_add⟩
  mul_lt_mul_of_pos_left := tm_lt
  mul_lt_mul_of_pos_right := by
    intro a b c h t
    change times a c < times b c
    rw [tmc a,tmc b]; exact tm_lt h t

scoped instance natApart : Lean.Grind.ExistsAddOfLT (N M) where
  exists_add_of_le := by
    intro a b h
    obtain ⟨k,e⟩ := apart (Sle.mpr h)
    exact ⟨S k,ltS.mpr (zle _),by change b = plus a (S k); rwa [ps,← sp]⟩
end IU863.Labels.Walsh
end
