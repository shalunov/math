import K852Regular
import IU851Completion
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
open IU851 (times UnitValue Adds)
def prod (a b : N M) := times M a b
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus

theorem productD (p : Num A i) (q : Num A j) : Num A (fun x => i x ⊗ j x) := by
  unfold prod times
  apply Num.iter <;> fd

theorem mul0 (a : N M) : a ⊗ 0 = 0 := iter_zero _ (s:=fun _ k => plus k a)
  (fun _ v => v.add (Num.const _))
theorem mulS (a b : N M) : a ⊗ S b = a ⊗ b ⊞ a := iter_succ _ (s:=fun _ k => plus k a)
  (fun _ v => v.add (Num.const _)) _
theorem zmul (a : N M) : 0 ⊗ a = 0 := IU851.mul_zero M a
theorem mul1 (a : N M) : a ⊗ 1 = a := by rw [show (1:N M) = S 0 from rfl,mulS,mul0,zp]
theorem Smul (a b : N M) : (S a) ⊗ b = a ⊗ b ⊞ b := by
  apply D.ind (r:=fun n => S a ⊗ n = a ⊗ n ⊞ n) _ _ _ b
  · unfold prod times; fx
  · rw [mul0,mul0,p0]
  · intro n h
    rw [mulS,mulS,h,ps,ps,add_assoc,comm n a,←add_assoc]

theorem mulC (a b : N M) : a ⊗ b = b ⊗ a := by
  apply D.ind (r:=fun n => a ⊗ n = n ⊗ a) _ _ _ b
  · unfold prod times; fx
  · rw [mul0,zmul]
  · intro n h; rw [mulS,Smul,h]

theorem oneMul (a : N M) : 1 ⊗ a = a := by rw [mulC,mul1]
theorem mulP (a b c : N M) : a ⊗ (b ⊞ c) = a ⊗ b ⊞ a ⊗ c := by
  apply D.ind (r:=fun n => a ⊗ (b ⊞ n) = a ⊗ b ⊞ a ⊗ n) _ _ _ c
  · unfold prod times; fx
  · rw [p0,mul0,p0]
  · intro n h; rw [ps,mulS,mulS,h,add_assoc]
theorem Pmul (a b c : N M) : (a ⊞ b) ⊗ c = a ⊗ c ⊞ b ⊗ c := by
  rw [mulC,mulP,mulC c a,mulC c b]
theorem mulA (a b c : N M) : a ⊗ b ⊗ c = a ⊗ (b ⊗ c) := by
  apply D.ind (r:=fun n => a ⊗ b ⊗ n = a ⊗ (b ⊗ n)) _ _ _ c
  · unfold prod times; fx
  · rw [mul0,mul0,mul0]
  · intro n h; rw [mulS,mulS,mulP,h]
theorem mulSwap (a b c : N M) : a ⊗ b ⊗ c = a ⊗ c ⊗ b := by
  rw [mulA,mulC b c,←mulA]

variable {a b c d : N M}
theorem nzPos (p : a ≠ 0) : 0 < a := (zle _).resolve_left (Ne.symm p)
theorem mulLe (u : a ≤ b) (c : N M) : a ⊗ c ≤ b ⊗ c := by
  obtain ⟨x,rfl⟩ := apart u
  rw [Pmul]; exact leP _ _
theorem mulLt (u : a < b) (p : 0 < c) : a ⊗ c < b ⊗ c := by
  have h := mulLe (Sle.mpr u) c
  rw [Smul] at h
  apply tll _ h
  simpa only [p0] using strictR (a ⊗ c) p
theorem mulDrop (u : a ⊗ c < b ⊗ c) : a < b :=
  (split_lt _ _).resolve_right fun e => nlt (mulLe e c) u
theorem mulPos (p : 0 < a) (q : 0 < b) : 0 < a ⊗ b := by
  simpa only [zmul] using mulLt p q
theorem sumLt (u : a < b) (v : c < d) : a ⊞ c < b ⊞ d :=
  llt (monoL _ (le_of_lt u)) (strictR _ v)
theorem mulPow (a b : N M) : a ⊗ pow b = stretch a b := by
  apply D.ind (r:=fun n => a ⊗ pow n = stretch a n) _ _ _ b
  · unfold prod times pow stretch ev; fx
  · rw [pow,stretch_zero,mul1,stretch_zero]
  · intro n h; unfold pow at *; rw [stretch_s,stretch_s,mulP,h]
theorem pow_grows (a : N M) : a < pow a := by
  apply D.ind (r:=fun n => n < pow n) _ _ _ a
  · unfold pow stretch ev; fx
  · rw [pow,stretch_zero]; exact next _
  · intro n h
    have v : S n ≤ pow n := Sle.mpr h
    unfold pow at *; rw [stretch_s]
    apply llt v
    simpa only [p0,pow] using strictR (pow n) (pow_pos n)
end IU852FO
