import IU642Restriction
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

/-- Algebra on the model's own naturals. Induction is on membership formulas. -/
theorem mulFlip (a b : N M) : mul a b = mul b a := by
  have o (x : N M) : mul 1 x = x := by
    apply D.ind (r:=fun x => mul 1 x = x) _ (mul0 _) _ x
    · repeat' first | with_reducible apply dmul | fo7
    intro t ih
    rw [mulS,ih,show (1 : N M) = S 0 from rfl,ps,p0]
  apply D.ind (r:=fun i => mul a i = mul i a) _ _ _ b
  · repeat' first | with_reducible apply dmul | fo7
  · rw [mul0,zeroMul]
  intro i h
  have q : plus i 1 = S i := by rw [show (1 : N M) = S 0 from rfl,ps,p0]
  rw [mulS,h,← q,distribute,o]

theorem mulAssoc (a b c : N M) : mul (mul a b) c = mul a (mul b c) := by
  apply D.ind (r:=fun i => mul (mul a b) i = mul a (mul b i)) _ _ _ c
  · repeat' first | with_reducible apply dmul | fo7
  · rw [mul0,mul0,mul0]
  intro i h
  rw [mulS,h,mulS,mulFlip a (plus _ _),distribute,mulFlip (mul b i) a,mulFlip b a]

theorem mulStrict {a b c : N M} (u : 0 < a) (h : b < c) : mul a b < mul a c := by
  have t := mulMono (Sle.mpr h) a
  rw [mulFlip _ a,mulFlip c a,mulS] at t
  exact tll (by simpa using strictR (mul a b) u) t

scoped instance modelAdd (M : Model.{u}) : Add (N M) := ⟨plus⟩
scoped instance modelMul (M : Model.{u}) : Mul (N M) := ⟨mul⟩

scoped instance modelSemiring (M : Model.{u}) : CommSemiring (N M) where
  add_assoc := assoc
  add_comm := comm
  zero_add := zp
  add_zero := p0
  mul_assoc := mulAssoc
  mul_comm := mulFlip
  zero_mul := zeroMul
  mul_zero := mul0
  right_distrib := distribute
  left_distrib a b c := by
    change mul a (plus b c) = plus (mul a b) (mul a c)
    rw [mulFlip,distribute,mulFlip b a,mulFlip c a]
  mul_one a := by change mul a (S 0) = a; rw [mulS,mul0,zp]
  one_mul a := by change mul (S 0) a = a; rw [mulFlip,mulS,mul0,zp]
  nsmul := nsmulRec

scoped instance modelOrder (M : Model.{u}) : LinearOrder (N M) where
  le_refl := refl
  le_trans _ _ _ := ll
  le_antisymm _ _ := anti
  lt_iff_le_not_ge a b := by
    refine ⟨fun h => ⟨.inr h,fun t => nlt t h⟩,fun ⟨h,t⟩ => ?_⟩
    exact h.resolve_left (fun eq => t (.inl eq.symm))
  le_total a b := (total a b).imp_right Or.inr
  toDecidableLE := fun _ _ => Classical.propDecidable _
  toDecidableEq := fun _ _ => Classical.propDecidable _
  toDecidableLT := fun _ _ => Classical.propDecidable _

scoped instance modelOrdered (M : Model.{u}) : IsStrictOrderedRing (N M) where
  zero_le_one := zle _
  exists_pair_ne := ⟨1,0,nz⟩
  add_le_add_left a b h c := monoL c h
  add_le_add_right a b h c := monoR c h
  le_of_add_le_add_left a b c h := (total b c).resolve_right (fun g => nlt h (strictR a g))
  mul_lt_mul_of_pos_left := fun {_} h {_ _} k => mulStrict h k
  mul_lt_mul_of_pos_right := fun {c} h {a b} k => by
    change mul a c < mul b c
    rw [mulFlip a c,mulFlip b c]
    exact mulStrict h k

theorem plusDef (a b : N M) : plus a b = a+b := rfl
theorem mulDef (a b : N M) : mul a b = a*b := rfl
theorem addOne (a : N M) : a+1 = S a := by
  change plus a (S 0) = _
  rw [ps,p0]
theorem twoDef : (2 : N M) = 1+1 := by rw [one_add_one_eq_two]
theorem sPos (a : N M) : 0 < S a := ltS.mpr (zle _)
theorem facS (n : N M) : fac (S n) = fac n * S n :=
  iter_succ _ (s:=fun i z => mul z (S i)) (fun h k => dmul k h.s) n
theorem fac0 (M : Model.{u}) : fac (0 : N M) = 1 :=
  iter_zero _ (s:=fun i z => mul z (S i)) (fun h k => dmul k h.s)
theorem facPos (n : N M) : 0 < fac n := by
  apply D.ind (r:=fun i => 0 < fac i) _ _ _ n
  · exact (Num.const _).lt (dfac (Num.norm (V.root _)))
  · rw [fac0]; exact one_pos
  · intro i h; rw [facS]; exact mul_pos h (sPos _)
theorem numStep (a b : Real M) (n : N M) :
    num a b (S n) = num a b n * S n + delta a b n := numS a b n
theorem dplus (a : Num A i) (b : Num A j) : Num A (fun z => i z + j z) := a.add b
theorem dprod (a : Num A i) (b : Num A j) : Num A (fun z => i z * j z) := dmul a b
macro "mdef" : tactic => `(tactic| repeat' first | with_reducible apply dplus | with_reducible apply dprod | with_reducible apply dfac | with_reducible apply dnum | with_reducible apply dband | fo7)
end IU823FO.CM642
