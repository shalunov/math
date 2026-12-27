import IUExpansion

/-! Exact reversal of the mixed-radix word and independence of distinct
ranks even when the two patterns are read in opposite directions. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Symbolic
namespace Feldman
variable {s M T m n : ℕ}

def order (b : Bool) : Perm (Fin n) := if b then Fin.revPerm else Equiv.refl _

theorem rev_pair (x : Fin m) (y : Fin n) :
    (finProdFinEquiv (x,y)).rev = finProdFinEquiv (x.rev,y.rev) := by
  apply Fin.ext
  simp only [Fin.val_rev,finProdFinEquiv_apply_val]
  have hx := x.isLt
  have hy := y.isLt
  have h : n*(m-(x.val+1))+n*(x.val+1) = m*n := by
    rw [← mul_add,Nat.sub_add_cancel hx,mul_comm]
  rw [mul_add n x.val 1, mul_one] at h
  omega

theorem order_pair (b : Bool) (x : Fin m) (y : Fin n) :
    order b (finProdFinEquiv (x,y)) = finProdFinEquiv (order b x,order b y) := by
  cases b
  · rfl
  · exact rev_pair x y

theorem reverse_digit (i : Fin (m*n)) :
    i.rev.val / n = m - (i.val / n + 1) ∧ i.rev.val % n = n - (i.val % n + 1) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [rev_pair]
  have hn : 0 < n := Nat.zero_lt_of_lt y.isLt
  simp only [finProdFinEquiv_apply_val,Nat.add_mul_div_left _ _ hn,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y.isLt,Nat.mod_eq_of_lt y.rev.isLt,
    Nat.div_eq_of_lt y.isLt,Nat.div_eq_of_lt y.rev.isLt,zero_add]
  exact ⟨rfl,rfl⟩

theorem rev_pattern (r : Fin M) (i : Fin (span s M T)) :
    pattern r i.rev = (pattern r i).rev := by
  let u := s^(digits M - (2*(r.val+1)+1))
  let R := run s T r.val
  have he : span s M T = u*s*R := by
    unfold span u R run
    rw [show s^(digits M - (2*(r.val+1)+1))*s*(T*s^(2*(r.val+1))) =
        s^((digits M - (2*(r.val+1)+1))+(2*(r.val+1)+1))*T by
          rw [pow_add, pow_succ]; ring]
    rw [Nat.sub_add_cancel (by unfold digits;omega)]
  have h := (reverse_digit (m := u*s) (n := R) (i.cast he)).1
  let j : Fin (u*s) := (i.cast he).divNat
  have h' := (reverse_digit (m := u) (n := s) j).2
  apply Fin.ext
  rw [Fin.val_rev,formula,formula]
  change (i.rev.val / R) % s = s - (i.val / R % s + 1)
  rw [← Fin.cast_rev] at h
  change i.rev.val / R = u*s - (i.val / R + 1) at h
  rw [h]
  exact h'

theorem order_pattern (r : Fin M) (b : Bool) (i : Fin (span s M T)) :
    pattern r (order b i) = order b (pattern r i) := by
  cases b
  · rfl
  · exact rev_pattern r i

theorem surj_of_flat {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {f : X → Y} (hx : 0 < Fintype.card X) (hf : Flat f) : Surjective f := by
  intro y
  have hy : 0 < Fintype.card {x // f x = y} :=
    Nat.pos_of_mul_pos_right (by rw [hf];exact hx)
  obtain ⟨x,h⟩ := Fintype.card_pos_iff.mp hy
  exact ⟨x,h⟩

theorem distinguish (hs : 2 ≤ s) (ht : 0 < T) {r t : Fin M} (b c : Bool)
    (h : ∀ i j : Fin (span s M T), pattern r (order b i) = pattern r (order b j) →
      pattern t (order c i) = pattern t (order c j)) : r = t := by
  by_contra hn
  let x : Fin s := ⟨0,by omega⟩
  let y : Fin s := ⟨1,hs⟩
  have hpos : 0 < Fintype.card (Fin (span s M T)) := by
    rw [Fintype.card_fin];exact Nat.mul_pos (pow_pos (by omega) _) ht
  have hg := surj_of_flat hpos (joint (s := s) (T := T) hn)
  obtain ⟨i,hi⟩ := hg (x,x)
  obtain ⟨j,hj⟩ := hg (x,y)
  obtain ⟨hi₁,hi₂⟩ := Prod.mk.inj hi
  obtain ⟨hj₁,hj₂⟩ := Prod.mk.inj hj
  simp_rw [order_pattern,Equiv.apply_eq_iff_eq] at h
  have := hi₂.symm.trans ((h i j (hi₁.trans hj₁.symm)).trans hj₂)
  exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val this)

end Feldman
end ToralAbC.Symbolic
