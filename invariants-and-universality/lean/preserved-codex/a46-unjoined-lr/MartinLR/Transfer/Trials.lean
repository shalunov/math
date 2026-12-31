import MartinLR.Transfer.Histories

/-! Conditional successes and decay of the trial moment. The sample
space and all trials are internal. The input is the count process on
these outcomes, with lower success estimates on the current-count strata. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting
namespace Trials
variable {j k n d m a b : N M} {C : N M → Fn M} {f g : Fn M}

def credit (k i : N M) := pow (cut k i)
def step (C : N M → Fn M) (j i : N M) := C j i < C (S j) i
def price (C : N M → Fn M) (k j i : N M) := credit k (C j i)
def totalAt (C : N M → Fn M) (n k j : N M) := accum (price C k j) n

theorem credit_in (k : N M) : Inside (credit k) :=
  graph_exists (stretchD (Num.const _) ((Num.const _).cut (Num.norm (V.root M))))
theorem stepD (u : Block.Table C) (j) : LocalPred M (step C j) :=
  fun i => (u (Num.const _) i).lt (u (Num.const _) i)
theorem price_table (u : Block.Table C) (k) : Block.Table (price C k) :=
  fun j i => (FnV.fixed (credit_in k)).call (u j i)

theorem sum_in (u : Inside f) (v : Inside g) : Inside (fun i => f i + g i) :=
  RR.Internal.Listing.Lottery.inside_add u v

theorem lower (v : a ≤ b) (z : b ≤ k) : credit k b ≤ credit k a := by
  unfold credit
  rw [cut_path v z]
  exact RR.Internal.Radius.pow_mono (leQ _ _)
theorem half (v : a < b) (z : b ≤ k) : credit k b + credit k b ≤ credit k a := by
  have w := lower (Sle.mpr v) z
  have e : cut k a = S (cut k (S a)) := by
    apply cancel (a:=a)
    rw [cut_eq (ll (le_of_lt v) z),ps,←sp,cut_eq (ll (Sle.mpr v) z)]
  unfold credit at *
  rw [e,show pow (S (cut k (S a)))=plus (pow (cut k (S a))) (pow (cut k (S a))) from stretch_s _ _]
  exact sum_mono w w

theorem one_step (u : Block.Table C) (incr : ∀ i, i < n → C j i ≤ C (S j) i)
    (cap : ∀ i, i < n → C (S j) i ≤ k)
    (chance : ∀ r, tally (fun i => C j i=r) n ≤
      d*tally (fun i => C j i=r ∧ step C j i) n) :
    (2*d)*totalAt C n k (S j) + totalAt C n k j ≤ (2*d)*totalAt C n k j := by
  let Z := price C k
  let W := reward (C j) (credit k) (step C j)
  have z : Block.Table Z := price_table u k
  have w : Inside W := reward_in (u.row _) (credit_in k) (stepD u j)
  have p : accum (Z j) n ≤ d*accum W n :=
    conditional (h:=C j) (f:=credit k) (u.row j) (credit_in k) (stepD u j) chance
  have l : accum (fun i => Z (S j) i + Z (S j) i + W i) n ≤
      accum (fun i => Z j i + Z j i) n := by
    apply sum_sub (sum_in (sum_in (z.row _) (z.row _)) w) (sum_in (z.row _) (z.row _))
    intro i h
    by_cases g : step C j i
    · have v : W i = Z j i := ite_eq_left g
      rw [v]
      exact monoL _ (half g (cap i h))
    have v : W i = 0 := ite_eq_right g
    rw [v,←plus_eq,p0]
    exact sum_mono (lower (incr i h) (cap i h)) (lower (incr i h) (cap i h))
  rw [Block.plus_sum (sum_in (z.row _) (z.row _)) w,
    Block.plus_sum (z.row _) (z.row _),Block.plus_sum (z.row _) (z.row _)] at l
  have e (x : N M) : (2*d)*x = d*(x+x) := by grind
  unfold totalAt
  rw [e,e]
  apply ll (monoR _ p)
  change d * (accum (Z (S j)) n + accum (Z (S j)) n) + d * accum W n ≤ _
  rw [←mul_eq,←mul_eq,←plus_eq,←times_add]
  exact monotone _ l

/-- Cylinder counts suffice for successive conditioning. Every time
step may have its own partition of the outcome space. -/
theorem stratified {H : Fn M} (u : Inside H) (v : Inside f) (p : LocalPred M (step C j))
    (read : ∀ i, i < n → C j i = f (H i))
    (chance : ∀ r, tally (fun i => H i=r) n ≤ d*tally (fun i => H i=r ∧ step C j i) n)
    (c : Block.Table C) (r : N M) :
    tally (fun i => C j i=r) n ≤ d*tally (fun i => C j i=r ∧ step C j i) n := by
  let k := fun a => if f a=r then (1:N M) else 0
  have w : Inside k := graph_exists (Num.cond
    (((FnV.fixed v).call (Num.norm (V.root M))).eq (Num.const _)) (Num.const _) (Num.const _))
  have e := conditional u w p chance
  let Z := fun i => C j i = r
  have z : LocalPred M Z := fun i => (c (Num.const _) i).eq (Num.const _)
  let ZZ := fun i => Z i ∧ step C j i
  have y : LocalPred M ZZ := fun i => (z i).and (p i)
  have lhs : tally Z n = accum (fun i => k (H i)) n := by
    rw [←RR.Internal.Listing.Lottery.Shift.Energy.tally_eq Z]
    apply RR.Internal.Listing.Lottery.sigma_eq (b:=fun i => k (H i)) (graph_exists
      (Num.cond (z (Num.norm (V.root M))) (Num.const _) (Num.const _)))
      (graph_exists ((FnV.fixed w).call ((FnV.fixed u).call (Num.norm (V.root M)))))
    intro i h
    simp only [k,Z,read _ h]
  have rhs : tally ZZ n = accum (reward H k (step C j)) n := by
    rw [←RR.Internal.Listing.Lottery.Shift.Energy.tally_eq ZZ]
    have flag {P : N M → Prop} (g : LocalPred M P) : Inside (fun i => if P i then 1 else 0) :=
      graph_exists (Num.cond (g (Num.norm (V.root M))) (Num.const _) (Num.const _))
    apply RR.Internal.Listing.Lottery.sigma_eq (flag (P:=ZZ) y) (reward_in u w p)
    intro i h
    by_cases g : step C j i <;> simp only [k,ZZ,Z,read _ h,reward,g,and_true,and_false,ite_true,ite_false]
  exact ll (.inl lhs) (ll e (.inl (congrArg (fun t => d*t) rhs.symm)))

end Trials
end MartinLR.Transfer

