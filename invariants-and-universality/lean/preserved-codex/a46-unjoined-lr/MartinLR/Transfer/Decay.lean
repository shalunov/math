import MartinLR.Transfer.Trials

/-! Internal geometric estimate. Dropping by one reciprocal of c at
each step halves the total in c steps. This avoids a real exponential
function in the model. -/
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
variable {m n j k d c i t : N M} {f : Fn M} {C : N M → Fn M}

theorem next_block (a : Inside f) (p : 0<c)
    (s : ∀ j, j < k → c*f (S j)+f j ≤ c*f j)
    (l : i+t ≤ k) : c*f (i+t)+t*f (i+t) ≤ c*f i := by
  apply D.ind (r:=fun t => i+t ≤ k → c*f (i+t)+t*f (i+t) ≤ c*f i) _ _ _ t l
  · let t := Num.norm (V.root M)
    let b := (Num.const i).add t
    let y := (FnV.fixed a).call b
    exact (b.le (Num.const _)).imp (((timesD (Num.const _) y).add
      (timesD t y)).le (Num.const _))
  · intro _
    change plus (times c (f (plus i 0))) (times 0 (f (plus i 0))) ≤ _
    rw [p0,times_comm 0,times_zero,p0]
    exact refl _
  intro t ih v
  have eq : i+S t = S (i+t) := ps _ _
  rw [eq] at v ⊢
  have b := s (i+t) (Sle.mp v)
  have w := ih (le_of_lt (Sle.mp v))
  have e := cancel_pos p (ll (leP _ _) b)
  have z := monotone t e
  have q (x : N M) : S t*x=x+t*x := by rw [succ_add]; grind
  rw [q]
  apply ll _ w
  have g := sum_mono b z
  simp only [plus_eq] at g
  grind

theorem halves (a : Inside f) (p : 0<c)
    (s : ∀ j, j < k → c*f (S j)+f j ≤ c*f j)
    (l : i+c ≤ k) : f (i+c)+f (i+c) ≤ f i := by
  apply cancel_pos p
  rw [←mul_eq,←plus_eq,times_add]
  exact next_block a p s l

theorem geometric (a : Inside f) (p : 0<c)
    (s : ∀ j, j < k → c*f (S j)+f j ≤ c*f j)
    (l : c*t ≤ k) : pow t*f (c*t) ≤ f 0 := by
  apply D.ind (r:=fun t => c*t ≤ k → pow t*f (c*t) ≤ f 0) _ _ _ t l
  · let t := Num.norm (V.root M)
    let b := timesD (Num.const c) t
    exact (b.le (Num.const _)).imp
      ((timesD (stretchD (Num.const _) t) ((FnV.fixed a).call b)).le (Num.const _))
  · intro _
    change times (pow 0) (f (times c 0)) ≤ _
    rw [times_zero,pow,stretch_zero,unit_times]
    exact refl _
  intro j h b
  have e : c*S j = c*j + c := times_s _ _
  rw [e] at b ⊢
  have q := halves a p s b
  have z := h (ll (leP _ _) b)
  have g : pow (S j) = pow j + pow j := stretch_s _ _
  rw [g,show (pow j+pow j)*f (c*j+c)=pow j*(f (c*j+c)+f (c*j+c)) by grind]
  exact ll (monotone _ q) z

def Low (C : N M → Fn M) (k m i : N M) := C k i < m

theorem low_pred (u : Block.Table C) (k m : N M) : LocalPred M (Low C k m) :=
  fun i => (u (Num.const _) i).lt (Num.const _)

theorem tail (u : Block.Table C) (p : 0 < d)
    (init : ∀ i, i<n → C 0 i = 0)
    (incr : ∀ j, j<k → ∀ i, i<n → C j i ≤ C (S j) i)
    (cap : ∀ j, j<k → ∀ i, i<n → C (S j) i ≤ k)
    (chance : ∀ j, j<k → ∀ r, tally (fun i => C j i=r) n ≤
      d*tally (fun i => C j i=r ∧ step C j i) n)
    (len : (2*d)*(4*m) = k) :
    pow (3*m) * tally (Low C k m) n ≤ n := by
  have a : Inside (totalAt C n k) := Block.Table.sums (price_table u k) n
  have df : 0 < (2:N M) := ltS.mpr (zle _)
  have q : 0 < 2*d := RR.Internal.Energy.positive_times df p
  have s := geometric (t:=4*m) a q
    (fun j l => one_step u (incr j l) (cap j l) (chance j l)) (.inl len)
  rw [len] at s
  have first : totalAt C n k 0 = pow k*n := by
    apply RR.Internal.Listing.Lottery.sigma_eq (Block.Table.row (F:=price C k) (price_table u k) 0) (const_in (pow k))
    intro i h
    rw [price,credit,init i h,cut0]
  rw [first] at s
  have lk : m ≤ k := by
    have v := monotone (4*m) (show (1:N M) ≤ 2*d from Sle.mpr q)
    rw [show 4*m*1=4*m by grind,show 4*m*(2*d)=k from (times_comm _ _).trans len] at v
    exact ll (show m ≤ 4*m by rw [show 4*m=m+(m+m+m) by grind]; exact leP _ _) v
  have h := Block.markov (P:=Low C k m) (t:=credit k m) (low_pred u _ _)
    (Block.Table.row (F:=price C k) (price_table u k) k)
    (n:=n) (fun _ _ b => lower (le_of_lt b) lk)
  have eq : pow (4*m)*credit k m = pow k * pow (3*m) := by
    have e (x y : N M) : pow x*pow y=pow (x+y) :=
      (times_pow _ _).trans ((stretch_assoc 1 y x).symm.trans (congrArg pow (comm y x)))
    rw [credit,e,e]
    have z := cut_eq lk
    rw [plus_eq] at z
    exact congrArg pow (by grind)
  apply cancel_pos (pow_pos k)
  apply ll _ s
  apply ll _ (monotone (pow (4*m)) h)
  exact .inl (by rw [show pow k*(pow (3*m)*tally (Low C k m) n)=
      (pow k*pow (3*m))*tally (Low C k m) n by grind,←eq]; grind)

end Trials
end MartinLR.Transfer

