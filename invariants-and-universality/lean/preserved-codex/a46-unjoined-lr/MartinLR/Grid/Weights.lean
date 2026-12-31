import MartinLR.Grid.Collision
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Layout
variable (L : Layout M)
def Hard (q t : N M) (f : Fn M) :=
  (∀ i, i < L.size → f i ≤ q) ∧ 4*(L.size*q) ≤ t*sigma L.size f

def Failed (q t n : N M) (f : Fn M) (w : N M) :=
  L.Hard q t f ∧ Miss (L.Win q t f) n w

theorem failedD {W : Γ → N M} {F : Γ → Fn M} (q t n : N M)
    (u : FnV A F) (w : Num A W) :
    D A (fun a => L.Failed q t n (F a) (W a)) := by
  refine D.and (D.and (D.allN ?_) ?_) (D.allN ?_)
  · exact ((Num.norm (V.last A)).lt (Num.const _)).imp (u.le (Num.const _))
  · exact (Num.const _).le (timesD (Num.const _) (sigmaD (Num.const _) u))
  · let i := Num.norm (V.last A)
    exact (i.lt (Num.const _)).imp (L.winD _ _ u.up (w.up.look i)).neg

theorem failed_bound (u : Inside f) (q0 : 0 < q) (d : 0 < L.depth)
    (h : L.fan*t*t ≤ L.depth) (l : k*t ≤ n) :
    pow k * totalWords L.atoms n (fun w => bit (L.Failed q t n f w)) ≤
      volume L.atoms n := by
  by_cases r : L.Hard q t f
  · have e : L.Failed q t n f = Miss (L.Win q t f) n := by
      funext w
      exact propext ⟨fun g => g.2,fun g => ⟨r,g⟩⟩
    rw [e]
    exact miss_bound (P:=L.Win q t f) (fun i => L.winD _ _ (FnV.fixed u) i)
      (mul_pos d L.positive) (ll (L.density u q0 r.1 r.2 h)
        (mul_lle _ (L.win_count u q t))) l
  have z : (fun w => bit (M:=M) (L.Failed q t n f w)) = fun _ => 0 :=
    funext fun _ => bit_ne (fun b => r b.1)
  rw [z,word_fixed,←mul_eq (volume _ _) 0,times_zero,←mul_eq,times_zero]
  exact zle _

/-- Padding permits different numbers of witnesses at each location.
    A slot encodes a leaf and a prefix. Its trace carries the earlier
    scores determined by this prefix, followed by zeros. -/
structure Book (M : Model.{u}) where
  slots : N M
  weight : N M → Fn M
  trace : N M → Fn M
  wt : Matrix weight
  tr : Matrix trace

variable (B : Book M)

def bill (q t n i j w : N M) :=
  B.weight i j * bit (L.Failed q t n (B.trace (cp i j)) w)
def charge (q t n i w : N M) := sigma B.slots (fun j => L.bill B q t n i j w)
def debt (q t n w : N M) := sigma L.size (fun i => L.charge B q t n i w)
def Loss (q t n w : N M) := 4*(L.size*q) < t * L.debt B q t n w
def Exception (q t n w : N M) := Collision L.Shared n w ∨ L.Loss B q t n w

variable {I J W : Γ → N M}
theorem billD (q t n : N M) (i : Num A I) (j : Num A J) (w : Num A W) :
    Num A (fun z => L.bill B q t n (I z) (J z) (W z)) :=
  timesD (B.wt i j) (bitD (L.failedD q t n
    (F:=fun z => B.trace (cp (I z) (J z)))
    (B.tr (i.cp j).up (Num.norm (V.last _))) w))
theorem chargeD (q t n : N M) (i : Num A I) (w : Num A W) :
    Num A (fun z => L.charge B q t n (I z) (W z)) :=
  sigmaD (F:=fun z j => L.bill B q t n (I z) j (W z)) (Num.const _)
    (L.billD B q t n i.up (Num.norm (V.last _)) w.up)
theorem debtD (q t n : N M) (w : Num A W) :
    Num A (fun z => L.debt B q t n (W z)) :=
  sigmaD (F:=fun z i => L.charge B q t n i (W z)) (Num.const _)
    (L.chargeD B q t n (Num.norm (V.last _)) w.up)
theorem lossD (q t n : N M) : LocalPred M (L.Loss B q t n) :=
  fun w => (Num.const _).lt (timesD (Num.const _) (L.debtD B q t n w))
theorem exceptionD (q t n : N M) : LocalPred M (L.Exception B q t n) :=
  fun w => (collD L.sharedD (Num.const _) w).or (L.lossD B q t n w)

theorem debt_bound (q0 : 0 < q) (d : 0 < L.depth)
    (h : L.fan*t*t ≤ L.depth) (l : k*t ≤ n)
    (cap : ∀ i, i < L.size → sigma B.slots (B.weight i) ≤ x*q) :
    pow k * totalWords L.atoms n (L.debt B q t n) ≤
      L.size * (x*q*volume L.atoms n) := by
  have C : Matrix (L.charge B q t n) := fun i w => L.chargeD B q t n i w
  unfold debt
  rw [←word_swap C,←sum_lmul _ (word_row C _ _)]
  apply sum_cap (fnProd (inside_const _) (word_row C _ _))
  intro i hi
  have R : Matrix (L.bill B q t n i) := fun j w => L.billD B q t n (Num.const _) j w
  unfold charge
  rw [←word_swap R,←sum_lmul _ (word_row R _ _)]
  apply ll _ (mul_rle (cap i hi) _)
  rw [←sum_rmul (Matrix.row (f:=B.weight) B.wt i)]
  apply sigma_mono (fnProd (inside_const _) (word_row R _ _))
    (fnProd (Matrix.row (f:=B.weight) B.wt _) (inside_const _))
  intro j _
  have f' := Matrix.row (f:=B.trace) B.tr (cp i j)
  have u : Inside (fun w => bit (M:=M) (L.Failed q t n (B.trace (cp i j)) w)) :=
    graph_exists (bitD (L.failedD q t n (FnV.fixed f') (Num.norm (V.root M))))
  unfold bill
  rw [word_mul u,show ∀ a b c : N M, a*(b*c) = b*(a*c) from fun _ _ _ => by grind]
  exact mul_lle _ (L.failed_bound f' q0 d h l)

theorem loss_bound (q0 : 0 < q) (d : 0 < L.depth)
    (h : L.fan*t*t ≤ L.depth) (l : k*t ≤ n)
    (cap : ∀ i, i < L.size → sigma B.slots (B.weight i) ≤ x*q) :
    4 * pow k * totalWords L.atoms n (fun w => bit (L.Loss B q t n w)) ≤
      t*x * volume L.atoms n := by
  have a := pos_in (L.lossD B q t n)
  have b : Inside (L.debt B q t n) :=
    graph_exists (L.debtD B q t n (Num.norm (V.root M)))
  have v (w : N M) (_ : Box n L.atoms w) :
      4*(L.size*q)*bit (L.Loss B q t n w) ≤ t*L.debt B q t n w := by
    by_cases r : L.Loss B q t n w
    · rw [bit_eq r,←mul_eq _ 1,times_one]
      exact le_of_lt r
    rw [bit_ne r,←mul_eq _ 0,times_zero]
    exact zle _
  have z := mul_lle (pow k) (word_mono (fnProd (inside_const _) a)
    (fnProd (inside_const _) b) v)
  rw [word_mul a,word_mul b,show ∀ v : N M, pow k * (t*v) = t * (pow k * v) from
    fun _ => by grind] at z
  have c := ll z (mul_lle t (L.debt_bound B q0 d h l cap))
  apply dropR (mul_pos L.positive q0)
  rw [show ∀ v : N M, pow k * (4*(L.size*q)*v) = 4*pow k*v*(L.size*q)
    from fun _ => by grind,show t*(L.size*(x*q*volume L.atoms n)) =
      t*x*volume L.atoms n*(L.size*q) by grind] at c
  exact c
end Layout

end MartinLR.Grid
