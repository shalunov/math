import IU891BudgetCell
import IU892CutScale
import IU892CoinMarginal

/-! Read back only the arithmetic operations used to add and compare
    rational upper bounds. The two native records need not coincide. -/
open IU823FO IU881 Classical
open IU881.Freeze IU881.Shift
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Borels Probability PositiveAt OuterNull
  Cylinder DisjointIn JoinSet)
open IU821FO (pow pow_pos stretch)
noncomputable section
namespace IU891.Timed.Budget
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400
variable {M : Model.{u}} {X Y O a b c d f g s t r w x y μ : M.obj}
variable {n i j k l m : N M} {z : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {p q : Γ → N M}

open IU892Transfer (times)

local notation "B" => IU892Transfer.native (zf M) (omega M)

abbrev liftNat (i : N M) : N B := ⟨i.v,i.ok⟩

theorem plus_readback (i j : N M) :
    (plus (liftNat i) (liftNat j)).v = (plus i j).v :=
  (IU862.Native.Bridge.add_iff i j).mp
    ((IU862.Native.Bridge.add_iff (liftNat i) (liftNat j)).mpr rfl)

theorem times_readback (i j : N M) :
    (times (liftNat i) (liftNat j)).v = (times i j).v :=
  (IU862.Native.Bridge.mul_iff j i).mp
    ((IU862.Native.Bridge.mul_iff (liftNat j) (liftNat i)).mpr rfl)

theorem zero_readback : (0 : N B).v = (0 : N M).v :=
  empty_eq M (IU892Transfer.zero_empty (zf M) (omega M))

theorem add_cell_bound (h : Probability μ (bits M) M.omega)
    (ha : BorelSet a (bits M) M.omega) (hb : BorelSet b (bits M) M.omega)
    (hd : DisjointIn a b) (hu : JoinSet c a b)
    (pa : ¬ PositiveAt μ a j.v n.v) (pb : ¬ PositiveAt μ b (1 : N M).v n.v) :
    ¬ PositiveAt μ c (S j).v n.v := by
  have v := IU892Transfer.sum_bound (zf M) (omega M) h ha hb hd hu
    (liftNat j) (liftNat 1) (liftNat n) pa pb
  have e : plus j 1 = S j := by change plus j (S 0) = _; rw [ps,p0]
  rw [plus_readback,e] at v
  exact v

theorem pos_order (h : Probability μ (bits M) M.omega)
    (hj : 0 < j) (e : times i l ≤ times k j) :
    PositiveAt μ a k.v l.v → PositiveAt μ a i.v j.v := by
  apply IU892Transfer.pos_le (zf M) (omega M) h
    (i:=liftNat i) (j:=liftNat j) (k:=liftNat k) (l:=liftNat l)
  · change M.mem (0 : N B).v j.v
    rw [zero_readback]
    exact hj
  · rcases e with t|t
    · exact .inl (N.ext ((times_readback i l).trans
        ((congrArg N.v t).trans (times_readback k j).symm)))
    · apply Or.inr
      change M.mem (times (liftNat i) (liftNat l)).v (times (liftNat k) (liftNat j)).v
      rw [times_readback,times_readback]
      exact t

theorem dyadic (h : Probability μ (bits M) M.omega) (e : j ≤ pow m)
    (c : ¬ PositiveAt μ a j.v (pow (plus k m)).v) :
    ¬ PositiveAt μ a (1 : N M).v (pow k).v := by
  apply mt (pos_order h (pow_pos _) ?_) c
  rw [IU892Transfer.times_one,IU892Transfer.times_pow,comm k m]
  change stretch j k ≤ stretch 1 (plus m k)
  rw [IU821FO.stretch_assoc]
  exact IU821FO.stretch_mono k e

theorem denominator (h : Probability μ (bits M) M.omega)
    (c : ¬ PositiveAt μ a (1 : N M).v (pow k).v) :
    ¬ PositiveAt μ a (1 : N M).v k.v := by
  apply mt (pos_order h (pow_pos _) ?_) c
  rw [IU892Transfer.times_one,IU892Transfer.times_one]
  exact le_of_lt (IU892Transfer.pow_above k)

end IU891.Timed.Budget
