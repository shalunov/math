import ExponentsTrajectories1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}

macro "expo1636" : tactic => `(tactic|
  with_reducible repeat first
                               | apply IU16410.DP.allG
                               | apply IU16410.DP.exG
                               | apply IU16410.DP.inG
                               | apply IU16410.DP.eqG

                               | apply DG.val
                               | apply DG.const
                               | apply internal_power
                               | apply DG.read

                               | apply DG.inv
                               | apply DG.mul
                               | assumption

                               | apply DP.eqN
                               | apply DP.ltN
                               | apply DP.leN
                               | apply DP.allN
                               | apply DP.exN

                               | apply DN.const
                               | apply DN.read
                               | apply DN.next
                               | apply DN.add
                               | apply DN.mul

                               | apply DF.valN
                               | apply DF.ev
                               | apply DF.ordered
                               | apply DP.mem
                               | apply DP.eq

                               | apply DP.atPair
                               | apply DP.graph
                               | apply DP.both
                               | apply DP.either
                               | apply DP.iff

                               | apply DP.neg
                               | apply DP.imp
                               | apply DP.some
                               | apply DP.every

                               | apply DF.here
                               | apply DF.input
                               | apply DF.const
                               | apply DF.up

                               | apply DF.here1
                               | apply DF.input1
                               | apply DF.here2
                               | apply DF.input2

                               | apply DF.here3
                               | apply DF.input3
                               | apply DF.here4
                               | apply DF.input4

                               | apply DF.here5
                               | apply DF.input5
                               | apply DF.here6
                               | apply DF.input6

                               | apply DF.here7
                               | apply DF.input7
                               | apply DF.here8
                               | apply DF.input8

                               | apply DF.here9
                               | apply DF.input9)

@[simp] theorem first (x : Point G) : power x 1 = x := (step x 0).trans (by simp)

@[simp] theorem unit (n : V.N) : power (1 : Point G) n = 1 := by
  refine N.ind (P:=fun i => power (1 : Point G) i = 1) (by expo1636) (start _) ?_ n
  intro i ih
  rw [step,ih,mul_one]

theorem add (x : Point G) (m n : V.N) : power x (m+n) = power x m * power x n := by
  refine N.ind (P:=fun i => power x (m+i) = power x m * power x i) (by expo1636) ?_ ?_ n
  · simp
  intro i ih
  rw [N.addS,step,ih,step,mul_assoc]

theorem mul (x : Point G) (m n : V.N) : power x (m*n) = power (power x m) n := by
  refine N.ind (P:=fun i => power x (m*i) = power (power x m) i) (by expo1636) ?_ ?_ n
  · simp
  intro i ih
  rw [step,N.step,mul_add,mul_one,add,ih]

theorem comm (h : x' * y' = y' * x') (n : V.N) :
    power x' n * y' = y' * power x' n := by
  refine N.ind (P:=fun i => power x' i * y' = y' * power x' i) (by expo1636) ?_ ?_ n
  · simp
  intro i ih
  rw [step,mul_assoc,h,←mul_assoc,ih,mul_assoc]

theorem prod (h : x' * y' = y' * x') (n : V.N) :
    power (x'*y') n = power x' n * power y' n := by
  refine N.ind (P:=fun i => power (x'*y') i = power x' i * power y' i) (by expo1636) ?_ ?_ n
  · simp
  intro i ih
  rw [step,ih,step,step,←mul_assoc,mul_assoc (power x' i),comm h.symm,←mul_assoc,mul_assoc]

theorem inv (x : Point G) (n : V.N) : power x⁻¹ n = (power x n)⁻¹ := by
  have e := prod (x':=x) (y':=x⁻¹) (by simp) n
  rw [mul_inv_cancel,unit] at e
  exact (inv_eq_of_mul_eq_one_right e.symm).symm

theorem natural {φ : Point G → Point H}
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G}, DG 𝒞 u → DG 𝒞 (fun z => φ (u z)))
    (h : ∀ x y, φ (x*y) = φ x * φ y) (x : Point G) (n : V.N) :
    φ (power x n) = power (φ x) n := by
  refine N.ind (P:=fun i => φ (power x i) = power (φ x) i)
    (by apply IU16410.DP.eqG; · apply d; expo1636
        expo1636) ?_ ?_ n
  · rw [start,start]
    apply mul_left_cancel (a:=φ 1)
    rw [←h,mul_one,mul_one]
  intro i ih
  rw [step,h,ih,step]

end Exponents
end Interval
end IU1636.Relative
