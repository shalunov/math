import JPCube
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

noncomputable section
open InvariantsUniversality.JPCube (Cantor fairHaar boolXor)
attribute [local instance] boolXor
namespace IUA41

/- Eight scalars via the polynomial t³ + t + 1 over the binary field.
We need only a bilinear product and invertible multiplication by nonzero
parameters. Keeping this table finite allows direct kernel evaluation. -/
abbrev Oct := Bool × Bool × Bool

namespace Oct

def one : Oct := (true,false,false)

def mul (x y : Oct) : Oct :=
  let a := x.1; let b := x.2.1; let c := x.2.2
  let d := y.1; let e := y.2.1; let f := y.2.2
  let m := (b && f) + (c && e)
  ((a && d) + m, (a && e) + (b && d) + m + (c && f),
    (a && f) + (b && e) + (c && d) + (c && f))

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

theorem card : Fintype.card Oct = 8 := by decide

theorem unital : ∀ x, mul one x = x := by decide
theorem comm : ∀ x y, mul x y = mul y x := by decide
theorem assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z) := by decide
theorem dist : ∀ x y z, mul (x + y) z = mul x z + mul y z := by decide
theorem nzInv : ∀ x : Oct, x ≠ 0 → ∃ y, mul x y = one := by decide

theorem mul_bij (x : Oct) (h : x ≠ 0) : Function.Bijective (mul x) := by
  obtain ⟨y, hy⟩ := nzInv x h
  have l (z) : mul y (mul x z) = z := by rw [← assoc, comm y, hy, unital]
  have r (z) : mul x (mul y z) = z := by rw [← assoc, hy, unital]
  exact ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩

def read (v : Cantor) (n : ℕ) : Oct := (v (3*n), v (3*n+1), v (3*n+2))

def write (x : ℕ → Oct) (n : ℕ) : Bool :=
  if n%3 = 0 then (x (n/3)).1 else
    if n%3 = 1 then (x (n/3)).2.1 else (x (n/3)).2.2

theorem read_write (x : ℕ → Oct) (n : ℕ) : read (write x) n = x n := by
  simp only [read, write, show 3*n%3=0 by omega, show (3*n+1)%3=1 by omega,
    show (3*n+2)%3=2 by omega, show 3*n/3=n by omega, show (3*n+1)/3=n by omega,
    show (3*n+2)/3=n by omega]
  simp

theorem write_read (v : Cantor) : write (read v) = v := by
  funext n
  unfold write read
  split_ifs <;> dsimp only <;> congr 1 <;> omega

theorem ext {v w : Cantor} (h : ∀ n, read v n = read w n) : v = w :=
  (write_read v).symm.trans ((congrArg write (funext h)).trans (write_read w))

theorem read_add (u v : Cantor) (n : ℕ) : read (u+v) n = read u n + read v n := rfl

def scale (a : Oct) (v : Cantor) := write fun n => mul a (read v n)

theorem read_scale (a : Oct) (v : Cantor) (n : ℕ) :
    read (scale a v) n = mul a (read v n) := read_write _ _

theorem scale_one (v : Cantor) : scale one v = v :=
  ext fun n => (read_scale _ _ n).trans (unital _)

theorem scale_mul (a b : Oct) (v : Cantor) :
    scale (mul a b) v = scale a (scale b v) := by
  apply ext; intro n
  rw [read_scale, read_scale, read_scale, assoc]

theorem scale_add (a b : Oct) (v : Cantor) :
    scale (a+b) v = scale a v + scale b v := by
  apply ext; intro n
  rw [read_add, read_scale, read_scale, read_scale, dist]

theorem add_scale (a : Oct) (v w : Cantor) :
    scale a (v+w) = scale a v + scale a w := by
  apply ext; intro n
  rw [read_add, read_scale, read_scale, read_scale, read_add, comm, dist,
    comm (read v n), comm (read w n)]

theorem scale_zero (v : Cantor) : scale 0 v = 0 := by
  have h := scale_add 0 0 v
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem continuous_scale (a : Oct) : Continuous (scale a) := by
  have hr (n : ℕ) : Continuous (fun v : Cantor => read v n) :=
    (continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))
  have hs (n : ℕ) : Continuous (fun v : Cantor => mul a (read v n)) :=
    (continuous_of_discreteTopology (f := mul a)).comp (hr n)
  apply continuous_pi
  intro n
  unfold scale write
  split_ifs
  · exact (hs _).fst
  · exact (hs _).snd.fst
  · exact (hs _).snd.snd

end Oct
end IUA41
