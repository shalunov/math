import ConePlayMachine824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
open Syntax Run Relative
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {q : Program M.toSets} {y : M.obj} {n a b c d : N M} {side : Bool}

def op (i : Nat) : Nat := match i with
  | 3 | 4 | 7 => 1
  | 9 | 15 => 2
  | _ => 0
def reg (side : Bool) (i : Nat) : Nat := match i with
  | 0 => if side then 1 else 0
  | 3 | 16 => 0
  | 9 | 12 | 13 | 14 => 1
  | 5 | 6 | 7 => 3
  | _ => 2
def yes (side : Bool) (i : Nat) : Nat := match i with
  | 0 => if side then 1 else 14
  | 3 => 15
  | 4 => 7
  | 6 => 4
  | 7 => 9
  | 8 => 7
  | 13 => 3
  | 14 => 1
  | _ => i+1
def no (i : Nat) : Nat := match i with
  | 9 => 12
  | 15 => 17
  | _ => i+1

def lines (q : Program M.toSets) (side : Bool) :=
  ∀ i, i < 17 → machineLine q i (op i) (reg side i) (yes side i) (no i)
def limit (side : Bool) (n : N M) := if side then n else S n

include h
theorem start (w : lines q side) (y : M.obj) (n : N M) :
    atFour q y n 3 (limit side n) 1 (ev 1) 0 := by
  obtain ⟨v,p,g,t,u,b'⟩ := flight_start h q y n.ok
  have z (i : Nat) (e : i ≠ 0) (f : i ≠ 1) : M.app v (num M i) = M.empty :=
    b' _ (number_nat h i) (fun q => e (number_inj h q)) (fun q => f (number_inj h q))
  have b : atFour q y n 0 n 0 0 0 := ⟨v,p,g,t,u,z 2 (by decide) (by decide),z 3 (by decide) (by decide)⟩
  have a : atFour q y n 1 (limit side n) 1 0 0 := by
    cases side
    · exact inc h (w 14 (by decide)) (by decide) (inc h (w 0 (by decide)) (by decide) b)
    · exact inc h (w 0 (by decide)) (by decide) b
  rw [show (1 : N M) = S 0 from rfl,evS,ev0]
  exact inc h (w 2 (by decide)) (by simp [reg]) (inc h (w 1 (by decide)) (by simp [reg]) a)

variable (pr : program q) (ry : real M.toSets y) (w : lines q side)
include pr ry w
theorem double (r : atFour q y n 4 a b c 0) : atFour q y n 9 a b (ev c) 0 := by
  have l : ∀ c d, atFour q y n 4 a b c d → atFour q y n 7 a b 0 (plus d (ev c)) := by
    refine D.ind (r:=fun c => ∀ d, atFour q y n 4 a b c d → atFour q y n 7 a b 0 (plus d (ev c))) ?_ ?_ ?_
    · apply D.allN
      let u := (Num.norm (V.root M)).up
      let v := Num.norm (V.last (base M))
      exact (atFourD h pr ry n 4 (Num.const _) (Num.const _) u v).imp
        (atFourD h pr ry n 7 (Num.const _) (Num.const _) (Num.const _) (v.add (u.add u)))
    · intro d r
      rw [ev0,p0]
      exact stop h (w 4 (by decide)) (by simp [reg]) r rfl
    · intro i ih d r
      rw [evS,ps,ps,← sp,← sp]
      exact ih _ (inc h (w 6 (by decide)) (by simp [reg]) (inc h (w 5 (by decide)) (by simp [reg])
        (dec h (w 4 (by decide)) (by simp [reg]) r i rfl)))
  have m : ∀ d c, atFour q y n 7 a b c d → atFour q y n 9 a b (plus c d) 0 := by
    refine D.ind (r:=fun d => ∀ c, atFour q y n 7 a b c d → atFour q y n 9 a b (plus c d) 0) ?_ ?_ ?_
    · apply D.allN
      let u := (Num.norm (V.root M)).up
      let v := Num.norm (V.last (base M))
      exact (atFourD h pr ry n 7 (Num.const _) (Num.const _) v u).imp
        (atFourD h pr ry n 9 (Num.const _) (Num.const _) (v.add u) (Num.const _))
    · intro c r
      rw [p0]
      exact stop h (w 7 (by decide)) (by simp [reg]) r rfl
    · intro i ih c r
      rw [ps,← sp]
      exact ih _ (inc h (w 8 (by decide)) (by simp [reg]) (dec h (w 7 (by decide)) (by simp [reg]) r i rfl))
  have g := m _ _ (l c 0 r)
  rwa [zp,zp] at g
end Brief824.Degree.ConeMachine
