import ConePlayLocal824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine.Lookup
open Syntax Run Relative
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {q : Program M.toSets} {y : M.obj} {n a b c : N M}

/-- Register 0 counts the unary header. Register 1 is zero while writing it,
then 2i+1 while consulting input bits. Register 2 holds four times the current
binary address. Register 3 is scratch space for appending one digit. -/
def opL (i : Nat) : Nat := match i with
  | 4 | 7 | 9 | 10 => 1
  | 12 | 24 | 27 => 2
  | _ => 0

def regL (i : Nat) : Nat := match i with
  | 5 | 6 | 7 => 3
  | 9 | 11 | 12 | 17 | 18 | 23 => 1
  | 10 | 28 => 0
  | _ => 2

def yesL (i : Nat) : Nat := match i with
  | 4 => 7
  | 6 => 4
  | 7 => 9
  | 8 => 7
  | 10 => 19
  | 18 => 24
  | _ => i+1

def noL (i : Nat) : Nat := match i with
  | 9 => 11
  | 10 | 24 => 4
  | 12 => 17
  | 27 => 29
  | _ => i+1

def assembled (q : Program M.toSets) :=
  ∀ i, i < 29 → machineLine q i (opL i) (regL i) (yesL i) (noL i)

def four (n : N M) := ev (ev n)
theorem fourS (n : N M) : four (S n) = S (S (S (S (four n)))) := by
  rw [four,four,evS,evS,evS]

theorem fourD {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} (d : Num A i) :
    Num A (fun t => four (i t)) := (d.add d).add (d.add d)

variable (pr : program q) (ry : real M.toSets y) (w : assembled q)
include h pr ry w
theorem shift_digit (r : atFour q y n 4 a b c 0) :
    atFour q y n 9 a b (ev c) 0 := by
  have scratch : ∀ j k, atFour q y n 7 a b k j → atFour q y n 9 a b (plus j k) 0 := by
    refine D.ind (r:=fun j => ∀ k, atFour q y n 7 a b k j → atFour q y n 9 a b (plus j k) 0) ?_ ?_ ?_
    · apply D.allN
      let i := (Num.norm (V.root M)).up
      let j := Num.norm (V.last (base M))
      exact (atFourD h pr ry n 7 (Num.const _) (Num.const _) j i).imp
        (atFourD h pr ry n 9 (Num.const _) (Num.const _) (i.add j) (Num.const _))
    · intro k g
      rw [zp]
      exact stop h (w 7 (by decide)) (by decide) g rfl
    · intro i ih k g
      rw [sp,← ps]
      exact ih _ (inc h (w 8 (by decide)) (by decide) (dec h (w 7 (by decide)) (by decide) g i rfl))
  rw [← p0 (ev c)]
  apply D.ind (r:=fun j => ∀ k, atFour q y n 4 a b j k → atFour q y n 9 a b (plus (ev j) k) 0)
    _ _ _ c 0 r
  · apply D.allN
    let i := (Num.norm (V.root M)).up
    let j := Num.norm (V.last (base M))
    exact (atFourD h pr ry n 4 (Num.const _) (Num.const _) i j).imp
      (atFourD h pr ry n 9 (Num.const _) (Num.const _) ((i.add i).add j) (Num.const _))
  · intro k g
    rw [ev0,zp,← p0 k]
    exact scratch k 0 (stop h (w 4 (by decide)) (by decide) g rfl)
  intro i ih k g
  rw [evS,sp,sp,← ps,← ps]
  exact ih _ (inc h (w 6 (by decide)) (by decide) (inc h (w 5 (by decide)) (by decide)
    (dec h (w 4 (by decide)) (by decide) g i rfl)))

theorem header (n : N M) : atFour q y n 24 0 1 (four (S (ev (pow n)))) 0 := by
  obtain ⟨v,p,g,t,u,b'⟩ := flight_start h q y n.ok
  have z (i : Nat) (e : i ≠ 0) (f : i ≠ 1) : M.app v (num M i) = M.empty :=
    b' _ (number_nat h i) (fun q => e (number_inj h q)) (fun q => f (number_inj h q))
  have r : atFour q y n 0 n 0 0 0 := ⟨v,p,g,t,u,z 2 (by decide) (by decide),z 3 (by decide) (by decide)⟩
  have a : ∀ i j, plus i j = n → atFour q y n 4 j 0 (four (pow i)) 0 := by
    refine D.ind (r:=fun i => ∀ j, plus i j = n → atFour q y n 4 j 0 (four (pow i)) 0) ?_ ?_ ?_
    · apply D.allN
      let i := (Num.norm (V.root M)).up
      let j := Num.norm (V.last (base M))
      exact ((i.add j).eq (Num.const _)).imp
        (atFourD h pr ry n 4 j (Num.const _) (fourD (powerD i)) (Num.const _))
    · intro j e
      rw [zp] at e
      rw [e,pow0,show (1 : N M) = S 0 from rfl,fourS,show four (0 : N M) = 0 by simp [four]]
      exact inc h (w 3 (by decide)) (by decide) (inc h (w 2 (by decide)) (by decide)
        (inc h (w 1 (by decide)) (by decide) (inc h (w 0 (by decide)) (by decide) r)))
    · intro i ih j e
      rw [sp,← ps] at e
      rw [powS]
      have s := shift_digit h pr ry w (ih (S j) e)
      exact dec h (w 10 (by decide)) (by decide) (stop h (w 9 (by decide)) (by decide) s rfl) j rfl
  have s := shift_digit h pr ry w (a n 0 (p0 _))
  have f := stop h (w 10 (by decide)) (by decide) (stop h (w 9 (by decide)) (by decide) s rfl) rfl
  rw [fourS]
  exact inc h (w 23 (by decide)) (by decide) (inc h (w 22 (by decide)) (by decide)
    (inc h (w 21 (by decide)) (by decide) (inc h (w 20 (by decide)) (by decide)
      (inc h (w 19 (by decide)) (by decide) f))))
end Brief824.Degree.ConeMachine.Lookup
