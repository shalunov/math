import Arithmetic
import Mathlib.Logic.Function.Iterate

namespace InvariantsUniversality.JPCube
abbrev Cantor := ℕ → Bool
end InvariantsUniversality.JPCube

open Part
open InvariantsUniversality.SmoothFiber9416
open InvariantsUniversality.JPCube (Cantor)
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
def actualTapeDegreeSame (x y : Cantor) : Prop :=
  physicalTapeReducesTo x y ∧ physicalTapeReducesTo y x

end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416.JumpCode
abbrev PrefixName := ℕ → List Bool
end InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
variable {O : Set (ℕ→.ℕ)}

theorem lessThan {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if f n<g n then 1 else 0) := by
  have hsub : ActualTotalRecursiveIn O (fun n=>g n-f n) := by
    apply nativeRecursiveIn_pointwise_eq (comp sub (pair hg hf))
    intro n
    simp
  apply nativeRecursiveIn_pointwise_eq (branchZero hsub zero (const 1))
  intro n
  by_cases h : f n<g n
  · have hne : g n-f n≠0 := by omega
    simp [h,hne]
  · have he : g n-f n=0 := by omega
    simp [h,he]

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

def constDivModStep (base x : ℕ) : ℕ :=
  let (q,r) := x.unpair
  if r+1<base then Nat.pair q (r+1) else Nat.pair (q+1) 0

theorem constDivModStep_recursive (base : ℕ) :
    ActualTotalRecursiveIn O (constDivModStep base) := by
  have hSuccL : ActualTotalRecursiveIn O (fun n=>n.unpair.1+1) := comp succ left
  have hSuccR : ActualTotalRecursiveIn O (fun n=>n.unpair.2+1) := comp succ right
  apply nativeRecursiveIn_pointwise_eq
    (branchZero (lessThan hSuccR (const base)) (pair hSuccL zero) (pair left hSuccR))
  intro x
  cases h : x.unpair with
  | mk q r =>
    by_cases hh : r+1<base
    · simp [constDivModStep,h,hh]
    · simp [constDivModStep,h,hh]

theorem constDivModStep_exact {base : ℕ} (hb : 0<base) (n : ℕ) :
    ((constDivModStep base)^[n]) (Nat.pair 0 0)=Nat.pair (n/base) (n%base) := by
  induction n with
  | zero => simp [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    have h := Nat.mod_add_div n base
    have hr := Nat.mod_lt n hb
    have he : n+1=(n%base+1)+base*(n/base) := by omega
    by_cases ht : n%base+1<base
    · have hm : (n+1)%base=n%base+1 := by
        rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
      have hq : (n+1)/base=n/base := by
        rw [he,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ht,Nat.zero_add]
      simp [constDivModStep,ht,hm,hq]
    · have hh : n%base+1=base := by omega
      have hN : n+1=0+base*(n/base+1) := by
        rw [he,hh,Nat.mul_add,Nat.mul_one,Nat.zero_add,Nat.add_comm]
      have hm : (n+1)%base=0 := by rw [hN,Nat.add_mul_mod_self_left,Nat.zero_mod]
      have hq : (n+1)/base=n/base+1 := by rw [hN,Nat.add_mul_div_left _ _ hb,Nat.zero_div,Nat.zero_add]
      simp [constDivModStep,ht,hm,hq]

theorem constDivMod {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>Nat.pair (n/base) (n%base)) := by
  apply nativeRecursiveIn_pointwise_eq (comp (recursiveIn_iterated_step (constDivModStep_recursive base))
    (pair (const (Nat.pair 0 0)) id))
  intro n
  simp only [Function.comp_def,Nat.unpair_pair]
  exact congrArg Part.some (constDivModStep_exact h n)

theorem divideConst {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>n/base) := by
  apply nativeRecursiveIn_pointwise_eq (comp left (constDivMod h))
  intro n
  simp

theorem modConst {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>n%base) := by
  apply nativeRecursiveIn_pointwise_eq (comp right (constDivMod h))
  intro n
  simp

theorem mulConst (a : ℕ) : ActualTotalRecursiveIn O (fun n=>a*n) := by
  have ht := sum (const (O:=O) a) id
  apply nativeRecursiveIn_pointwise_eq (comp (recursiveIn_iterated_step ht) (pair zero id))
  intro n
  have hh (k : ℕ) : ((fun n=>a+n)^[k]) 0=a*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Nat.mul_succ,Nat.add_comm]
  simp only [Function.comp_def,Nat.unpair_pair]
  exact congrArg Part.some (hh _)


end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
