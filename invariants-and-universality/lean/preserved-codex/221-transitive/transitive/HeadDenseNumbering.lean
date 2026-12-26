import HeadFairSelector

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

def beforeCount (e : Numbering A) : HistFn :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun n k => if ∃ i, e.num i = n then k+1 else k)

theorem count_step (e : Numbering A) (n : ℕ) :
    beforeCount e (n+1) = if ∃ i, e.num i = n then beforeCount e n+1 else beforeCount e n := rfl

theorem count_inc (e : Numbering A) (i : I) :
    beforeCount e (e.num i+1) = beforeCount e (e.num i)+1 := by
  rw [count_step,ite_eq_left ⟨i,rfl⟩]

theorem count_mono (e : Numbering A) : Monotone (beforeCount e) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count_step]
  split <;> omega

theorem count_code (e : Numbering A) : Num (N Z) (beforeCount e) := by
  let P := (N Z).prod (N Z)
  let B := P.prod (N Z)
  have n := (Num.last (N Z)).up (N Z)
  have k := Num.last P
  have i := e.code.comp (f:=Prod.snd) (V.snd B A.toBox)
  have h := D.some A.toBox (i.eq (n.up A.toBox))
  have a : Num (N Z) id := V.self _
  exact Num.iter (s:=fun _ j l => if ∃ u, e.num u = j then l+1 else l)
    a (Num.const 0) (Num.ite h k.succ k)

def compressed (e : Numbering A) : Numbering A where
  num i := beforeCount e (e.num i)
  code := (count_code e).comp (f:=e.num) e.code.v
  inj := by
    have lt (i j : I) (h : e.num i < e.num j) :
        beforeCount e (e.num i) < beforeCount e (e.num j) := by
      have l := count_mono e h
      rw [count_inc] at l
      exact l
    intro i j h
    rcases lt_trichotomy (e.num i) (e.num j) with u|u|u
    · exact ((lt i j u).ne h).elim
    · exact e.inj u
    · exact ((lt j i u).ne h.symm).elim

theorem compressed_onto [Infinite I] (e : Numbering A) : Surjective (compressed e).num := by
  intro k
  have ex : ∃ n, k < beforeCount e (n+1) := by
    by_contra! h
    let f : I → Fin (k+1) := fun i => ⟨(compressed e).num i,
      (count_mono e (Nat.le_succ _)).trans_lt (Nat.lt_succ_of_le (h (e.num i)))⟩
    exact (Infinite.not_finite (α:=I)) (Finite.of_injective f fun _ _ he =>
      (compressed e).inj (congrArg Fin.val he))
  let n := Nat.find ex
  have lt : k < beforeCount e (n+1) := Nat.find_spec ex
  have le : beforeCount e n ≤ k := by
    by_cases hn : n = 0
    · rw [hn]; exact Nat.zero_le _
    · have t := Nat.find_min ex (show n-1 < n by omega)
      rwa [show n-1+1=n by omega,not_lt] at t
  rw [count_step] at lt
  split at lt
  · next t =>
      obtain ⟨i,hi⟩ := t
      refine ⟨i,?_⟩
      change beforeCount e (e.num i) = k
      rw [hi]
      omega
  · omega

def denseEquiv [Infinite I] (e : Numbering A) : I ≃ ℕ :=
  Equiv.ofBijective (compressed e).num ⟨(compressed e).inj,compressed_onto e⟩

end InternalRHead
