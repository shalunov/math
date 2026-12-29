import RR.Prepared
import RR.Compiler
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum RR.Cube
open scoped Classical
namespace RR.Fetch
noncomputable section

theorem pure_code {f : ℕ →. ℕ} (h : Nat.RecursiveIn ∅ f) :
    ∃ c : Expr, ∀ r : Tape, denote (tapeNat r) c = f := by
  induction h with
  | zero => exact ⟨.zero,fun _ => rfl⟩
  | succ => exact ⟨.succ,fun _ => rfl⟩
  | left => exact ⟨.left,fun _ => rfl⟩
  | right => exact ⟨.right,fun _ => rfl⟩
  | oracle g hg => exact False.elim hg
  | pair _ _ hA hB =>
    obtain ⟨a,u⟩ := hA
    obtain ⟨b,v⟩ := hB
    exact ⟨.pair a b,fun r => by rw [denote,u,v]⟩
  | comp _ _ hA hB =>
    obtain ⟨a,u⟩ := hA
    obtain ⟨b,v⟩ := hB
    exact ⟨.comp a b,fun r => by rw [denote,u,v]⟩
  | prec _ _ hA hB =>
    obtain ⟨a,u⟩ := hA
    obtain ⟨b,v⟩ := hB
    exact ⟨.prim a b,fun r => by rw [denote,u,v]⟩
  | rfind _ hA =>
    obtain ⟨a,u⟩ := hA
    exact ⟨.mu a,fun r => by rw [denote,u]⟩

def ReadsNat (f : Tape → ℕ → ℕ) :=
  ∃ c : Expr, ∀ r i, denote (tapeNat r) c i = Part.some (f r i)

theorem const_read {f : ℕ → ℕ} (h : ActualTotalRecursiveIn ∅ f) : ReadsNat (fun _ => f) := by
  obtain ⟨c,t⟩ := pure_code h
  exact ⟨c,fun r i => congrFun (t r) i⟩

variable {f g : Tape → ℕ → ℕ}

theorem ReadsNat.pair (a : ReadsNat f) (b : ReadsNat g) :
    ReadsNat (fun r i => Nat.pair (f r i) (g r i)) := by
  obtain ⟨c,u⟩ := a
  obtain ⟨d,v⟩ := b
  exact ⟨.pair c d,fun r i => by simp [denote,u,v,Functor.map,Seq.seq]⟩

theorem ReadsNat.comp (a : ReadsNat f) (b : ReadsNat g) :
    ReadsNat (fun r i => f r (g r i)) := by
  obtain ⟨c,u⟩ := a
  obtain ⟨d,v⟩ := b
  exact ⟨.comp c d,fun r i => by simp only [denote,v]; exact (Part.bind_some _ _).trans (u r _)⟩

theorem bounded (P : Tape → ℕ → ℕ → Prop)
    (s : ReadsNat (fun r i => flag (P r i.unpair.1 i.unpair.2))) :
    ReadsNat (fun r i => flag (∀ j < i.unpair.2, P r i.unpair.1 j)) := by
  have b : Check ∅ (fun i => i.unpair.1 = 1 ∧ i.unpair.2 = 1) :=
    (Check.eq .left (.const 1)).and (Check.eq .right (.const 1))
  obtain ⟨a,h⟩ := const_read (ActualTotalRecursiveIn.const (O:=∅) 1)
  obtain ⟨c,u⟩ := (const_read b).comp ((const_read (projR .right)).pair
    (s.comp (const_read (.pair .left (projL .right)))))
  refine ⟨.prim a c,fun r i => ?_⟩
  suffices ∀ x n, denote (tapeNat r) (.prim a c) (Nat.pair x n) =
      Part.some (flag (∀ j < n, P r x j)) by simpa using this i.unpair.1 i.unpair.2
  intro x n
  induction n with
  | zero => simp [denote,h,flag]
  | succ n ih =>
    simp only [denote,Nat.unpair_pair] at ih ⊢
    rw [ih]
    have e : (∀ j < n+1, P r x j) ↔ (∀ j < n, P r x j) ∧ P r x n :=
      ⟨fun t => ⟨fun j l => t j (by omega),t n (by omega)⟩,fun t j l =>
        (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l)).elim (fun k => k ▸ t.2) (t.1 j)⟩
    rw [e]
    simp [Bind.bind,u,flag]

def numeral : ℕ → Expr
  | 0 => .zero
  | n+1 => .comp .succ (numeral n)

theorem numeral_exact (r : Tape) (n i : ℕ) :
    denote (tapeNat r) (numeral n) i = Part.some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral,denote,ih,Bind.bind]

def specialize (c : Expr) (n : ℕ) := exprIndex (.comp c (numeral n))

theorem specialize_num (c : Expr) : Num (specialize c) := by
  apply Compiler.prim
  have t : Primrec (fun n => codeWord (numeral n)) := by
    have d := Primrec.nat_rec' (h:=fun (_ : ℕ) (p : ℕ × List ℕ) =>
      (6:ℕ) :: 1 :: p.2) Primrec.id (Primrec.const [0])
      (Primrec.to₂ (Primrec.list_cons.comp (.const 6)
        (Primrec.list_cons.comp (.const 1) (Primrec.snd.comp Primrec.snd))))
    convert d using 1
    funext n
    induction n with
    | zero => rfl
    | succ n ih => simp only [numeral,codeWord,ih];rfl
  exact Primrec.encode.comp (Primrec.list_cons.comp (.const 6)
    (Primrec.list_append.comp (Primrec.const (codeWord c)) t))

end
end RR.Fetch
