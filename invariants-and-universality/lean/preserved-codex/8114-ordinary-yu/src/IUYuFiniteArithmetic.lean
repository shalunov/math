import IUYuJumpDock

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

variable {O : Set (ℕ →. ℕ)} {a b c : ℕ → ℕ} {P Q : ℕ → Prop}
local notation "R" => ActualTotalRecursiveIn

theorem loop (v : ℕ → ℕ → ℕ) (step : ℕ → ℕ → ℕ → ℕ)
    (init : R O (fun i => v i 0))
    (hs : R O (fun p => step p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2))
    (he : ∀ i n, v i (n+1) = step i n (v i n)) (ha : R O a) (hb : R O b) :
    R O (fun i => v (a i) (b i)) := by
  let f := fun p : ℕ => Part.some (step p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2)
  have hv (i n : ℕ) :
      Nat.rec (motive := fun _ => Part ℕ) (Part.some (v i 0))
        (fun j w => w.bind fun z => f (Nat.pair i (Nat.pair j z))) n =
        Part.some (v i n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive := fun _ => Part ℕ) (Part.some (v i 0))
        (fun j w => w.bind fun z => f (Nat.pair i (Nat.pair j z))) n).bind
        (fun z => f (Nat.pair i (Nat.pair n z))) = _
      rw [ih, Part.bind_some, he]
      simp only [f, Nat.unpair_pair]
  have h := Nat.RecursiveIn.comp (Nat.RecursiveIn.prec init hs) (ha.pair hb)
  apply (fun {f g : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hfg : f = g) =>
    show Nat.RecursiveIn O g from hfg ▸ hf) h
  funext i
  simpa only [Bind.bind, Part.bind_some, Nat.unpair_pair, f] using hv (a i) (b i)

theorem product (ha : R O a) (hb : R O b) : R O (fun i => a i * b i) :=
  loop (fun i j => i*j) (fun i _ v => v+i) (by simpa using (ActualTotalRecursiveIn.zero (O:=O)))
    (.sum (.comp .right .right) .left) Nat.mul_succ ha hb

theorem twoPow (ha : R O a) : R O (fun i => 2^a i) :=
  loop (fun _ j => 2^j) (fun _ _ v => v+v) (by simpa using (ActualTotalRecursiveIn.const (O:=O) 1))
    (.sum (.comp .right .right) (.comp .right .right))
    (fun _ _ => by rw [pow_succ, mul_two]) (ActualTotalRecursiveIn.id) ha

def flag (p : Prop) : ℕ := if p then 1 else 0
def Check (O : Set (ℕ →. ℕ)) (P : ℕ → Prop) : Prop := R O (fun i => flag (P i))
theorem Check.reindex (h : Check O P) (ha : R O a) : Check O (fun i => P (a i)) :=
  ActualTotalRecursiveIn.comp h ha
theorem Check.congr (h : Check O P) (e : ∀ i, P i ↔ Q i) : Check O Q :=
  (funext fun i => propext (e i) : P = Q) ▸ h
theorem Check.branch (h : Check O P) (ha : R O a) (hb : R O b) :
    R O (fun i => if P i then a i else b i) := by
  have e : (fun i => if P i then a i else b i) =
      (fun i => if flag (P i) = 0 then b i else a i) := by
    funext i
    by_cases u : P i <;> simp [flag,u]
  rw [e]
  exact .branchZero h hb ha

theorem Check.and (hp : Check O P) (hq : Check O Q) :
    Check O (fun i => P i ∧ Q i) := by
  have e : (fun i => flag (P i ∧ Q i)) = (fun i => if P i then flag (Q i) else 0) := by
    funext i
    by_cases u : P i <;> simp [flag,u]
  unfold Check
  rw [e]
  exact hp.branch hq .zero

theorem Check.not (hp : Check O P) : Check O (fun i => ¬ P i) := by
  have e : (fun i => flag (¬ P i)) = (fun i => if P i then 0 else 1) := by
    funext i
    by_cases u : P i <;> simp [flag,u]
  unfold Check
  rw [e]
  exact hp.branch .zero (.const 1)

theorem Check.or (hp : Check O P) (hq : Check O Q) :
    Check O (fun i => P i ∨ Q i) :=
  (hp.not.and hq.not).not.congr (fun _ => by tauto)

theorem Check.imp (hp : Check O P) (hq : Check O Q) :
    Check O (fun i => P i → Q i) :=
  (hp.not.or hq).congr (fun _ => by tauto)

theorem Check.lt (ha : R O a) (hb : R O b) : Check O (fun i => a i < b i) := by
  unfold Check flag
  convert ha.lessThan hb using 1
  funext i
  by_cases u : a i < b i <;> simp [u]

theorem Check.le (ha : R O a) (hb : R O b) : Check O (fun i => a i ≤ b i) :=
  (Check.lt hb ha).not.congr (fun _ => not_lt)

theorem Check.eq (ha : R O a) (hb : R O b) : Check O (fun i => a i = b i) :=
  ((Check.le ha hb).and (Check.le hb ha)).congr (fun _ => le_antisymm_iff.symm)

theorem Check.ex {F : ℕ → ℕ → Prop} (ha : R O a)
    (hf : Check O (fun p => F p.unpair.1 p.unpair.2)) :
    Check O (fun i => ∃ j < a i, F i j) := by
  let v := fun i n => flag (∃ j < n, F i j)
  apply loop v (fun i j z => if F i j then 1 else z) _ _ _ .id ha
  · simpa [v,flag] using (ActualTotalRecursiveIn.zero (O:=O))
  · have ht := hf.reindex (ActualTotalRecursiveIn.left.pair (ActualTotalRecursiveIn.left.comp ActualTotalRecursiveIn.right))
    simp only [Nat.unpair_pair] at ht
    exact ht.branch (.const 1) (.comp .right .right)
  · intro i n
    have e : (∃ j < n+1, F i j) ↔ F i n ∨ ∃ j < n, F i j := by
      constructor
      · rintro ⟨j,hj,h⟩
        rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj
        exact Or.inl h
        exact Or.inr ⟨j,hj,h⟩
      · rintro (h|⟨j,hj,h⟩)
        exact ⟨n,Nat.lt_succ_self _,h⟩
        exact ⟨j,Nat.lt_succ_of_lt hj,h⟩
    unfold v
    rw [e]
    by_cases u : F i n <;> simp [flag,u]

theorem Check.all {F : ℕ → ℕ → Prop} (ha : R O a)
    (hf : Check O (fun p => F p.unpair.1 p.unpair.2)) :
    Check O (fun i => ∀ j < a i, F i j) :=
  (Check.ex (F:=fun i j => ¬ F i j) ha hf.not).not.congr (fun _ => by simp)

theorem bit (ha : R O a) (hb : R O b) : Check O (fun i => (a i).testBit (b i) = true) := by
  have hd : R O (fun i => a i / 2^(b i)) :=
    loop (fun i j => i / 2^j) (fun _ _ z => z/2) (by simpa using (ActualTotalRecursiveIn.id (O:=O)))
      (.comp (.divideConst (by decide)) (.comp .right .right))
      (fun _ _ => by rw [pow_succ, Nat.div_div_eq_div_mul]) ha hb
  exact (Check.eq (ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.modConst (base:=2) (by decide)) hd) (.const 1)).congr
    fun _ => by simp [Nat.testBit_eq_decide_div_mod_eq]

theorem scaleNat (ha : R O a) : R O (fun i => 8 * 4^(a i+1)) := by
  have h := ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.mulConst 8) (twoPow ((ha.sum ha).sum (.const 2)))
  simp only [Function.comp_def, show ∀ n : ℕ, 2^(n+n+2) = 4^(n+1) from fun n => by
    rw [show n+n+2=2*(n+1) by omega,pow_mul]; rfl] at h
  exact h

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
