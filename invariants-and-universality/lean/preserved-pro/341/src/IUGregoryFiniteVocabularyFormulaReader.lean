import IUGregoryFiniteVocabularyCodec

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- The old predicates are left unchanged, with their indices shifted
away from exactly four used fresh predicate slots. Other fresh labels
are not part of the interpreted language. -/
def FiniteTapeCodec.expand {D : Type u} (C : FiniteTapeCodec D) (R : RelationTape D) :
    RelationTape D
  | 1, 0, t => C.zero (t 0)
  | 2, 1, t => C.next (t 0) (t 1)
  | 3, 2, t => C.cons (t 0) (t 1) (t 2)
  | 2, 3, t => C.table (t 0) (t 1)
  | k, l+4, t => R k l t
  | _, _, _ => False

theorem FiniteTapeCodec.expand_old {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (k l : ℕ) (t : Fin k → D) :
    (C.expand R) k (l+4) t ↔ R k l t := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => cases k <;> rfl

def Formula.codeNumberAt {m : ℕ} : ℕ → Fin m → Formula m
  | 0, x => .relation (k:=1) 0 (fun _ => x)
  | n+1, x =>
    ((Formula.codeNumberAt n (Fin.last m)).gAnd
      (.relation (k:=2) 1 ![Fin.last m,x.castSucc])).existsOne

theorem Formula.realize_codeNumberAt {D : Type u} (C : FiniteTapeCodec D) (R : RelationTape D)
    {m : ℕ} (n : ℕ) (x : Fin m) (t : Fin m → D) :
    (Formula.codeNumberAt n x).realize (C.expand R) t ↔ C.number n (t x) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change (∃ a, ((Formula.codeNumberAt n (Fin.last m)).gAnd
      (.relation (k:=2) 1 ![Fin.last m,x.castSucc])).realize (C.expand R) (Fin.snoc t a)) ↔ _
    simp only [Formula.realize_gAnd,ih,Fin.snoc_last]
    apply exists_congr
    intro a
    refine and_congr_right' ?_
    change C.next (@Fin.snoc m (fun _ => D) t a (Fin.last m))
      (@Fin.snoc m (fun _ => D) t a x.castSucc) ↔ C.next a (t x)
    simp

def Formula.codeTupleAt {m : ℕ} : (k : ℕ) → (Fin k → Fin m) → Fin m → Formula m
  | 0, _, x => .relation (k:=1) 0 (fun _ => x)
  | k+1, inputs, x =>
    ((Formula.codeTupleAt k (fun i => (inputs i.castSucc).castSucc) (Fin.last m)).gAnd
      (.relation (k:=3) 2 ![Fin.last m,(inputs (Fin.last k)).castSucc,x.castSucc])).existsOne

theorem Formula.realize_codeTupleAt {D : Type u} (C : FiniteTapeCodec D) (R : RelationTape D)
    {m : ℕ} (k : ℕ) (inputs : Fin k → Fin m) (x : Fin m) (t : Fin m → D) :
    (Formula.codeTupleAt k inputs x).realize (C.expand R) t ↔ C.tuple k (t ∘ inputs) (t x) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    change (∃ a, ((Formula.codeTupleAt k (fun i => (inputs i.castSucc).castSucc) (Fin.last m)).gAnd
      (.relation (k:=3) 2 ![Fin.last m,(inputs (Fin.last k)).castSucc,x.castSucc])).realize
      (C.expand R) (Fin.snoc t a)) ↔ _
    simp only [Formula.realize_gAnd,ih,Fin.snoc_last]
    apply exists_congr
    intro a
    have e : Fin.snoc t a ∘ (fun i : Fin k => (inputs i.castSucc).castSucc) =
        (t ∘ inputs) ∘ Fin.castSucc := by
      funext j
      simp [Function.comp_apply]
    refine and_congr (e ▸ Iff.rfl) ?_
    change C.cons (@Fin.snoc m (fun _ => D) t a (Fin.last m))
      (@Fin.snoc m (fun _ => D) t a (inputs (Fin.last k)).castSucc)
      (@Fin.snoc m (fun _ => D) t a x.castSucc) ↔ C.cons a (t (inputs (Fin.last k))) (t x)
    simp

def Formula.codeRelationAt {m : ℕ} (k l : ℕ) (inputs : Fin k → Fin m) : Formula m :=
  ((Formula.codeNumberAt (Nat.pair k l) (Fin.last m).castSucc).gAnd
    ((Formula.codeTupleAt k (fun i => (inputs i).castSucc.castSucc) (Fin.last (m+1))).gAnd
      (.relation (k:=2) 3 ![(Fin.last m).castSucc,Fin.last (m+1)]))).existsOne.existsOne

theorem Formula.realize_codeRelationAt {D : Type u} (C : FiniteTapeCodec D) (R : RelationTape D)
    {m : ℕ} (k l : ℕ) (inputs : Fin k → Fin m) (t : Fin m → D) :
    (Formula.codeRelationAt k l inputs).realize (C.expand R) t ↔ C.interpret k l (t ∘ inputs) := by
  simp only [Formula.codeRelationAt,Formula.realize,Formula.realize_gAnd,
    Formula.realize_codeNumberAt,Formula.realize_codeTupleAt,Fin.snoc_castSucc,Fin.snoc_last,
    FiniteTapeCodec.interpret]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  have e : Fin.snoc (Fin.snoc t a) b ∘ (fun i : Fin k => (inputs i).castSucc.castSucc) = t ∘ inputs := by
    funext i
    simp [Function.comp_apply]
  refine and_congr Iff.rfl (and_congr (e ▸ Iff.rfl) ?_)
  change C.table (@Fin.snoc (m+1) (fun _ => D) (Fin.snoc t a) b (Fin.last m).castSucc)
    (@Fin.snoc (m+1) (fun _ => D) (Fin.snoc t a) b (Fin.last (m+1))) ↔ C.table a b
  simp

def Formula.interpretFiniteTape : {n : ℕ} → Formula n → Formula n
  | _, .equal i j => .equal i j
  | _, .relation (k:=k) l input => .codeRelationAt k l input
  | _, .neg p => p.interpretFiniteTape.neg
  | _, .conjunction ps => .conjunction (fun j => (ps j).interpretFiniteTape)
  | _, .existsOne p => p.interpretFiniteTape.existsOne

/-- Literal infinitary interpretation for the new model using four
fresh predicates. It preserves all assignments and arbitrary nested
countable conjunctions, and uses just finite extra quantifiers per atom. -/
theorem Formula.realize_interpretFiniteTape {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) {n : ℕ} (p : Formula n) (t : Fin n → D) :
    p.interpretFiniteTape.realize (C.expand R) t ↔ p.realize C.interpret t := by
  induction p with
  | equal i j => rfl
  | relation l input => exact Formula.realize_codeRelationAt C R _ l input t
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih => exact forall_congr' (fun j => ih j t)
  | existsOne p ih => exact exists_congr (fun a => ih (Fin.snoc t a))

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_interpretFiniteTape
