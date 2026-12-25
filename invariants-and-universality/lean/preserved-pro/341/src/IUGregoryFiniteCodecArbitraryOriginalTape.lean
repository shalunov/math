import IUGregoryFiniteVocabularyFormulaReader
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- These are the only old vocabulary cells which the actual
finite-tape reader uses. The arity is part of the cell. -/
inductive FiniteCodecReadSlot : ℕ→ℕ→Prop
  | zero : FiniteCodecReadSlot 1 0
  | next : FiniteCodecReadSlot 2 1
  | cons : FiniteCodecReadSlot 3 2
  | table : FiniteCodecReadSlot 2 3

def Formula.ReadsFiniteCodecSlots : {n : ℕ} → Formula n → Prop
  | _, .equal _ _ => True
  | _, .relation (k:=k) l _ => FiniteCodecReadSlot k l
  | _, .neg p => p.ReadsFiniteCodecSlots
  | _, .conjunction p => ∀ i, (p i).ReadsFiniteCodecSlots
  | _, .existsOne p => p.ReadsFiniteCodecSlots

theorem Formula.realize_eq_of_finiteCodecSlot_agreement
    {D : Type u} (S T : RelationTape D)
    (same : ∀ k l, FiniteCodecReadSlot k l → ∀ t, S k l t ↔ T k l t)
    {n : ℕ} (p : Formula n) :
    p.ReadsFiniteCodecSlots → ∀ t, p.realize S t ↔ p.realize T t := by
  induction p with
  | equal i j => intro _ t; rfl
  | relation l inputs =>
    intro good t
    exact same _ l good (t ∘ inputs)
  | neg p ih =>
    intro good t
    exact not_congr (ih good t)
  | conjunction p ih =>
    intro good t
    exact forall_congr' (fun i => ih i (good i) t)
  | existsOne p ih =>
    intro good t
    exact exists_congr (fun d => ih good (Fin.snoc t d))

theorem Formula.readsFiniteCodecSlots_gAnd {n : ℕ} {p q : Formula n}
    (hp : p.ReadsFiniteCodecSlots) (hq : q.ReadsFiniteCodecSlots) :
    (p.gAnd q).ReadsFiniteCodecSlots := by
  change ∀ i : ℕ, (if i=0 then p else q).ReadsFiniteCodecSlots
  intro i
  by_cases h : i=0
  · rw [ite_eq_left h]
    exact hp
  · rw [ite_eq_right h]
    exact hq

theorem Formula.readsFiniteCodecSlots_codeNumberAt {m : ℕ} (n : ℕ) (x : Fin m) :
    (Formula.codeNumberAt n x).ReadsFiniteCodecSlots := by
  induction n generalizing m with
  | zero => exact FiniteCodecReadSlot.zero
  | succ n ih =>
    exact Formula.readsFiniteCodecSlots_gAnd (ih (Fin.last m)) FiniteCodecReadSlot.next

theorem Formula.readsFiniteCodecSlots_codeTupleAt {m : ℕ} (k : ℕ)
    (inputs : Fin k→Fin m) (x : Fin m) :
    (Formula.codeTupleAt k inputs x).ReadsFiniteCodecSlots := by
  induction k generalizing m with
  | zero => exact FiniteCodecReadSlot.zero
  | succ k ih =>
    exact Formula.readsFiniteCodecSlots_gAnd
      (ih (fun i => (inputs i.castSucc).castSucc) (Fin.last m)) FiniteCodecReadSlot.cons

theorem Formula.readsFiniteCodecSlots_codeRelationAt {m : ℕ} (k l : ℕ)
    (inputs : Fin k→Fin m) :
    (Formula.codeRelationAt k l inputs).ReadsFiniteCodecSlots := by
  exact Formula.readsFiniteCodecSlots_gAnd
    (Formula.readsFiniteCodecSlots_codeNumberAt (Nat.pair k l) (Fin.last m).castSucc)
    (Formula.readsFiniteCodecSlots_gAnd
      (Formula.readsFiniteCodecSlots_codeTupleAt k
        (fun i => (inputs i).castSucc.castSucc) (Fin.last (m+1))) FiniteCodecReadSlot.table)

theorem Formula.readsFiniteCodecSlots_interpretFiniteTape {n : ℕ} (p : Formula n) :
    p.interpretFiniteTape.ReadsFiniteCodecSlots := by
  induction p with
  | equal i j => trivial
  | relation l inputs => exact Formula.readsFiniteCodecSlots_codeRelationAt _ l inputs
  | neg p ih => exact ih
  | conjunction p ih => exact ih
  | existsOne p ih => exact ih

namespace FiniteTapeCodec

/-- Read only the four expected predicates from an arbitrary
original tape. Other rows remain entirely unconstrained. -/
def readOriginalTape {D : Type u} (U : RelationTape D) : FiniteTapeCodec D where
  zero := fun x => U 1 0 (fun _ => x)
  next := fun x y => U 2 1 ![x,y]
  cons := fun x y z => U 3 2 ![x,y,z]
  table := fun x y => U 2 3 ![x,y]

def oldBackgroundTape {D : Type u} (U : RelationTape D) : RelationTape D :=
  fun k l t => U k (l+4) t

theorem readOriginalTape_expand_old {D : Type u} (U : RelationTape D)
    (k l : ℕ) (t : Fin k→D) :
    ((readOriginalTape U).expand (oldBackgroundTape U)) k (l+4) t ↔ U k (l+4) t :=
  (readOriginalTape U).expand_old (oldBackgroundTape U) k l t

theorem original_eq_expand_on_codecSlot {D : Type u} (U : RelationTape D)
    {k l : ℕ} (slot : FiniteCodecReadSlot k l) (t : Fin k→D) :
    U k l t ↔ ((readOriginalTape U).expand (oldBackgroundTape U)) k l t := by
  cases slot with
  | zero =>
    change U 1 0 t ↔ U 1 0 (fun _ => t 0)
    have eq : (fun _ : Fin 1 => t 0)=t := funext (fun i => congrArg t (Subsingleton.elim _ i))
    rw [eq]
  | next =>
    change U 2 1 t ↔ U 2 1 ![t 0,t 1]
    have eq : (![t 0,t 1] : Fin 2→D)=t := by
      funext i
      fin_cases i <;> rfl
    rw [eq]
  | cons =>
    change U 3 2 t ↔ U 3 2 ![t 0,t 1,t 2]
    have eq : (![t 0,t 1,t 2] : Fin 3→D)=t := by
      funext i
      fin_cases i <;> rfl
    rw [eq]
  | table =>
    change U 2 3 t ↔ U 2 3 ![t 0,t 1]
    have eq : (![t 0,t 1] : Fin 2→D)=t := by
      funext i
      fin_cases i <;> rfl
    rw [eq]

end FiniteTapeCodec

/-- The finite upper atom is read directly on the unchanged
arbitrary tape. Its unused fresh rows need not vanish. -/
theorem Formula.realize_codeRelationAt_originalTape {D : Type u} (U : RelationTape D)
    {m : ℕ} (k l : ℕ) (inputs : Fin k→Fin m) (t : Fin m→D) :
    (Formula.codeRelationAt k l inputs).realize U t ↔
      (FiniteTapeCodec.readOriginalTape U).interpret k l (t ∘ inputs) := by
  let C := FiniteTapeCodec.readOriginalTape U
  let R := FiniteTapeCodec.oldBackgroundTape U
  exact (Formula.realize_eq_of_finiteCodecSlot_agreement U (C.expand R)
    (fun _ _ h s => FiniteTapeCodec.original_eq_expand_on_codecSlot U h s)
    (Formula.codeRelationAt k l inputs) (Formula.readsFiniteCodecSlots_codeRelationAt k l inputs) t).trans
      (Formula.realize_codeRelationAt C R k l inputs t)

/-- Same-carrier reading of the complete recursive upper
interpretation on an arbitrary original tape, preserving the
old background and not presuming exact-zero stray fresh rows. -/
theorem Formula.realize_interpretFiniteTape_originalTape {D : Type u} (U : RelationTape D)
    {m : ℕ} (p : Formula m) (t : Fin m→D) :
    p.interpretFiniteTape.realize U t ↔ p.realize (FiniteTapeCodec.readOriginalTape U).interpret t := by
  let C := FiniteTapeCodec.readOriginalTape U
  let R := FiniteTapeCodec.oldBackgroundTape U
  exact (Formula.realize_eq_of_finiteCodecSlot_agreement U (C.expand R)
    (fun _ _ h s => FiniteTapeCodec.original_eq_expand_on_codecSlot U h s)
    p.interpretFiniteTape (Formula.readsFiniteCodecSlots_interpretFiniteTape p) t).trans
      (Formula.realize_interpretFiniteTape C R p t)

/-- Negative scope fixture: the projected expansion need not be
the original tape. There is a genuine off-arity row the code
does not read. -/
theorem FiniteTapeCodec.originalTape_expand_can_erase_unused_fresh_row :
    ∃ U : RelationTape Unit,
      U 0 0 Fin.elim0 ∧
        ¬ ((readOriginalTape U).expand (oldBackgroundTape U)) 0 0 Fin.elim0 := by
  refine ⟨fun k l _ => k=0 ∧ l=0,⟨rfl,rfl⟩,?_⟩
  change ¬False
  exact not_false

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_codeRelationAt_originalTape
#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_interpretFiniteTape_originalTape
