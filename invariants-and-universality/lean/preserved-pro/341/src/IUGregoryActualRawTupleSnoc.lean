import IUGregoryActualRawFiniteSyntaxObjects
import IUGregoryActualFreshAbsoluteGraph

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawTupleSnoc {D : Type u} (R : D→D→Prop) (original index value output : D) : Prop :=
  (∀ row,R row original→R row output) ∧ RawRunValue R output index value ∧
    ∀ row,R row output→R row original ∨ ModelsSetPair R row index value

namespace DeltaFormula

def rawTupleSnocF {n : ℕ} (original index value output : Fin n) : DeltaFormula n :=
  (rawRunGraphSub original output).and
    ((rawRunValue output index value).and
      (bAll output (fun up row=>
        (DeltaFormula.mem row (up original)).bOr (actualPair row (up index) (up value)))))

theorem realize_rawTupleSnocF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (original index value output : Fin n) (t : Fin n→D) :
    (rawTupleSnocF original index value output).realize R t ↔
      RawTupleSnoc R (t original) (t index) (t value) (t output) := by
  simp only [rawTupleSnocF,RawTupleSnoc,DeltaFormula.realize,realize_bAll,realize_bOr,
    realize_rawRunGraphSub,realize_rawRunValue,realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last]

end DeltaFormula

theorem actual_tuple_snoc_exists {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (ins : HasInternalInsert R)
    (old index value : D) : ∃ out,RawTupleSnoc R old index value out := by
  obtain ⟨row,hRow⟩ := pair index value
  obtain ⟨out,hOut⟩ := ins row old
  refine ⟨out,fun p hp=>(hOut p).mpr (Or.inr hp),⟨row,(hOut row).mpr (Or.inl rfl),hRow⟩,?_⟩
  intro p hp
  rcases (hOut p).mp hp with rfl|rest
  · exact Or.inr hRow
  · exact Or.inl rest

theorem RawTupleSnoc.index_graph
    {D : Type u} {R : D→D→Prop} {n : ℕ} {idx val : Fin n→D}
    {old index value output : D} (h : RawTupleSnoc R old index value output)
    (oldRead : ModelsIndexGraph R idx val old) :
    ModelsIndexGraph R (Fin.snoc idx index) (Fin.snoc val value) output := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j=>?_ ) i
    · simpa only [RawRunValue,Fin.snoc_last] using h.2.1
    · obtain ⟨p,hp,hr⟩ := oldRead.1 j
      exact ⟨p,h.1 p hp,by simpa only [Fin.snoc_castSucc] using hr⟩
  · intro p hp
    rcases h.2.2 p hp with hOld|hLast
    · obtain ⟨i,hI⟩ := oldRead.2 p hOld
      exact ⟨i.castSucc,by simpa only [Fin.snoc_castSucc] using hI⟩
    · exact ⟨Fin.last n,by simpa only [Fin.snoc_last] using hLast⟩

theorem RawTupleSnoc.numeral_index_graph
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {n old v out : ℕ}
    {t : Fin n→ℕ}
    (h : RawTupleSnoc (rawMem E) old (nums n) (nums v) out)
    (oldRead : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i) (fun i=>nums (t i)) old) :
    ModelsIndexGraph (rawMem E) (fun i : Fin (n+1)=>nums i) (fun i=>nums ((Fin.snoc t v : Fin (n+1) → ℕ) i)) out := by
  have idx : Fin.snoc (fun i : Fin n=>nums i) (nums n) = fun i : Fin (n+1)=>nums i := by
    funext i
    refine Fin.lastCases ?_ (fun k=>?_ ) i <;> simp
  have vals : Fin.snoc (fun i : Fin n=>nums (t i)) (nums v) =
      (fun i : Fin (n+1)=>nums ((Fin.snoc t v : Fin (n+1) → ℕ) i)) := by
    funext i
    refine Fin.lastCases ?_ (fun k=>?_ ) i <;> simp
  rw [← idx,← vals]
  exact h.index_graph oldRead

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawTupleSnocF
#print axioms InvariantsUniversality.GregoryFragment.RawTupleSnoc.numeral_index_graph
