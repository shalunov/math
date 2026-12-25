import IUGregoryActualOriginalIndexedTheoryData
import IUGregoryActualPairPacketProjection
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

private theorem readPackedFive {D : Type u} (R : D→D→Prop) {n : ℕ}
    (q : DeltaFormula 5) (a b c d e : Fin n) (t : Fin n→D) :
    (q.relabelSlots ![a,b,c,d,e]).realize R t ↔ q.realize R ![t a,t b,t c,t d,t e] := by
  rw [realize_relabelSlots]
  rw [show t ∘ (![a,b,c,d,e] : Fin 5→Fin n) = ![t a,t b,t c,t d,t e] by
    funext i
    fin_cases i <;> simp [Function.comp_apply]]

/-- One genuine witness for selection of a single raw root from a
given actual index. The old five-slot type checker is read on
the still-present root, not on an externally enumerated formula. -/
def selectIndexedRootEvidenceF (q : DeltaFormula 5) : DeltaFormula 3 :=
  bindActualPair 2 (fun up row rest=>
    bindActualPair row (fun lift i p=>
      ((DeltaFormula.equal i (lift (up 1))).and
        (bindActualPair (lift rest) (fun rr a b=>
          q.relabelSlots ![rr i,((rr ∘ lift ∘ up) 0),rr p,a,b])))))

theorem realize_selectIndexedRootEvidenceF {D : Type u} (R : D→D→Prop)
    (q : DeltaFormula 5) (param index evidence : D) :
    (selectIndexedRootEvidenceF q).realize R ![param,index,evidence] ↔
      ∃ row rest p a b,ModelsSetPair R evidence row rest ∧
        ModelsSetPair R row index p ∧ ModelsSetPair R rest a b ∧
          q.realize R ![index,param,p,a,b] := by
  unfold selectIndexedRootEvidenceF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun row rest=>
    ∃ p a b,ModelsSetPair R row index p ∧ ModelsSetPair R rest a b ∧
      q.realize R ![index,param,p,a,b]) ?_).trans ?_
  · intro ss row rr rest
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun i p=>
      i=index ∧ ∃ a b,ModelsSetPair R rest a b ∧ q.realize R ![i,param,p,a,b]) ?_).trans ?_
    · intro ss' i rr' p
      simp only [DeltaFormula.realize,Fin.snoc_last,Fin.snoc_castSucc]
      refine and_congr_right' ?_
      refine (realize_bindActualPair_of_exactRead R _ _ _ (fun a b=>
        q.realize R ![i,param,p,a,b]) ?_).trans ?_
      · intro ss'' a rr'' b
        simp only [readPackedFive,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
        rfl
      · simp only [Fin.snoc_castSucc,Fin.snoc_last]
    · simp only [Fin.snoc_castSucc,Fin.snoc_last]
      constructor
      · rintro ⟨i,p,hRow,rfl,a,b,hRest,hQ⟩
        exact ⟨p,a,b,hRow,hRest,hQ⟩
      · rintro ⟨p,a,b,hRow,hRest,hQ⟩
        exact ⟨index,p,hRow,rfl,a,b,hRest,hQ⟩
  · constructor
    · rintro ⟨row,rest,hE,p,a,b,hRow,hRest,hQ⟩
      exact ⟨row,rest,p,a,b,hE,hRow,hRest,hQ⟩
    · rintro ⟨row,rest,p,a,b,hE,hRow,hRest,hQ⟩
      exact ⟨row,rest,hE,p,a,b,hRow,hRest,hQ⟩

end DeltaFormula

/-- Collect one actual tagged root per actual index, from a single
literal covered bounded indexed type bank. All selected rows are
true members of the bank, with their original index. No selection
of external formula indices is stored or assumed in the model. -/
theorem ActualOriginalIndexedTheory.actual_collect_one_root_per_index
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n J : ℕ}
    (T : ActualOriginalIndexedTheory (E:=E) nums B n J)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E))
    (enough : ∀ i,rawMem E i J→∃ p,p∈T.typeRoots i) :
    ∃ cut,RawTaggedTypeCut (rawMem E) J T.typeRoots cut ∧
      ∀ i,rawMem E i J→∃ p row,rawMem E row cut ∧
        p∈T.typeRoots i ∧ ModelsSetPair (rawMem E) row i p := by
  let R := rawMem E
  let q := DeltaFormula.selectIndexedRootEvidenceF T.q
  have read (i ev : ℕ) : q.realize R (Fin.append (![T.typeParam] : Fin 1→ℕ) ![i,ev]) ↔
      ∃ row rest p a b,ModelsSetPair R ev row rest ∧ ModelsSetPair R row i p ∧
        ModelsSetPair R rest a b ∧ T.q.realize R ![i,T.typeParam,p,a,b] := by
    have e : Fin.append (![T.typeParam] : Fin 1→ℕ) ![i,ev] = ![T.typeParam,i,ev] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact DeltaFormula.realize_selectIndexedRootEvidenceF R T.q T.typeParam i ev
  have cover (i : ℕ) (hi : R i J) :
      ∃ ev,q.realize R (Fin.append (![T.typeParam] : Fin 1→ℕ) ![i,ev]) := by
    obtain ⟨p,a,b,hQ⟩ := enough i hi
    obtain ⟨row,hRow⟩ := pair i p
    obtain ⟨rest,hRest⟩ := pair a b
    obtain ⟨ev,hE⟩ := pair row rest
    exact ⟨ev,(read i ev).mpr ⟨row,rest,p,a,b,hE,hRow,hRest,hQ⟩⟩
  have split (i ev : ℕ) (h : q.realize R (Fin.append (![T.typeParam] : Fin 1→ℕ) ![i,ev])) :
      ∃ row rest,ModelsSetPair R ev row rest := by
    obtain ⟨row,rest,_,_,_,hE,_,_,_⟩ := (read i ev).mp h
    exact ⟨row,rest,hE⟩
  obtain ⟨cut,only,each⟩ := actual_bounded_pair_packet_collection R coll sep union 1
    q ![T.typeParam] J cover split
  refine ⟨cut,?_ ,?_⟩
  · intro row hRow
    obtain ⟨i,ev,rest,hi,hQ,hE⟩ := only row hRow
    obtain ⟨row',rest',p,a,b,hE',hR,_,hType⟩ := (read i ev).mp hQ
    have eq := (hE.components_unique hE').1
    exact ⟨i,p,hi,⟨a,b,hType⟩,eq.symm ▸ hR⟩
  · intro i hi
    obtain ⟨row,ev,rest,hRow,hQ,hE⟩ := each i hi
    obtain ⟨row',rest',p,a,b,hE',hR,_,hType⟩ := (read i ev).mp hQ
    have eq := (hE.components_unique hE').1
    exact ⟨p,row,hRow,⟨a,b,hType⟩,eq.symm ▸ hR⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalIndexedTheory.actual_collect_one_root_per_index
