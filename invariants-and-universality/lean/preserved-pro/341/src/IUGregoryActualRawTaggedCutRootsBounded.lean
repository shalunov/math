import IUGregoryActualDeltaBindPairStock
import IUGregoryActualTaggedCanonicalMarkedSuite

open Function
universe tagD

namespace InvariantsUniversality.GregoryFragment.DeltaFormula

/-- Verify a complete slice of an actual raw tagged cut, with no
extra root and no omitted root. The reverse bounded clause searches
only the actual cut and the two canonical components of each row. -/
def rawTaggedCutRootsF {n : ℕ} (cut index roots : Fin n) : DeltaFormula n :=
  (bAll roots fun up p => bExists (up cut) fun lift row=>
    actualPair row (lift (up index)) (lift p)).and
  ((bExists cut fun up row =>
    bindActualPair row fun lift a p =>
      (DeltaFormula.equal a (lift (up index))).and
        (DeltaFormula.mem p (lift (up roots))).neg).neg)

private theorem rawTaggedCutOmission_exact
    {D : Type tagD} (R : D→D→Prop) {n : ℕ} (index roots : Fin n)
    (v : Fin n→D) (row : D) :
    (bindActualPair (Fin.last n) (fun lift a p =>
      (DeltaFormula.equal a (lift (Fin.castSucc index))).and
        (DeltaFormula.mem p (lift (Fin.castSucc roots))).neg)).realize R (Fin.snoc v row) ↔
      ∃ p,ModelsSetPair R row (v index) p ∧ ¬ R p (v roots) := by
  let code : DeltaFormula (n+1) :=
    bindActualPair (Fin.last n) fun lift a p =>
      (DeltaFormula.equal a (lift (Fin.castSucc index))).and
        (DeltaFormula.mem p (lift (Fin.castSucc roots))).neg
  have looked : code.realize R (Fin.snoc v row) ↔
      ∃ a p,ModelsSetPair R row a p ∧ a=v index ∧ ¬ R p (v roots) := by
    unfold code
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun a p=>a=v index ∧ ¬ R p (v roots)) ?_).trans (by simp only [Fin.snoc_last])
    intro s a t p
    simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
  change code.realize R (Fin.snoc v row) ↔ _
  rw [looked]
  constructor
  · rintro ⟨a,p,h,rfl,hp⟩
    exact ⟨p,h,hp⟩
  · rintro ⟨p,h,hp⟩
    exact ⟨v index,p,h,rfl,hp⟩

theorem realize_rawTaggedCutRootsF
    {D : Type tagD} (R : D→D→Prop) {n : ℕ} (cut index roots : Fin n) (v : Fin n→D) :
    (rawTaggedCutRootsF cut index roots).realize R v ↔
      ∀ p,R p (v roots)↔∃ row,R row (v cut) ∧ ModelsSetPair R row (v index) p := by
  classical
  simp only [rawTaggedCutRootsF,DeltaFormula.realize,realize_bAll,realize_bExists,
    realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last,rawTaggedCutOmission_exact]
  constructor
  · rintro ⟨sound,noMissing⟩ p
    refine ⟨sound p,?_⟩
    rintro ⟨row,hr,hPair⟩
    by_contra absent
    exact noMissing ⟨row,hr,p,hPair,absent⟩
  · intro read
    refine ⟨fun p=>(read p).mp,?_⟩
    rintro ⟨row,hr,p,hPair,absent⟩
    exact absent ((read p).mpr ⟨row,hr,hPair⟩)

theorem actual_rawTaggedCutRoots_bounded_exists
    {E : ℕ→ℕ→Bool} (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (cut index : ℕ) :
    ∃ roots,(rawTaggedCutRootsF (n:=3) 0 1 2).realize (rawMem E) ![cut,index,roots] := by
  obtain ⟨roots,read⟩ := actual_tagged_cut_roots_in_model sep union cut index
  refine ⟨roots,(realize_rawTaggedCutRootsF (rawMem E) 0 1 2
    (![cut,index,roots] : Fin 3→ℕ)).mpr ?_⟩
  exact read

end InvariantsUniversality.GregoryFragment.DeltaFormula

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawTaggedCutRootsF
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.actual_rawTaggedCutRoots_bounded_exists
