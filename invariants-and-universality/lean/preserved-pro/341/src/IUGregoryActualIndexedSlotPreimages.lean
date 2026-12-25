import IUGregoryActualPairPacketProjection
import IUGregoryActualOriginalIndexedTheoryData
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Real raw payload, represented by nested actual Kuratowski pairs.
No finite-tuple graph or external sequence is taken as an A object. -/
def ActualIndexedWitnessPayload {D : Type u} (R : D→D→Prop)
    (rest i out p y z cert : D) : Prop :=
  ∃ r1 r2 r3 r4,
    ModelsSetPair R rest i r1 ∧ ModelsSetPair R r1 out r2 ∧ ModelsSetPair R r2 p r3 ∧
      ModelsSetPair R r3 y r4 ∧ ModelsSetPair R r4 z cert

def ActualIndexedWitnessPreimage {D : Type u} (R : D→D→Prop)
    (q : DeltaFormula 5) (run : DeltaFormula 4)
    (tp packet moved old evidence : D) : Prop :=
  ∃ i out p y z cert rest,
    ModelsSetPair R moved i out ∧ ModelsSetPair R old i p ∧
    ModelsSetPair R evidence old rest ∧ ActualIndexedWitnessPayload R rest i out p y z cert ∧
    q.realize R ![i,tp,p,y,z] ∧ run.realize R ![packet,p,out,cert]

namespace DeltaFormula

private def placeFive {n : ℕ} (q : DeltaFormula 5) (a b c d e : Fin n) : DeltaFormula n :=
  q.relabelSlots ![a,b,c,d,e]

private def placeFour {n : ℕ} (q : DeltaFormula 4) (a b c d : Fin n) : DeltaFormula n :=
  q.relabelSlots ![a,b,c,d]

private theorem realize_placeFive {D : Type u} (R : D→D→Prop) {n : ℕ}
    (q : DeltaFormula 5) (a b c d e : Fin n) (t : Fin n→D) :
    (placeFive q a b c d e).realize R t ↔ q.realize R ![t a,t b,t c,t d,t e] := by
  rw [placeFive,realize_relabelSlots]
  rw [show t ∘ (![a,b,c,d,e] : Fin 5→Fin n)= ![t a,t b,t c,t d,t e] by
    funext j
    fin_cases j <;> rfl]

private theorem realize_placeFour {D : Type u} (R : D→D→Prop) {n : ℕ}
    (q : DeltaFormula 4) (a b c d : Fin n) (t : Fin n→D) :
    (placeFour q a b c d).realize R t ↔ q.realize R ![t a,t b,t c,t d] := by
  rw [placeFour,realize_relabelSlots]
  rw [show t ∘ (![a,b,c,d] : Fin 4→Fin n)= ![t a,t b,t c,t d] by
    funext j
    fin_cases j <;> rfl]

/-- The exact bounded test on a moved row and an actual evidence
packet. Slots are source parameter, translation packet, moved row,
evidence. The evidence's first component will be the actual old row. -/
def indexedWitnessPreimageF (q : DeltaFormula 5) (run : DeltaFormula 4) : DeltaFormula 4 :=
  bindActualPair 3 (fun a old rest=>
    bindActualPair rest (fun b i r1=>
      bindActualPair r1 (fun c out r2=>
        bindActualPair r2 (fun d p r3=>
          bindActualPair r3 (fun e y r4=>
            bindActualPair r4 (fun f z cert=>
              let root := f∘e∘d∘c∘b∘a
              let i' := (f∘e∘d∘c) i
              let out' := (f∘e∘d) out
              let p' := (f∘e) p
              (actualPair (root 2) i' out').and
                ((actualPair ((f∘e∘d∘c∘b) old) i' p').and
                  ((placeFive q i' (root 0) p' (f y) z).and
                    (placeFour run (root 1) p' out' cert)))))))))

theorem realize_indexedWitnessPreimageF {D : Type u} (R : D→D→Prop)
    (q : DeltaFormula 5) (run : DeltaFormula 4) (tp packet moved evidence : D) :
    (indexedWitnessPreimageF q run).realize R ![tp,packet,moved,evidence] ↔
      ∃ old,ActualIndexedWitnessPreimage R q run tp packet moved old evidence := by
  have exposed :
      (indexedWitnessPreimageF q run).realize R ![tp,packet,moved,evidence] ↔
      ∃ old rest,ModelsSetPair R evidence old rest ∧
        ∃ i r1,ModelsSetPair R rest i r1 ∧
        ∃ out r2,ModelsSetPair R r1 out r2 ∧
        ∃ p r3,ModelsSetPair R r2 p r3 ∧
        ∃ y r4,ModelsSetPair R r3 y r4 ∧
        ∃ z cert,ModelsSetPair R r4 z cert ∧
          ModelsSetPair R moved i out ∧ ModelsSetPair R old i p ∧
          q.realize R ![i,tp,p,y,z] ∧ run.realize R ![packet,p,out,cert] := by
    unfold indexedWitnessPreimageF
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro _s old _r rest
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro _s i _r r1
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro _s out _r r2
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro _s p _r r3
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro _s y _r r4
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro _s z _r cert
    simp only [DeltaFormula.realize,realize_actualPair,realize_placeFive,realize_placeFour,
      Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last] <;> rfl
  rw [exposed]
  constructor
  · rintro ⟨old,rest,hOuter,i,r1,h1,out,r2,h2,p,r3,h3,y,r4,h4,z,cert,h5,
      hMoved,hOld,hQ,hRun⟩
    exact ⟨old,i,out,p,y,z,cert,rest,hMoved,hOld,hOuter,⟨r1,r2,r3,r4,h1,h2,h3,h4,h5⟩,hQ,hRun⟩
  · rintro ⟨old,i,out,p,y,z,cert,rest,hMoved,hOld,hOuter,⟨r1,r2,r3,r4,h1,h2,h3,h4,h5⟩,hQ,hRun⟩
    exact ⟨old,rest,hOuter,i,r1,h1,out,r2,h2,p,r3,h3,y,r4,h4,z,cert,h5,hMoved,hOld,hQ,hRun⟩

end DeltaFormula

/-- The actual indexed transport's common preimage cut, in the
signature consumed by the upper and pure-erasure transfer proofs.
Every output row has bounded original evidence and every actual
moved row has a remembered old preimage in this same cut. -/
theorem collect_actual_indexed_witness_preimages {D : Type u}
    (R : D→D→Prop) (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R) (q : DeltaFormula 5) (run : DeltaFormula 4)
    (tp packet source : D)
    (allowed : ∀ moved,R moved source →
      ∃ i out p y z cert,ModelsSetPair R moved i out ∧
        q.realize R ![i,tp,p,y,z] ∧ run.realize R ![packet,p,out,cert]) :
    ∃ cut,
      (∀ old,R old cut→∃ moved evidence,R moved source ∧
        ActualIndexedWitnessPreimage R q run tp packet moved old evidence) ∧
      ∀ moved,R moved source→∃ old evidence,R old cut ∧
        ActualIndexedWitnessPreimage R q run tp packet moved old evidence := by
  let matrix := DeltaFormula.indexedWitnessPreimageF q run
  let params : Fin 2→D := ![tp,packet]
  have expand (moved evidence : D) :
      matrix.realize R (Fin.append params ![moved,evidence]) ↔
        ∃ old,ActualIndexedWitnessPreimage R q run tp packet moved old evidence := by
    have slots : Fin.append params ![moved,evidence]= ![tp,packet,moved,evidence] := by
      funext j
      fin_cases j <;> rfl
    rw [slots]
    exact DeltaFormula.realize_indexedWitnessPreimageF R q run tp packet moved evidence
  have cover (moved : D) (hm : R moved source) :
      ∃ evidence,matrix.realize R (Fin.append params ![moved,evidence]) := by
    obtain ⟨i,out,p,y,z,cert,hMoved,hQ,hRun⟩ := allowed moved hm
    obtain ⟨old,hOld⟩ := pair i p
    obtain ⟨r4,h4⟩ := pair z cert
    obtain ⟨r3,h3⟩ := pair y r4
    obtain ⟨r2,h2⟩ := pair p r3
    obtain ⟨r1,h1⟩ := pair out r2
    obtain ⟨rest,hRest⟩ := pair i r1
    obtain ⟨evidence,hOuter⟩ := pair old rest
    exact ⟨evidence,(expand moved evidence).mpr
      ⟨old,i,out,p,y,z,cert,rest,hMoved,hOld,hOuter,⟨r1,r2,r3,r4,hRest,h1,h2,h3,h4⟩,hQ,hRun⟩⟩
  have unpack (moved evidence : D)
      (h : matrix.realize R (Fin.append params ![moved,evidence])) :
      ∃ old rest,ModelsSetPair R evidence old rest := by
    obtain ⟨old,i,out,p,y,z,cert,rest,_,_,hOuter,_,_,_⟩ := (expand moved evidence).mp h
    exact ⟨old,rest,hOuter⟩
  obtain ⟨cut,sound,complete⟩ :=
    actual_bounded_pair_packet_collection R coll sep union 2 matrix params source cover unpack
  have read (moved evidence old tail : D)
      (h : matrix.realize R (Fin.append params ![moved,evidence]))
      (outer : ModelsSetPair R evidence old tail) :
      ActualIndexedWitnessPreimage R q run tp packet moved old evidence := by
    obtain ⟨old',i,out,p,y,z,cert,rest,hMoved,hOld,hOuter,hPayload,hQ,hRun⟩ :=
      (expand moved evidence).mp h
    have eo := (outer.components_unique hOuter).1
    subst old'
    exact ⟨i,out,p,y,z,cert,rest,hMoved,hOld,hOuter,hPayload,hQ,hRun⟩
  refine ⟨cut,?_,?_⟩
  · intro old ho
    obtain ⟨moved,evidence,tail,hm,h,hOuter⟩ := sound old ho
    exact ⟨moved,evidence,hm,read moved evidence old tail h hOuter⟩
  · intro moved hm
    obtain ⟨old,evidence,tail,ho,h,hOuter⟩ := complete moved hm
    exact ⟨old,evidence,ho,read moved evidence old tail h hOuter⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_indexedWitnessPreimageF
#print axioms InvariantsUniversality.GregoryFragment.collect_actual_indexed_witness_preimages
