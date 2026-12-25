import IUGregoryActualIndexedSlotPreimages
import IUGregoryActualTaggedCanonicalMarkedSuite

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

private theorem relabel_four_exact {D : Type u} (R : D→D→Prop) {n : ℕ}
    (q : DeltaFormula 4) (a b c d : Fin n) (t : Fin n→D) :
    (q.relabelSlots ![a,b,c,d]).realize R t ↔ q.realize R ![t a,t b,t c,t d] := by
  rw [realize_relabelSlots]
  rw [show t ∘ (![a,b,c,d] : Fin 4→Fin n) = ![t a,t b,t c,t d] by
    funext j
    fin_cases j <;> rfl]

/-- Literal local matrix for moved roots. The actual index and the
new root are the same as in the moved pair row certified by the
already checked evidence packet. -/
def movedIndexedTheoryF (q : DeltaFormula 5) (run : DeltaFormula 4) : DeltaFormula 5 :=
  bindActualPair 1 (fun up tp packet=>
    (actualPair (up 4) (up 0) (up 2)).and
      ((indexedWitnessPreimageF q run).relabelSlots ![tp,packet,up 4,up 3]))

theorem realize_movedIndexedTheoryF {D : Type u} (R : D→D→Prop)
    (q : DeltaFormula 5) (run : DeltaFormula 4) (i param out evidence moved : D) :
    (movedIndexedTheoryF q run).realize R ![i,param,out,evidence,moved] ↔
      ∃ tp packet,ModelsSetPair R param tp packet ∧ ModelsSetPair R moved i out ∧
        ∃ old,ActualIndexedWitnessPreimage R q run tp packet moved old evidence := by
  unfold movedIndexedTheoryF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro _s tp _r packet
  simp only [DeltaFormula.realize,realize_actualPair,relabel_four_exact,Function.comp_apply,
    Fin.snoc_castSucc,Fin.snoc_last]
  exact and_congr_right' (realize_indexedWitnessPreimageF R q run tp packet moved evidence)

end DeltaFormula

namespace ActualOriginalIndexedTheory

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n J : ℕ}
    (T : ActualOriginalIndexedTheory (E:=E) nums B n J)

/-- Same indexed roots observed through one actual bounded
translation packet. The old roots remain witnesses of the matrix,
not a second chosen roster. -/
noncomputable def movedByActualPacket (run : DeltaFormula 4) (param packet : ℕ)
    (hParam : ModelsSetPair (rawMem E) param T.typeParam packet)
    (correct : ∀ i p y z out cert, rawMem E i J →
      T.q.realize (rawMem E) ![i,T.typeParam,p,y,z] →
      run.realize (rawMem E) ![packet,p,out,cert] →
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4)) :
    ActualOriginalIndexedTheory (E:=E) nums B n J where
  typeParam := param
  q := DeltaFormula.movedIndexedTheoryF T.q run
  typedMarked i hi out evidence moved found := by
    obtain ⟨tp,pack,hP,hMoved,old,j,out',p,y,z,cert,rest,hMoved',_,_,_,hQ,hRun⟩ :=
      (DeltaFormula.realize_movedIndexedTheoryF (rawMem E) T.q run i param out evidence moved).mp found
    obtain ⟨eTP,ePack⟩ := hParam.components_unique hP
    obtain ⟨eIndex,eOut⟩ := hMoved.components_unique hMoved'
    subst tp
    subst pack
    subst j
    subst out'
    exact correct i p y z out cert hi hQ hRun

theorem movedByActualPacket_roots (run : DeltaFormula 4) (param packet : ℕ)
    (hParam : ModelsSetPair (rawMem E) param T.typeParam packet)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (correct : ∀ i p y z out cert,rawMem E i J →
      T.q.realize (rawMem E) ![i,T.typeParam,p,y,z] →
      run.realize (rawMem E) ![packet,p,out,cert] →
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4))
    (i out : ℕ) :
    out ∈ (T.movedByActualPacket run param packet hParam correct).typeRoots i ↔
      ∃ p y z cert,T.q.realize (rawMem E) ![i,T.typeParam,p,y,z] ∧
        run.realize (rawMem E) ![packet,p,out,cert] := by
  change (∃ e m,(DeltaFormula.movedIndexedTheoryF T.q run).realize (rawMem E) ![i,param,out,e,m]) ↔ _
  constructor
  · rintro ⟨e,m,found⟩
    obtain ⟨tp,pack,hP,hMoved,old,j,out',p,y,z,cert,rest,hMoved',_,_,_,hQ,hRun⟩ :=
      (DeltaFormula.realize_movedIndexedTheoryF (rawMem E) T.q run i param out e m).mp found
    obtain ⟨eTP,ePack⟩ := hParam.components_unique hP
    obtain ⟨eIndex,eOut⟩ := hMoved.components_unique hMoved'
    subst tp
    subst pack
    subst j
    subst out'
    exact ⟨p,y,z,cert,hQ,hRun⟩
  · rintro ⟨p,y,z,cert,hQ,hRun⟩
    obtain ⟨m,hMoved⟩ := pair i out
    obtain ⟨old,hOld⟩ := pair i p
    obtain ⟨r4,h4⟩ := pair z cert
    obtain ⟨r3,h3⟩ := pair y r4
    obtain ⟨r2,h2⟩ := pair p r3
    obtain ⟨r1,h1⟩ := pair out r2
    obtain ⟨rest,hRest⟩ := pair i r1
    obtain ⟨e,hE⟩ := pair old rest
    refine ⟨e,m,(DeltaFormula.realize_movedIndexedTheoryF (rawMem E) T.q run i param out e m).mpr ?_⟩
    exact ⟨T.typeParam,packet,hParam,hMoved,old,i,out,p,y,z,cert,rest,hMoved,hOld,hE,
      ⟨r1,r2,r3,r4,hRest,h1,h2,h3,h4⟩,hQ,hRun⟩

end ActualOriginalIndexedTheory

namespace RawBank

/-- Transport saturation through an actual bounded witness matrix
with an exact original reading on the same assignment. The only
change of language is this provided decoded formula move. The
common-cut preimage is physically built, not an extra completeness
or arbitrary finite-local-satisfiability assumption. -/
theorem saturation_from_actual_bounded_witness_transport
    {D : Type} (source target : RelationTape D)
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary : ℕ}
    (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (sat : ∀ n J (U : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J),
      ∀ V : OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (originalMarkedSubformulaFragment wf parser H.nat_injective) n J U.typeRoots,
        V.Q.holds source)
    {n J : ℕ} (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (Q : OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots)
    (run : DeltaFormula 4) (packet : ℕ)
    (total : ∀ i p y z,rawMem E i J →
      T.q.realize (rawMem E) ![i,T.typeParam,p,y,z] →
      ∃ out cert,run.realize (rawMem E) ![packet,p,out,cert])
    (correct : ∀ i p y z out cert,rawMem E i J →
      T.q.realize (rawMem E) ![i,T.typeParam,p,y,z] →
      run.realize (rawMem E) ![packet,p,out,cert] →
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 out ∧
      B.UsesOnlySymbols (OriginalNumeralSymbol nums) (n+1) (out+4) ∧
      ∀ t : Fin (n+1)→D,
        (B.markedSelectedFormula wf nums (n+1) out).realize source t ↔
        (B.markedSelectedFormula wf nums (n+1) p).realize target t) :
    Q.Q.holds target := by
  let R := rawMem E
  obtain ⟨param,hParam⟩ := pair T.typeParam packet
  have typedMarked (i p y z out cert : ℕ) (hi : R i J)
      (hQ : T.q.realize R ![i,T.typeParam,p,y,z])
      (hRun : run.realize R ![packet,p,out,cert]) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 out ∧
        B.UsesOnlySymbols (OriginalNumeralSymbol nums) (n+1) (out+4) :=
    ⟨(correct i p y z out cert hi hQ hRun).1,(correct i p y z out cert hi hQ hRun).2.1⟩
  let U := T.movedByActualPacket run param packet hParam typedMarked
  have roots (i out : ℕ) : out∈U.typeRoots i ↔
      ∃ p y z cert,T.q.realize R ![i,T.typeParam,p,y,z] ∧
        run.realize R ![packet,p,out,cert] :=
    T.movedByActualPacket_roots run param packet hParam pair typedMarked i out
  obtain ⟨V⟩ := B.original_tagged_test_in_canonical_marked_fragment wf parser H
    tags hn hb hnb pair sep union U
  intro a localFinite
  have lifted (c : {x : ℕ // RawTaggedTypeCut R J U.typeRoots x}) :
      ∃ i b,∀ f∈V.Q.slices c i,f.realize source (Fin.snoc a b) := by
    have allowed (row : ℕ) (hRow : R row c.val) :
        ∃ i out p y z cert,ModelsSetPair R row i out ∧
          T.q.realize R ![i,T.typeParam,p,y,z] ∧
          run.realize R ![packet,p,out,cert] := by
      obtain ⟨i,out,_,mem,hPair⟩ := c.property row hRow
      obtain ⟨p,y,z,cert,hQ,hRun⟩ := (roots i out).mp mem
      exact ⟨i,out,p,y,z,cert,hPair,hQ,hRun⟩
    obtain ⟨cut,hUsed,hCover⟩ := collect_actual_indexed_witness_preimages R pair coll sep union
      T.q run T.typeParam packet c.val allowed
    have valid : RawTaggedTypeCut R J T.typeRoots cut := by
      intro old hOld
      obtain ⟨moved,e,hM,h⟩ := hUsed old hOld
      obtain ⟨i,out,p,y,z,cert,rest,hMoved,hPair,_,_,hQ,_⟩ := h
      obtain ⟨j,out',hj,_,hAt⟩ := c.property moved hM
      have eq := (hAt.components_unique hMoved).1
      subst j
      exact ⟨i,p,hj,⟨y,z,hQ⟩,hPair⟩
    let oldCut : {x : ℕ // RawTaggedTypeCut R J T.typeRoots x} := ⟨cut,valid⟩
    obtain ⟨i,b,hLocal⟩ := localFinite oldCut
    refine ⟨i,b,?_⟩
    intro f hf
    rw [V.slices_exact c i] at hf
    obtain ⟨out,⟨row,hRow,hAt⟩,rfl⟩ := hf
    obtain ⟨old,e,hOld,h⟩ := hCover row hRow
    obtain ⟨j,out',p,y,z,cert,rest,hMoved,hPair,_,_,hQ,hRun⟩ := h
    obtain ⟨ej,eo⟩ := hMoved.components_unique hAt
    subst j
    subst out'
    apply ((correct i.val p y z out cert i.property hQ hRun).2.2 _).mpr
    apply hLocal _
    rw [Q.slices_exact oldCut i]
    exact ⟨p,⟨old,hOld,hPair⟩,rfl⟩
  obtain ⟨i,b,success⟩ := sat _ _ U V a lifted
  refine ⟨i,b,?_⟩
  intro f hf
  rw [Q.types_exact i] at hf
  obtain ⟨p,⟨y,z,hQ⟩,rfl⟩ := hf
  obtain ⟨out,cert,hRun⟩ := total i.val p y z i.property hQ
  have mem := (roots i.val out).mpr ⟨p,y,z,cert,hQ,hRun⟩
  apply ((correct i.val p y z out cert i.property hQ hRun).2.2 _).mp
  apply success _
  rw [V.types_exact i]
  exact ⟨out,mem,rfl⟩

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_movedIndexedTheoryF
#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalIndexedTheory.movedByActualPacket_roots
#print axioms InvariantsUniversality.GregoryFragment.RawBank.saturation_from_actual_bounded_witness_transport
