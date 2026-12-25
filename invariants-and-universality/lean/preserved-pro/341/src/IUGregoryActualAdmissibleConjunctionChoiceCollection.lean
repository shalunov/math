import IUGregoryActualAdmissibleProofChoicePacket
import IUGregoryActualPairPacketProjection
import IUGregoryActualAdmissibleConjunctionInference

universe collD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- One actual collection builds the three coherent projections for
a negative conjunction: child proof roots, their full envelopes and
the actual named child occurrence packets. No externally chosen
countable list is passed as an element of the admissible ambient. -/
theorem actual_collect_conjunction_proof_choices
    {D : Type collD} (R : D→D→Prop) (coll : CollectsBoundedOverTuple R)
    (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    (m : ℕ) (check : DeltaFormula (m+2)) (parameters : Fin m→D)
    (rule : D→D→D→Prop) (body ctx sign args : D)
    (all : ∀ i,R i body→∃ cert,check.realize R (Fin.append parameters ![i,cert]))
    (read : ∀ i cert,R i body→check.realize R (Fin.append parameters ![i,cert]) →
      RawProofAtChoice R rule ctx sign args i cert) :
    ∃ children pool bank,
      (∀ envelope,R envelope pool→RawProofEnvelope R rule envelope) ∧
      (∀ root,R root children→∃ envelope,R envelope pool ∧ R root envelope) ∧
      (∀ i,R i body→∃ selected,R selected bank ∧ ModelsSetPair R selected i args ∧
        RawSignedCaseChild R ctx sign selected children) ∧
      ∀ selected,R selected bank→∃ i,R i body ∧ ModelsSetPair R selected i args := by
  obtain ⟨packets,covered,valid⟩ :=
    collects_strongly_bounded_tuple_of_collection_and_separation R coll sep m check parameters body all
  obtain ⟨children,hChildren⟩ := actual_pair_first_projection_of_separation R sep union packets
  obtain ⟨tails,hTails⟩ := actual_pair_second_projection_of_separation R sep union packets
  obtain ⟨pool,hPool⟩ := actual_pair_first_projection_of_separation R sep union tails
  obtain ⟨bank,hBank⟩ := actual_pair_second_projection_of_separation R sep union tails
  have atTail (cert root tail : D) (inPackets : R cert packets) (hP : ModelsSetPair R cert root tail) :
      ∃ i envelope selected earlier payload,R i body ∧
        ModelsSetPair R tail envelope selected ∧ ModelsSetPair R selected i args ∧
        R root envelope ∧ RawProofEnvelope R rule envelope ∧
        ModelsSetPair R root earlier payload ∧
        ∀ row,R row earlier→R row ctx ∨ ModelsSetPair R row sign selected := by
    obtain ⟨i,hi,hCheck⟩ := valid cert inPackets
    obtain ⟨r,t,e,s,j,p,hrt,ht,hs,hr,rd,hj,sub⟩ := read i cert hi hCheck
    obtain ⟨rfl,rfl⟩ := hrt.components_unique hP
    exact ⟨i,e,s,j,p,hi,ht,hs,hr,rd,hj,sub⟩
  refine ⟨children,pool,bank,?_,?_,?_,?_⟩
  · intro e inPool
    obtain ⟨tail,inTails,s,ht⟩ := (hPool e).mp inPool
    obtain ⟨cert,inPackets,root,hP⟩ := (hTails tail).mp inTails
    obtain ⟨_,e',s',_,_,_,ht',_,_,tree,_,_⟩ := atTail cert root tail inPackets hP
    have eq : e'=e := (ht'.components_unique ht).1
    exact eq ▸ tree
  · intro root inChildren
    obtain ⟨cert,inPackets,tail,hP⟩ := (hChildren root).mp inChildren
    obtain ⟨_,envelope,selected,_,_,_,ht,_,hRoot,_,_,_⟩ := atTail cert root tail inPackets hP
    have htails : R tail tails := (hTails tail).mpr ⟨cert,inPackets,root,hP⟩
    exact ⟨envelope,(hPool envelope).mpr ⟨tail,htails,selected,ht⟩,hRoot⟩
  · intro i hi
    obtain ⟨cert,inPackets,hCheck⟩ := covered i hi
    obtain ⟨root,tail,envelope,selected,earlier,payload,hP,ht,hs,_,_,hj,sub⟩ :=
      read i cert hi hCheck
    have htIn : R tail tails := (hTails tail).mpr ⟨cert,inPackets,root,hP⟩
    have hChild : R root children := (hChildren root).mpr ⟨cert,inPackets,tail,hP⟩
    exact ⟨selected,(hBank selected).mpr ⟨tail,htIn,envelope,ht⟩,hs,root,earlier,payload,hChild,hj,sub⟩
  · intro selected hs
    obtain ⟨tail,hTail,envelope,hPair⟩ := (hBank selected).mp hs
    obtain ⟨cert,inPackets,root,hP⟩ := (hTails tail).mp hTail
    obtain ⟨i,e,s,_,_,hi,ht,stamp,_,_,_,_⟩ := atTail cert root tail inPackets hP
    have eq : s=selected := (ht.components_unique hPair).2
    exact ⟨i,hi,eq ▸ stamp⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_collect_conjunction_proof_choices
