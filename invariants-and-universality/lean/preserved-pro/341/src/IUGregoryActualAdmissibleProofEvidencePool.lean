import IUGregoryActualAdmissibleSeedAxiomInference
import IUGregoryActualPairPacketProjection

universe poolD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- Read only the target-axiom payload of one actual proof node.
The sign and assignment are fixed; the two bounded input witnesses
are the ones literally stored in its evidence. -/
def RawTargetLeafReads {D : Type poolD} (R : D→D→Prop)
    (Q : D→D→D→Prop) (no args evidence root : D) : Prop :=
  ∃ row tail y z packet,ModelsSetPair R evidence row tail ∧ ModelsSetPair R tail y z ∧
    ModelsSetPair R row no packet ∧ ModelsSetPair R packet root args ∧ Q root y z

theorem RawAdmittedSeedClash.actual_target_leaf_read
    {D : Type poolD} {R : D→D→Prop} {Q : D→D→D→Prop}
    {no args ctx evidence : D} (h : RawAdmittedSeedClash R Q no args ctx evidence) :
    ∃ p row packet, R row ctx ∧ ModelsSetPair R row no packet ∧ ModelsSetPair R packet p args ∧
      RawTargetLeafReads R Q no args evidence p := by
  obtain ⟨row,tail,p,y,z,he,ht,hi,packet,hr,hp,hq⟩ := h
  exact ⟨p,row,packet,hi,hr,hp,row,tail,y,z,packet,he,ht,hr,hp,hq⟩

/-- Produce two actual sets: all possible node evidence values
and a containing pool for formula roots of target-leaf-shaped
evidence. Each stage is an exact bounded pair projection. No
rank computation or transitive closure of the raw ambient is used. -/
theorem actual_proof_evidence_and_leaf_root_pools
    {D : Type poolD} (R : D→D→Prop) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R) (envelope : D) :
    ∃ evidencePool rootPool,
      (∀ node j e c,R node envelope→RawProofNode R node j e c→R e evidencePool) ∧
      ∀ (Q : D→D→D→Prop) no args e p,R e evidencePool →
        RawTargetLeafReads R Q no args e p→R p rootPool := by
  obtain ⟨payloads,payloadRead⟩ := actual_pair_second_projection_of_separation R sep union envelope
  obtain ⟨evidencePool,evidenceRead⟩ := actual_pair_first_projection_of_separation R sep union payloads
  obtain ⟨rows,rowRead⟩ := actual_pair_first_projection_of_separation R sep union evidencePool
  obtain ⟨packets,packetRead⟩ := actual_pair_second_projection_of_separation R sep union rows
  obtain ⟨roots,rootRead⟩ := actual_pair_first_projection_of_separation R sep union packets
  refine ⟨evidencePool,roots,?_,?_⟩
  · intro node j e c hNode h
    obtain ⟨payload,hNodePair,hPayload⟩ := h
    exact (evidenceRead e).mpr ⟨payload,(payloadRead payload).mpr ⟨node,hNode,j,hNodePair⟩,c,hPayload⟩
  · intro Q no args e p he h
    obtain ⟨row,tail,_,_,packet,hRow,_,hPacket,hRoot,_⟩ := h
    have rowIn := (rowRead row).mpr ⟨e,he,tail,hRow⟩
    have packetIn := (packetRead packet).mpr ⟨row,rowIn,no,hPacket⟩
    exact (rootRead p).mpr ⟨packet,packetIn,args,hRoot⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_proof_evidence_and_leaf_root_pools
