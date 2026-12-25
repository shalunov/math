import IUGregoryActualGammaOneBaireWitness
import IUGregoryActualGammaPhysicalInputTreeBank
import IUGregoryActualGammaLocalPacketBorel
import IUGregoryBorelExistingProperTarskiPacket
import IUGregoryBorelHCAuxiliaryAxioms
import IUGregoryActualGammaExternalCode

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

namespace RawGregoryOuterWitness

/-- The one literal root for both local syntax and the
old-model top truth row. This invokes exactly Relative's
native proper-table checker. -/
def TableChecks (q : RawGregoryOuterWitness) : Prop :=
  RawOmegaTableChecks q.ambient q.root q.parser q.lower q.upper q.lowerTruth q.upperTruth q.old

def Addresses (q : RawGregoryOuterWitness) (d : List ℕ→ℕ) : Prop :=
  RawGammaLiteralAddressPacket q.ambient.mem q.ambient.nums q.graph q.chart d

def PrintedAmbient (q : RawGregoryOuterWitness) : Prop :=
  RawAmbientChoice q.ambient.R ∧ RawAmbientEverySetCountable q.ambient.R q.ambient.omega

def AcceptAt (q : RawGregoryOuterWitness) (d : List ℕ→ℕ) : Prop :=
  (q.ambient.ExactNativeAxioms ∧ q.TableChecks) ∧ q.Addresses d ∧ q.PrintedAmbient

def properTables (q : RawGregoryOuterWitness) (h : q.TableChecks) :
    RawOmegaProperTables q.ambient q.root :=
  ⟨q.parser,h.1,q.lower,q.upper,q.lowerTruth,q.upperTruth,q.old,
    h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

def fromProperTables {C : RawOmegaRankCode} {root : ℕ}
    (T : RawOmegaProperTables C root) (graph : ℕ) (chart : List ℕ→ℕ) (aux : ℕ→ℕ) :
    RawGregoryOuterWitness :=
  ⟨C,graph,chart,T.parser,T.lower,T.upper,T.lowerTruth,T.upperTruth,T.old,aux⟩

theorem fromProperTables_acceptAt {C : RawOmegaRankCode} {root : ℕ}
    (T : RawOmegaProperTables C root) (native : C.ExactNativeAxioms)
    (graph : ℕ) (chart : List ℕ→ℕ) (aux : ℕ→ℕ) (d : List ℕ→ℕ)
    (sameRoot : chart []=root) (good : RawGammaLiteralAddressPacket C.mem C.nums graph chart d)
    (printed : RawAmbientChoice C.R ∧ RawAmbientEverySetCountable C.R C.omega) :
    (fromProperTables T graph chart aux).AcceptAt d := by
  cases sameRoot
  exact ⟨⟨native,T.checks⟩,good,printed⟩

theorem decoded_native_table_borel :
    MeasurableSet {w : Baire | (decode w).ambient.ExactNativeAxioms ∧ (decode w).TableChecks} := by
  apply rawOmegaNative_and_table_checks_borel (fun w : Baire=>(decode w).ambient)
    decode_ambient_measurable (fun w=>(decode w).root) (decode_chart_measurable [])
    (fun w=>(decode w).parser) decode_inst_measurable decode_conjunct_measurable
    (fun w=>(decode w).lower) (fun w=>(decode w).upper)
    (fun w=>(decode w).lowerTruth) (fun w=>(decode w).upperTruth) (fun w=>(decode w).old)
  · exact fun n i t=>RawBorelTest.measurable_prop_read (decode_lower_borel n i t)
  · exact fun n i t=>RawBorelTest.measurable_prop_read (decode_upper_borel n i t)
  · exact decode_lowerTruth_measurable
  · exact decode_upperTruth_measurable
  · exact decode_old_measurable

end RawGregoryOuterWitness

/-- A single Borel verifier over exactly the external literal input
code and one Baire witness. The genuine bank accompanies its
actual address code, but the validator queries the latter rather
than re-running the analytic source parser. -/
def actualGregoryOneBaireAcceptance : Set (ActualAnalyticGammaCode×Baire) :=
  {p | (RawGregoryOuterWitness.decode p.2).AcceptAt p.1.2 ∧
    RawGammaNumeralInputTree (RawGregoryOuterWitness.decode p.2).ambient
      ((RawGregoryOuterWitness.decode p.2).aux 0) p.1.1}

theorem actualGregoryOneBaireAcceptance_borel : MeasurableSet actualGregoryOneBaireAcceptance := by
  let q (z : ActualAnalyticGammaCode×Baire) := RawGregoryOuterWitness.decode z.2
  let h := RawGregoryOuterWitness.decode_ambient_measurable
  have table : MeasurableSet {z : ActualAnalyticGammaCode×Baire |
      (q z).ambient.ExactNativeAxioms ∧ (q z).TableChecks} :=
    RawGregoryOuterWitness.decoded_native_table_borel.preimage measurable_snd
  have addr : MeasurableSet {z : ActualAnalyticGammaCode×Baire |
      (q z).Addresses z.1.2} := by
    apply rawGammaLiteralAddressPacket_borel
    · exact fun i j=>(h.mem i j).comp measurable_snd
    · exact fun i=>(h.nums i).comp measurable_snd
    · exact RawGregoryOuterWitness.decode_graph_measurable.comp measurable_snd
    · exact fun w=>(RawGregoryOuterWitness.decode_chart_measurable w).comp measurable_snd
    · exact fun w=>(measurable_pi_apply w).comp (measurable_snd.comp measurable_fst)
  have printed : MeasurableSet {z : ActualAnalyticGammaCode×Baire | (q z).PrintedAmbient} :=
    (raw_choice_and_countability_borel (fun w : Baire=>(RawGregoryOuterWitness.decode w).ambient)
      RawGregoryOuterWitness.decode_ambient_measurable).preimage measurable_snd
  have ambient : RawOmegaRankCode.CoordinateRead (fun z : ActualAnalyticGammaCode×Baire=>(q z).ambient) :=
    ⟨fun i j=>(h.mem i j).comp measurable_snd,fun i=>(h.nums i).comp measurable_snd,
      h.omega.comp measurable_snd,fun i=>(h.rank i).comp measurable_snd,
      fun i j=>(h.rankLE i j).comp measurable_snd⟩
  have tree := rawGammaNumeralInputTree_borel (fun z : ActualAnalyticGammaCode×Baire=>(q z).ambient)
    ambient (fun z=>(q z).aux 0) ((RawGregoryOuterWitness.decode_aux_measurable 0).comp measurable_snd)
    (fun z=>z.1.1) (fun i=>(measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  exact (table.inter (addr.inter printed)).inter tree

/-- If the already-constructed true raw pair and true graph/chart
share the actual root, encode them as precisely one accepted real.
No Borel uniformization/selection is needed. -/
theorem actualGregoryOneBaireAcceptance_of_exact_data
    (index : ℕ→ForbiddenCylinder) (F : Set ForbiddenCylinder)
    {C : RawOmegaRankCode} {root : ℕ} (T : RawOmegaProperTables C root)
    (native : C.ExactNativeAxioms) (graph tree : ℕ) (chart : List ℕ→ℕ)
    (sameRoot : chart []=root)
    (good : RawGammaLiteralAddressPacket C.mem C.nums graph chart
      (fun w=>Formula.addressDigit w (analyticCommitmentSentence F)))
    (printed : RawAmbientChoice C.R ∧ RawAmbientEverySetCountable C.R C.omega)
    (treeExact : RawGammaNumeralInputTree C tree (fun j=>decide (index j∈F))) :
    ∃ w : Baire,(actualAnalyticGammaCode index F,w)∈actualGregoryOneBaireAcceptance := by
  let q := RawGregoryOuterWitness.fromProperTables T graph chart (fun _=>tree)
  refine ⟨q.encode,?_⟩
  change (RawGregoryOuterWitness.decode q.encode).AcceptAt
      (fun w=>Formula.addressDigit w (analyticCommitmentSentence F)) ∧
    RawGammaNumeralInputTree (RawGregoryOuterWitness.decode q.encode).ambient
      ((RawGregoryOuterWitness.decode q.encode).aux 0) (fun j=>decide (index j∈F))
  rw [q.decode_encode]
  exact ⟨RawGregoryOuterWitness.fromProperTables_acceptAt T native graph chart
    (fun _=>tree) _ sameRoot good printed,treeExact⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actualGregoryOneBaireAcceptance_borel
#print axioms InvariantsUniversality.GregoryFragment.actualGregoryOneBaireAcceptance_of_exact_data
