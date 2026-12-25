import IUGregoryActualLiteralValueListSectionTree
import IUGregoryActualOriginalComparisonGraph
import IUGregoryActualUniformClosedComparisonBanks
import Mathlib.Tactic.Push

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory Topology
open scoped Classical Topology
open InvariantsUniversality.GregoryFragment.ClosedCodeWitness
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard

theorem avoidsForbidden_finite (F : Set ForbiddenCylinder) :
    HasFiniteObstructions (AvoidsForbidden F) := by
  intro x w bad
  unfold AvoidsForbidden at bad
  push Not at bad
  obtain ⟨b,hb,hit⟩ := bad
  refine ⟨b.width,?_⟩
  intro y v same hp
  exact hp b hb
    ⟨fun i j=>(same.1 i.val i.isLt j.val j.isLt).symm.trans (hit.1 i j),
      fun i=>(same.2 i.val i.isLt).symm.trans (hit.2 i)⟩

def literalOriginalSectionTree (F : Set ForbiddenCylinder) : ValueList→RootedTree :=
  literalSectionTree (R:={p : ValueList×Baire | AvoidsForbidden F p.1 p.2})

theorem literalOriginalSectionTree_branch_iff (F : Set ForbiddenCylinder) (q : ValueList) (w : Baire) :
    Branch (literalOriginalSectionTree F q) w↔AvoidsForbidden F q w :=
  literalSectionTree_branch_iff (isClosed_of_finite_obstructions (avoidsForbidden_finite F)) q w

def originalComparisonBank (F : Set ForbiddenCylinder) (a : Baire) : Set ForbiddenCylinder :=
  uniformForbiddenBank (actualComparisonMapGraph (literalOriginalSectionTree F)) a

theorem originalComparisonBank_exact (F : Set ForbiddenCylinder) (a : Baire)
    (q : ValueList) (w : Baire) :
    AvoidsForbidden (originalComparisonBank F a) q w↔
      RootMap (sourceTreeFromTape a) (literalOriginalSectionTree F q) (decodeMap w) :=
  uniformForbiddenBank_exact (actualComparisonMapGraph_closed _
    (literalSectionTree_node_clopen (R:={p : ValueList×Baire | AvoidsForbidden F p.1 p.2}))) a q w

theorem originalComparisonBank_mem_open (F : Set ForbiddenCylinder) (b : ForbiddenCylinder) :
    IsOpen {a | b∈originalComparisonBank F a} :=
  uniformForbiddenBank_mem_open (actualComparisonMapGraph (literalOriginalSectionTree F)) b

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.originalComparisonBank_exact
