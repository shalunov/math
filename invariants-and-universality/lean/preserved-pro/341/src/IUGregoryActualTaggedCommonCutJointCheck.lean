import IUGregoryActualRawTaggedNegCheckPacket
import IUGregoryActualTaggedCutCheckOfFormed
import IUGregoryActualFormedMarkedOriginalNotAnd
import IUGregoryActualPairPacketProjection
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe jointD

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- One actual original marked formula tests whether some true index
and one name realize the entire selected slice. The index and cut are
the literal incoming raw objects. Construct each negated check by a
bounded program, collect its physical root, and then negate the
conjunction of those collected negations. No external enumeration of
the index set is supplied to the admissible ambient. -/
theorem original_tagged_common_cut_joint_check
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega n J : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (Q : OriginalTaggedTestRead.{jointD} (E:=E) B wf nums
      (originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots)
    (c : {x : ℕ // RawTaggedTypeCut (rawMem E) J T.typeRoots x}) :
    ∃ check∈(originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n,
      ∀ (D : Type jointD) (I : RelationTape D) (t : Fin n→D),
        check.realize I t ↔
          ∃ (i : {x : ℕ // rawMem E x J}), ∃ a,
            ∀ p∈Q.Q.slices c i,p.realize I (Fin.snoc t a) := by
  let R := rawMem E
  let par : Fin 4→ℕ := ![nums 1,nums 2,nums 3,c.val]
  let q : DeltaFormula 6 := DeltaFormula.rawTaggedNegCheckPacketF 0 1 2 3 4 5
  have read (i packet : ℕ) :
      q.realize R (Fin.append par ![i,packet]) ↔
        RawTaggedNegCheckPacket R (nums 1) (nums 2) (nums 3) c.val i packet := by
    have args : Fin.append par ![i,packet]=(![nums 1,nums 2,nums 3,c.val,i,packet] : Fin 6→ℕ) := by
      funext j
      fin_cases j <;> rfl
    rw [args]
    exact DeltaFormula.realize_rawTaggedNegCheckPacketF R 0 1 2 3 4 5 _
  have cover (i : ℕ) (_ : R i J) : ∃ packet,q.realize R (Fin.append par ![i,packet]) := by
    obtain ⟨packet,hPacket⟩ := actual_rawTaggedNegCheckPacket_exists pair sep union
      (nums 1) (nums 2) (nums 3) c.val i
    exact ⟨packet,(read i packet).mpr hPacket⟩
  have unpack (i packet : ℕ) (h : q.realize R (Fin.append par ![i,packet])) :
      ∃ out tail,ModelsSetPair R packet out tail := by
    obtain ⟨out,tail,_,_,_,_,p,_,_,_,_,_,_⟩ := (read i packet).mp h
    exact ⟨out,tail,p⟩
  obtain ⟨body,source,each⟩ :=
    actual_bounded_pair_packet_collection R coll sep union 4 q par J cover unpack
  have term (i : {x : ℕ // R x J}) (packet out tail : ℕ)
      (h : q.realize R (Fin.append par ![i.val,packet])) (p : ModelsSetPair R packet out tail) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
      B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (out+4) ∧
      ∀ (D : Type jointD) (I : RelationTape D) (t : Fin n→D),
        (B.markedSelectedFormula wf nums n out).realize I t ↔
          ¬∃ a,∀ p∈Q.Q.slices c i,p.realize I (Fin.snoc t a) := by
    obtain ⟨out',tail',k,s,m,g,hPair,_,_,hN,hK,hM,hG⟩ := (read i.val packet).mp h
    obtain ⟨eout,_⟩ := hPair.components_unique p
    subst out'
    obtain ⟨typed,marked,_,check⟩ :=
      B.actual_original_tagged_cut_check_of_formed.{jointD} wf parser H T c i g m k hG hM hK
    obtain ⟨typedN,markedN,checkN⟩ := B.marked_negation_at_formed_pair.{jointD} wf parser hN typed marked
    refine ⟨typedN,markedN,fun D I t=>(checkN D I t).trans ?_⟩
    rw [Q.slices_exact c i]
    exact not_congr (check D I t)
  have typedBody (p : ℕ) (hp : R p body) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p ∧
      B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (p+4) := by
    obtain ⟨i,packet,tail,hi,h,hp'⟩ := source p hp
    exact ⟨(term ⟨i,hi⟩ packet p tail h hp').1,(term ⟨i,hi⟩ packet p tail h hp').2.1⟩
  obtain ⟨all,hAll⟩ := pair (nums 3) body
  obtain ⟨root,hRoot⟩ := pair (nums 1) all
  obtain ⟨typedA,markedA,readA⟩ :=
    B.marked_conjunction_at_formed_pair.{jointD} wf parser hAll typedBody
  obtain ⟨typedN,markedN,readN⟩ :=
    B.marked_negation_at_formed_pair.{jointD} wf parser hRoot typedA markedA
  refine ⟨B.markedSelectedFormula wf nums n root,
    originalMarkedSubformulaFragment_contains_selected wf parser H.nat_injective typedN markedN,?_⟩
  intro D I t
  rw [readN D I t,readA D I t]
  constructor
  · intro h
    by_contra no
    apply h
    intro p hp
    obtain ⟨i,packet,tail,hi,ok,hp'⟩ := source p hp
    apply ((term ⟨i,hi⟩ packet p tail ok hp').2.2 D I t).mpr
    exact fun loc=>no ⟨⟨i,hi⟩,loc⟩
  · rintro ⟨i,a,ha⟩ allFalse
    obtain ⟨p,packet,tail,hp,ok,hp'⟩ := each i.val i.property
    exact ((term i packet p tail ok hp').2.2 D I t).mp (allFalse p hp) ⟨a,ha⟩

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.original_tagged_common_cut_joint_check
