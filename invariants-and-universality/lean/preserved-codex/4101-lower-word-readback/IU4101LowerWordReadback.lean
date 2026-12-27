import IU4101PhysicalCandidate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RecordKeyFilter IU4101PhysicalKeyBorel
open IU4101LookupBank IU4101RankLabelledDemands IU4101RenderedRestrictionWords IU4101SuccessorRecords
open IU4101PhysicalRecordRestriction IU4101PhysicalInteger IU4101PhysicalLabelWord IU4101PhysicalLookupJoin Classical
noncomputable section
namespace IU4101LowerWordReadback
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 80000000
set_option maxRecDepth 18000

private theorem test_slot (q U : N M) : tests (withTests q U) = U := by
  simp only [withTests,tests,hi_cp,lo_cp]

private theorem rank_slot (q U : N M) : sRank (withTests q U) = sRank q := by
  simp only [withTests,sRank,lo_cp]

private theorem triples_slot (q U : N M) : triples (withTests q U) = triples q := by
  simp only [withTests,triples,recordPart,IU4101RenderedRestrictionWords.datum,hi_cp]

def numOf (l i : N M) := lo (hi (look l i))

def NumeralsSeparate (l : N M) :=
  ∀ i j : N M, i < lo l → j < lo l → numOf l i = numOf l j → i = j

def FitsKey (P : RawPlan M) (B C E D : M.obj) (s U l a j : N M) :=
  j < lo U ∧ keyAt P B C E D s (look l a) = symbolAt P B C E D s (look U j)

def retainedTest (P : RawPlan M) (B C E D : M.obj) (q U : N M) :=
  retainedList P B C E D (withTests q U)

def emitted (P : RawPlan M) (T B C E D : M.obj) (q U : N M) :=
  keptRows P T B C E D (withTests q U)

theorem emitted_lookup {P : RawPlan M} {T B C E D : M.obj} {q U : N M} (ar : active P (sRank q))
    (d : Distinct P B C E D (sRank q) (triples q)) :
    let g := retainedTest P B C E D q U
    let h := emitted P T B C E D q U
    lo h = lo g ∧
    (∀ a : N M, (∃ i : N M, i < lo g ∧ look g i = a) ↔
      a < lo (triples q) ∧ ∃ j, FitsKey P B C E D (sRank q) U (triples q) a j) ∧
    ∀ i : N M, i < lo g →
      lo (hi (look h i)) = numOf (triples q) (look g i) ∧
      ∀ j : N M, (∃ b : N M, b < lo (lo (look h i)) ∧ look (lo (look h i)) b = j) ↔
        FitsKey P B C E D (sRank q) U (triples q) (look g i) j := by
  have aq : active P (sRank (withTests q U)) := rank_slot q U ▸ ar
  have dq : Distinct P B C E D (sRank (withTests q U)) (triples (withTests q U)) := by
    simpa only [rank_slot,triples_slot] using d
  have out := emitted_triples_exact (P:=P) (T:=T) (B:=B) (C:=C) (E:=E) (D:=D) aq dq
  simp only [restriction,hi_cp] at out
  refine ⟨out.1,?_,fun i hi => ?_⟩
  · intro a
    simpa only [retainedTest,rank_slot,test_slot,triples_slot,Seen,FitsKey] using out.2.2.1 a
  · have g := out.2.2.2 i hi
    refine ⟨by simpa only [emitted,numOf,retainedTest,triples_slot] using g.2.1,fun j => ?_⟩
    let p := withTests q U
    let z := cp (cp p (retainedTest P B C E D q U)) i
    let key := entryKeyInput z
    have exactKey : lo (look (emitted P T B C E D q U) i) = key_positions P B C E D key := g.1
    rw [exactKey,key_positions_exact]
    simp only [key,z,p,entryKeyInput,entryOld,original,lo_cp,hi_cp,rank_slot,test_slot,triples_slot,
      FitsKey,eqKey,ar,true_and,keyAt]

/-- If a chosen original triple key separates the lower words at one
actual position, their whole restrictions have different genuine
bodies. An ordered deletion cannot hide the difference: the old
triple is matched by its retained unique numeral, and its entire
position list must then agree. -/
theorem a_kept_key_separates {P : RawPlan M} {T B C E D : M.obj} {q U V a j : N M}
    (ar : active P (sRank q)) (d : Distinct P B C E D (sRank q) (triples q))
    (num : NumeralsSeparate (triples q)) (aok : a < lo (triples q))
    (inU : FitsKey P B C E D (sRank q) U (triples q) a j)
    (outV : ¬ FitsKey P B C E D (sRank q) V (triples q) a j) :
    hi (restriction P T B C E D (withTests q U)) ≠ hi (restriction P T B C E D (withTests q V)) := by
  intro e
  have eo : emitted P T B C E D q U = emitted P T B C E D q V := by
    simpa only [emitted,restriction,hi_cp] using congrArg (fun z => hi (hi z)) e
  have eu := emitted_lookup (T:=T) (U:=U) ar d
  have ev := emitted_lookup (T:=T) (U:=V) ar d
  obtain ⟨i,iu,ri⟩ := (eu.2.1 a).mpr ⟨aok,j,inU⟩
  have iv : i < lo (retainedTest P B C E D q V) := ev.1 ▸ (eo ▸ (eu.1.symm ▸ iu))
  let b := look (retainedTest P B C E D q V) i
  have bok : b < lo (triples q) := ((ev.2.1 b).mp ⟨i,iv,rfl⟩).1
  have an := (eu.2.2 i iu).1
  have bn := (ev.2.2 i iv).1
  have en : numOf (triples q) a = numOf (triples q) b := by
    rw [ri,eo] at an
    exact an.symm.trans bn
  have ba := num a b aok bok en
  have all := ((eu.2.2 i iu).2 j).mpr (ri.symm ▸ inU)
  rw [eo] at all
  exact outV (ba.symm ▸ ((ev.2.2 i iv).2 j).mp all)

end IU4101LowerWordReadback
