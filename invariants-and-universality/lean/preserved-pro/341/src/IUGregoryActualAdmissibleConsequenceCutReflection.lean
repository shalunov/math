import IUGregoryActualAdmissibleConsequenceRepresentatives
import IUGregoryActualAdmissibleIndexedReplayFromProofSupports
import Mathlib.Tactic.FinCases

open Set Function

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

/-- The collector checks the same bounded consequence program
at an actual tagged row. The common-cut evidence is its existing
whole proof packet, whose first physical component is the support. -/
def actualConsequenceTaggedRowF (A T : DeltaFormula 5) : DeltaFormula 3 :=
  bindActualPair 1 fun up i root =>
    (actualConsequenceIndexF A T).relabelSlots ![i,up 0,root,root,up 2]

theorem realize_actualConsequenceTaggedRowF
    {E : ℕ→ℕ→Bool} (A T : DeltaFormula 5) (param row cert : ℕ) :
    (actualConsequenceTaggedRowF A T).realize (rawMem E) (Fin.append (![param] : Fin 1→ℕ) ![row,cert]) ↔
      ∃ i p,ModelsSetPair (rawMem E) row i p ∧
        (actualConsequenceIndexF A T).realize (rawMem E) ![i,param,p,p,cert] := by
  let v : Fin 3→ℕ := Fin.append (![param] : Fin 1→ℕ) ![row,cert]
  unfold actualConsequenceTaggedRowF
  refine realize_bindActualPair_of_exactRead (rawMem E) _ _ v _ ?_
  intro a i b p
  rw [realize_relabelSlots]
  apply Iff.of_eq
  apply congrArg ((actualConsequenceIndexF A T).realize (rawMem E))
  funext j
  fin_cases j <;> rfl

end DeltaFormula
namespace AdmissibleHenkin.ActualConsequenceLayout

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m J omega unary : ℕ}
variable {Γ : Set (Formula n)} {A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ}
variable {T : ActualOriginalIndexedTheory (E:=E) nums B (m+1) J} {j : Fin (m+1)→Fin (n+1)}
variable (G : ActualConsequenceLayout (omega:=omega) A T j)

theorem actual_common_cut_reflection
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E))
    (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) m J T.typeRoots)
    (Check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) n J
      (G.indexed H rawWF parser ext).typeRoots) :
    ∀ c,∃ d,∀ i p,p∈Check.Q.slices c i →
      BaseConsequence finitePairBaseReduct
        (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' Q.Q.slices d i)) p := by
  let R := rawMem E
  let q := DeltaFormula.actualConsequenceTaggedRowF A.q T.q
  let params : Fin 1→ℕ := ![G.param]
  intro c
  have looks (row cert : ℕ) :
      q.realize R (Fin.append params ![row,cert]) ↔
      ∃ i p,ModelsSetPair R row i p ∧ RawPackedConsequence (E:=E) nums A.q T.q omega i p cert G.fixed := by
    change (DeltaFormula.actualConsequenceTaggedRowF A.q T.q).realize (rawMem E)
      (Fin.append (![G.param] : Fin 1→ℕ) ![row,cert]) ↔ _
    rw [DeltaFormula.realize_actualConsequenceTaggedRowF]
    exact exists_congr (fun i=>exists_congr (fun p=>and_congr_right (fun _=>G.read_packet H ext i p p cert)))
  have coverage (row : ℕ) (hr : R row c.val) : ∃ evidence,q.realize R (Fin.append params ![row,evidence]) := by
    obtain ⟨i,p,_,⟨y,z,h⟩,hRow⟩ := c.property row hr
    exact ⟨z,(looks row z).mpr ⟨i,p,hRow,(G.read_packet H ext i p y z).mp h⟩⟩
  have unpack (row evidence : ℕ) (checked : q.realize R (Fin.append params ![row,evidence])) :
      ∃ used proof,ModelsSetPair R evidence used proof := by
    obtain ⟨_,_,_,used,proof,h,_⟩ := (looks row evidence).mp checked
    exact ⟨used,proof,h⟩
  have tagged (row evidence used proof : ℕ) (hr : R row c.val)
      (checked : q.realize R (Fin.append params ![row,evidence]))
      (cutPair : ModelsSetPair R evidence used proof) :
      RawTaggedTypeCut R J T.typeRoots used := by
    obtain ⟨i,p,hRow,packet⟩ := (looks row evidence).mp checked
    obtain ⟨k,r,hK,_,hKRow⟩ := c.property row hr
    have e := (hKRow.components_unique hRow).1
    exact (G.actual_packet_replay.{0} H wf rawWF parser tags hn hb hnb ext pair ⟨i,e ▸ hK⟩ cutPair packet).2.1
  have replay (i : {v : ℕ // R v J}) (p row evidence used proof : ℕ)
      (_ : R row c.val) (hRow : ModelsSetPair R row i.val p)
      (checked : q.realize R (Fin.append params ![row,evidence]))
      (hPair : ModelsSetPair R evidence used proof) (legal : RawTaggedTypeCut R J T.typeRoots used) :
      BaseConsequence.{0} finitePairBaseReduct
        (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' Q.Q.slices ⟨used,legal⟩ i))
        (B.markedSelectedFormula wf nums (n+1) p) := by
    obtain ⟨k,r,read,packet⟩ := (looks row evidence).mp checked
    obtain ⟨e1,e2⟩ := read.components_unique hRow
    subst k
    subst r
    rw [Q.slices_exact]
    exact (G.actual_packet_replay.{0} H wf rawWF parser tags hn hb hnb ext pair i hPair packet).2.2
  obtain ⟨d,h⟩ := RawBank.original_indexed_reflection_of_bounded_proof_supports
    Q j c Γ finitePairBaseReduct coll sep union 1 q params coverage unpack tagged replay
  refine ⟨d,?_⟩
  intro i p hp
  rw [Check.slices_exact] at hp
  obtain ⟨r,⟨row,hrow,hPair⟩,rfl⟩ := hp
  exact transfer_positive_consequence (h i r row hrow hPair)

end AdmissibleHenkin.ActualConsequenceLayout
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout.actual_common_cut_reflection
