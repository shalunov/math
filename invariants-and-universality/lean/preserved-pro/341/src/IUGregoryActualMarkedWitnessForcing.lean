import IUGregoryActualSingleMarkedWitnessType
import IUGregoryActualNegativeConjunctWitnessTypes

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.NamedCommitment

section

variable {D : Type} (R : RelationTape D)
variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
variable (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b) (rawWF : WellFounded (rawMem E))
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
variable (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
variable (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))


variable (sat : ∀ n J (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J),
  ∀ check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots,check.Q.holds R)

include tags hn hb hnb ext rawWF pair coll sep union ins sat in
theorem actual_forced_exists_body_witness
    (A : (NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)))) {n : ℕ} {p : Formula (n+1)} (j : Fin n→Fin A.width)
    (hp : p.existsOne∈((RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)).formulas n) (force : A.Forces p.existsOne (A.names ∘ j)) :
    ∃ Z : (NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ))),Z.Refines A ∧ ∃ a,Z.Forces p (Fin.snoc (A.names ∘ j) a) := by
  obtain ⟨body⟩ := ActualMarkedFormulaRead.of_actual_original_member.{0}
    H wf parser tags hn hb hnb pair ins (((RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)).of_exists hp)
  obtain ⟨J,T,Q,point,meaning⟩ :=
    body.actual_single_marked_witness_type H wf parser tags hn hb hnb pair sep union ins
  have hForced (X : Type) (I : RelationTape X) (s : Fin A.width→X) (h : theoryRealizes A.theory I s) :
      ∃ i a,theoryRealizes (Q.Q.types i) I (Fin.snoc (s ∘ j) a) := by
    have yes := A.forces_read_at_specified_slots j p.existsOne force X I s h
    obtain ⟨a,ha⟩ := yes
    obtain ⟨_,_,read⟩ := meaning point
    exact ⟨point,a,(read X I (Fin.snoc (s ∘ j) a)).1.mpr ha⟩
  obtain ⟨Z,hZ,i,a,hold⟩ := attach_forced_actual_marked_type R H wf parser tags hn hb hnb ext rawWF
    pair coll sep union ins A T Q j (sat A.width J) hForced
  obtain ⟨q,hq,read⟩ := meaning i
  obtain ⟨v,keep,yes⟩ := hold q hq
  exact ⟨Z,hZ,a,v,keep,fun X I s h=>(read X I (s ∘ v)).2.mp (yes X I s h)⟩

include tags hn hb hnb ext rawWF pair coll sep union ins sat in
/-- A previously named element provides a dummy *coordinate of
the actual existing provisional model*, not a new domain element.
The failed child is independent of this coordinate. Positivity of
the existing name-list width is used only here. -/
theorem actual_forced_negative_child
    (A : (NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)))) (pos : 0<A.width) {n : ℕ} (ps : ℕ→Formula n) (j : Fin n→Fin A.width)
    (hp : Formula.conjunction ps∈((RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)).formulas n)
    (force : A.Forces (Formula.conjunction ps).neg (A.names ∘ j)) :
    ∃ Z : (NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ))),Z.Refines A ∧ ∃ k,Z.Forces (ps k).neg (A.names ∘ j) := by
  obtain ⟨C⟩ := RawBank.actual_marked_conjunction_children.{0} (B:=B) H wf parser ps hp
  obtain ⟨T,Q,meaning⟩ := C.actual_negative_witness_types H rawWF parser tags hn hb hnb ext pair coll sep union ins
  have hForced (X : Type) (I : RelationTape X) (s : Fin A.width→X) (h : theoryRealizes A.theory I s) :
      ∃ i a,theoryRealizes (Q.Q.types i) I (Fin.snoc (s ∘ j) a) := by
    have bad := A.forces_read_at_specified_slots j (Formula.conjunction ps).neg force X I s h
    have failed : ∃ k,¬(ps k).realize I (s ∘ j) := by
      by_contra no
      apply bad
      intro k
      by_contra failedChild
      exact no ⟨k,failedChild⟩
    obtain ⟨k,hk⟩ := failed
    have member : rawMem E k C.members := by
      by_contra missing
      exact hk (C.absent k missing X I (s ∘ j))
    let i : {a : ℕ // rawMem E a C.members} := ⟨k,member⟩
    let a : X := s ⟨0,pos⟩
    obtain ⟨_,_,read⟩ := meaning i
    have reduce : Fin.snoc (s ∘ j) a ∘ Fin.castSucc = s ∘ j := by
      funext l
      simp only [Function.comp_apply,Fin.snoc_castSucc]
    exact ⟨i,a,(read X I _).1.mpr (reduce.symm ▸ hk)⟩
  obtain ⟨Z,hZ,i,a,hold⟩ := attach_forced_actual_marked_type R H wf parser tags hn hb hnb ext rawWF
    pair coll sep union ins A T Q j (sat A.width C.members) hForced
  obtain ⟨q,hq,read⟩ := meaning i
  obtain ⟨v,hV,forceQ⟩ := hold q hq
  refine ⟨Z,hZ,i.val,v ∘ Fin.castSucc,?_,?_⟩
  · funext k
    simpa only [Function.comp_apply,Fin.snoc_castSucc] using congrFun hV k.castSucc
  · intro X I s h
    exact (read X I (s ∘ v)).2.mp (forceQ X I s h)

end
end InvariantsUniversality.GregoryFragment.NamedCommitment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.actual_forced_exists_body_witness
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.actual_forced_negative_child
