import IUGregoryActualAdmissibleConjunctionChoiceCollection
import Mathlib.Tactic.FinCases

open Function
universe formD

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula
open AdmissibleHenkin

/-- The last five coordinates are context, selected sign, common
assignment, one actual child address and one physical proof packet.
The bounded collection ranges over precisely the child address. -/
def rawProofChoiceCollectionF {m : ℕ} (q : DeltaFormula (m+3)) : DeltaFormula (m+5) :=
  rawProofAtChoiceF q (Fin.castAdd 5) (Fin.natAdd m (0:Fin 5)) (Fin.natAdd m (1:Fin 5))
    (Fin.natAdd m (2:Fin 5)) (Fin.natAdd m (3:Fin 5)) (Fin.natAdd m (4:Fin 5))

theorem realize_rawProofChoiceCollectionF {D : Type formD} (R : D→D→Prop)
    {m : ℕ} (q : DeltaFormula (m+3)) (fixed : Fin m→D) (ctx sign args i cert : D) :
    (rawProofChoiceCollectionF q).realize R (Fin.append (m:=m+3) (n:=2) (Fin.append fixed ![ctx,sign,args]) ![i,cert]) ↔
      RawProofAtChoice R
        (fun j e c=>q.realize R (Fin.snoc (Fin.snoc (Fin.snoc fixed j) e) c)) ctx sign args i cert := by
  have merged : Fin.append (Fin.append fixed ![ctx,sign,args]) ![i,cert]=
      Fin.append fixed (![ctx,sign,args,i,cert] : Fin 5→D) := by
    have suffix : Fin.append (![ctx,sign,args] : Fin 3→D) (![i,cert] : Fin 2→D)=
        (![ctx,sign,args,i,cert] : Fin 5→D) := by
      funext s
      fin_cases s <;> rfl
    rw [Fin.append_assoc,suffix]
    funext s
    exact congrArg (Fin.append fixed (![ctx,sign,args,i,cert] : Fin 5→D)) (Fin.ext rfl)
  have kept : Fin.append fixed (![ctx,sign,args,i,cert] : Fin 5→D) ∘
      (Fin.castAdd 5 : Fin m→Fin (m+5))=fixed := by
    funext s
    exact Fin.append_left fixed ![ctx,sign,args,i,cert] s
  rw [merged]
  simp only [rawProofChoiceCollectionF,realize_rawProofAtChoiceF,kept,Fin.append_right]
  rfl

end DeltaFormula
namespace AdmissibleHenkin

/-- For every *actual* child of a false conjunction, suppose the
corresponding finite strengthened sequent already has an actual proof.
The admissible collection then forms the one common proof-child set
and all physical rule evidence. This is the non-finite closure move,
not an appeal to ordinary first-order compactness. -/
theorem actual_negative_conjunction_rule_formation
    {D : Type formD} (R : D→D→Prop) (pair : ∀ a b,∃ c,ModelsSetPair R c a b)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R)
    {m : ℕ} (q : DeltaFormula (m+3)) (fixed : Fin m→D)
    (omega all yes no ctx parent body args : D)
    (inContext : RawSignedRowAt R ctx no parent)
    (parentForm : RawNamedConjunctionOccurrence R omega all parent body args)
    (proved : ∀ i,R i body→∃ selected earlier oldProof,
      ModelsSetPair R selected i args ∧
      RawProofCertificate R (fun j e c=>q.realize R (Fin.snoc (Fin.snoc (Fin.snoc fixed j) e) c))
        earlier oldProof ∧
      ∀ row,R row earlier→R row ctx ∨ ModelsSetPair R row no selected) :
    ∃ evidence children pool,
      RawNamedConjunctionProofRule R false omega all yes no ctx evidence children ∧
      (∀ envelope,R envelope pool→RawProofEnvelope R
        (fun j e c=>q.realize R (Fin.snoc (Fin.snoc (Fin.snoc fixed j) e) c)) envelope) ∧
      ∀ root,R root children→∃ envelope,R envelope pool ∧ R root envelope := by
  let check := DeltaFormula.rawProofChoiceCollectionF q
  let params : Fin (m+3)→D := Fin.append fixed ![ctx,no,args]
  let step (j e c : D) := q.realize R (Fin.snoc (Fin.snoc (Fin.snoc fixed j) e) c)
  have coverage (i : D) (hi : R i body) : ∃ cert,check.realize R (Fin.append (m:=m+3) (n:=2) params ![i,cert]) := by
    obtain ⟨selected,earlier,oldProof,hSel,hProof,onlyRows⟩ := proved i hi
    obtain ⟨root,envelope,oldPair,hr,good,payload,hShape⟩ := hProof
    obtain ⟨tail,hTail⟩ := pair envelope selected
    obtain ⟨cert,hCert⟩ := pair root tail
    refine ⟨cert,(DeltaFormula.realize_rawProofChoiceCollectionF R q fixed ctx no args i cert).mpr ?_⟩
    exact ⟨root,tail,envelope,selected,earlier,payload,hCert,hTail,hSel,hr,good,hShape,onlyRows⟩
  obtain ⟨children,pool,bank,poolOK,childrenOK,every,_⟩ :=
    actual_collect_conjunction_proof_choices R coll sep union (m+3) check params step
      body ctx no args coverage (fun i cert _ h=>
        (DeltaFormula.realize_rawProofChoiceCollectionF R q fixed ctx no args i cert).mp h)
  obtain ⟨rest,hRest⟩ := pair args bank
  obtain ⟨tail,hTail⟩ := pair body rest
  obtain ⟨evidence,hEvidence⟩ := pair parent tail
  exact ⟨evidence,children,pool,
    ⟨parent,tail,body,rest,args,bank,hEvidence,hTail,hRest,inContext,parentForm,every⟩,poolOK,childrenOK⟩

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_negative_conjunction_rule_formation
