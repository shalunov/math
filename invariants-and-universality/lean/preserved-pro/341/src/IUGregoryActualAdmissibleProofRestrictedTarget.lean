import IUGregoryActualAdmissibleProofSupportFormation
import IUGregoryActualAdmissibleTwoSeedSoundProof

open Set Function
universe restrictD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- Neither root, envelope, existing proof edges nor evidence change
when each actual local rule has been read under a new presentation. -/
theorem RawProofCertificate.map_rules_on_envelope
    {D : Type restrictD} {R : D→D→Prop} {old new : D→D→D→Prop}
    {root envelope ctx cert : D}
    (hPair : ModelsSetPair R cert root envelope)
    (checked : RawProofCertificate R old ctx cert)
    (step : ∀ node j e c,R node envelope→RawProofNode R node j e c→ old j e c→new j e c) :
    RawProofCertificate R new ctx cert := by
  obtain ⟨r,b,hCert,hr,hb,hCtx⟩ := checked
  obtain ⟨er,eb⟩ := hCert.components_unique hPair
  subst r
  subst b
  refine ⟨root,envelope,hPair,hr,?_,hCtx⟩
  intro node hn
  obtain ⟨j,e,c,hNode,hRule,hChildren⟩ := hb node hn
  exact ⟨j,e,c,hNode,step node j e c hn hNode hRule,hChildren⟩

/-- The first eleven register values are shared by all arms, and
the last two give the same target tuple before and after restriction.
Only the target's program and its designated parameter may change. -/
def twoSeedFixedTarget {D : Type restrictD} (left : Fin 11→D) (param width args : D) : Fin 14→D :=
  Fin.append left ![param,width,args]

def twoSeedRuleTargetEnvironment {D : Type restrictD}
    (left : Fin 11→D) (param width args j e c : D) : Fin 17→D :=
  Fin.snoc (Fin.snoc (Fin.snoc (twoSeedFixedTarget left param width args) j) e) c

theorem actual_twoSeedRule_restrict_target
    {D : Type restrictD} (R : D→D→Prop) (q old new : DeltaFormula 5)
    (left : Fin 11→D) (oldParam newParam width args ctx evidence children : D)
    (read : ∀ p y z,old.realize R ![oldParam,width,p,y,z] →
      RawTargetLeafReads R (fun p y z=>old.realize R ![oldParam,width,p,y,z])
        (left 6) args evidence p →
      new.realize R ![newParam,width,p,y,z])
    (checked : (DeltaFormula.rawAdmissibleTwoSeedRuleF q old).realize R
      (twoSeedRuleTargetEnvironment left oldParam width args ctx evidence children)) :
    (DeltaFormula.rawAdmissibleTwoSeedRuleF q new).realize R
      (twoSeedRuleTargetEnvironment left newParam width args ctx evidence children) := by
  let oldE := twoSeedRuleTargetEnvironment left oldParam width args ctx evidence children
  let newE := twoSeedRuleTargetEnvironment left newParam width args ctx evidence children
  have atomOld : oldE ∘ (![0,1,2,3,5,6,14,15] : Fin 8→Fin 17)=
      (![left 0,left 1,left 2,left 3,left 5,left 6,ctx,evidence] : Fin 8→D) := by
    funext i
    fin_cases i <;> rfl
  have atomNew : newE ∘ (![0,1,2,3,5,6,14,15] : Fin 8→Fin 17)=
      (![left 0,left 1,left 2,left 3,left 5,left 6,ctx,evidence] : Fin 8→D) := by
    funext i
    fin_cases i <;> rfl
  change (DeltaFormula.rawAdmissibleTwoSeedRuleF q old).realize R oldE at checked
  change (DeltaFormula.rawAdmissibleTwoSeedRuleF q new).realize R newE
  simp only [DeltaFormula.rawAdmissibleTwoSeedRuleF,DeltaFormula.rawAdmissibleTwoSeedLeadF,
    List.foldr,DeltaFormula.realize_bOr,DeltaFormula.realize_rawSignedStructuralRuleF,
    DeltaFormula.realize_rawNamedNegationRuleF,DeltaFormula.realize_rawNamedConjunctionProofRuleF,
    DeltaFormula.realize_rawNamedBinderProofRuleF,DeltaFormula.realize_relabelSlots,
    DeltaFormula.realize_rawAdmittedSeedClashF,atomOld] at checked
  simp only [DeltaFormula.rawAdmissibleTwoSeedRuleF,DeltaFormula.rawAdmissibleTwoSeedLeadF,
    List.foldr,DeltaFormula.realize_bOr,DeltaFormula.realize_rawSignedStructuralRuleF,
    DeltaFormula.realize_rawNamedNegationRuleF,DeltaFormula.realize_rawNamedConjunctionProofRuleF,
    DeltaFormula.realize_rawNamedBinderProofRuleF,DeltaFormula.realize_relabelSlots,
    DeltaFormula.realize_rawAdmittedSeedClashF,atomNew]
  have slot0 : oldE 0 = newE 0 := rfl
  have slot1 : oldE 1 = newE 1 := rfl
  have slot2 : oldE 2 = newE 2 := rfl
  have slot3 : oldE 3 = newE 3 := rfl
  have slot4 : oldE 4 = newE 4 := rfl
  have slot5 : oldE 5 = newE 5 := rfl
  have slot6 : oldE 6 = newE 6 := rfl
  have slot7 : oldE 7 = newE 7 := rfl
  have slot8 : oldE 8 = newE 8 := rfl
  have slot9 : oldE 9 = newE 9 := rfl
  have slot10 : oldE 10 = newE 10 := rfl
  have slot12 : oldE 12 = newE 12 := rfl
  have slot13 : oldE 13 = newE 13 := rfl
  have slot14 : oldE 14 = newE 14 := rfl
  have slot15 : oldE 15 = newE 15 := rfl
  have slot16 : oldE 16 = newE 16 := rfl
  simp only [slot0,slot1,slot2,slot3,slot4,slot5,slot6,slot7,slot8,slot9,slot10,slot12,slot13,slot14,slot15,slot16] at checked
  refine Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (?_))))))))) checked
  intro target
  change RawAdmittedSeedClash R (fun p y z=>old.realize R ![oldParam,width,p,y,z])
    (left 6) args ctx evidence at target
  change RawAdmittedSeedClash R (fun p y z=>new.realize R ![newParam,width,p,y,z])
    (left 6) args ctx evidence
  obtain ⟨row,tail,p,y,z,he,ht,hj,packet,hr,hp,hq⟩ := target
  have pointing : RawTargetLeafReads R (fun p y z=>old.realize R ![oldParam,width,p,y,z])
      (left 6) args evidence p :=
    ⟨row,tail,y,z,packet,he,ht,hr,hp,hq⟩
  exact ⟨row,tail,p,y,z,he,ht,hj,packet,hr,hp,read p y z hq pointing⟩

theorem actual_twoSeedProof_restrict_target
    {D : Type restrictD} (R : D→D→Prop) (q old new : DeltaFormula 5)
    (left : Fin 11→D) (oldParam newParam width args ctx cert root envelope : D)
    (hPair : ModelsSetPair R cert root envelope)
    (checked : (DeltaFormula.rawTwoSeedProofF q old).realize R
      (Fin.append (twoSeedFixedTarget left oldParam width args) ![ctx,cert]))
    (read : ∀ node j e c p y z,R node envelope→RawProofNode R node j e c→
      old.realize R ![oldParam,width,p,y,z] →
      RawTargetLeafReads R (fun p y z=>old.realize R ![oldParam,width,p,y,z])
        (left 6) args e p →
      new.realize R ![newParam,width,p,y,z]) :
    (DeltaFormula.rawTwoSeedProofF q new).realize R
      (Fin.append (twoSeedFixedTarget left newParam width args) ![ctx,cert]) := by
  have oldProof := (DeltaFormula.realize_rawTwoSeedProofF R q old _ ctx cert).mp checked
  apply (DeltaFormula.realize_rawTwoSeedProofF R q new _ ctx cert).mpr
  exact oldProof.map_rules_on_envelope hPair fun node j e c hn hNode oldRule =>
    actual_twoSeedRule_restrict_target R q old new left oldParam newParam width args j e c
      (fun p y z=>read node j e c p y z hn hNode) oldRule

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_twoSeedProof_restrict_target
