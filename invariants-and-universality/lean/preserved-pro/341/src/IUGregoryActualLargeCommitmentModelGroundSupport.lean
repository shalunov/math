import IUGregoryActualClosedProjectionValue
import IUGregoryAnalyticCommitmentSentence

namespace InvariantsUniversality.GregoryFragment
open Set Function EastonGround
open InvariantsUniversality.GregoryCollapse
open scoped Classical
universe u v

/-- Transport only the original four commitment clauses, at the same
finite widths and the same words. Guarded tuple injectivity is preserved
by the honest inverse bijection, not by changing the source bank. -/
def CommitmentTape.rebaseAlongBijection
    {D : Type u} {Y : Type v} {g : D→Cantor} {F : Set ForbiddenCylinder}
    (C : CommitmentTape g F) (e : D≃Y) : CommitmentTape (g∘e.symm) F where
  asks n t w := C.asks n (e.symm∘t) w
  persist := by
    intro m n h s w hs hw
    exact C.persist h (e.symm∘s) w (e.symm.injective.comp hs) hw
  agree := by
    intro n s w v hs hw hv
    exact C.agree (e.symm.injective.comp hs) hw hv
  dense := by
    intro m s hs k
    obtain ⟨n,h,t,w,ht,hOld,hWide,hAsk⟩ :=
      C.dense (e.symm∘s) (e.symm.injective.comp hs) k
    refine ⟨n,h,e∘t,w,e.injective.comp ht,?_,hWide,?_⟩
    · funext i
      change e (t (Fin.castLE h i))=s i
      exact (congrArg e (congrFun hOld i)).trans (e.apply_symm_apply (s i))
    · have eq : e.symm∘(e∘t)=t := funext fun i=>e.symm_apply_apply (t i)
      simpa only [eq] using hAsk
  avoids := by
    intro n s w hs hw b hb hn hwidth
    exact C.avoids (e.symm.injective.comp hs) hw b hb hn hwidth

/-- The large witness condition for the exact literal closed source code.
The forward real support is the range of the *same* model's injectable
bit map; the converse obtains a real model from an actual maximum of
the original regular-open forcing. No analytic uniform selection and
no test on uncountable enumeration arrays are used. -/
theorem original_large_commitment_model_iff_actual_ground_collapse
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e) :
    (∃ (D : Type) (R : RelationTape D), ¬Countable D ∧
      RawSatisfies R (analyticCommitmentSentence F)) ↔
      ∃ (S : Set Cantor) (_ : Infinite S), ¬S.Countable ∧
        CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e F=⊤ := by
  constructor
  · rintro ⟨D,R,unc,sat⟩
    obtain ⟨inj,infinite,C,_⟩ := (analyticCommitmentSentence_exact R F).mp sat
    let S := range (modelBits R)
    let j : D≃S := Equiv.ofInjective (modelBits R) inj
    let _ : Infinite D := infinite
    have hInf : Infinite S := Infinite.of_injective j j.injective
    let _ : Infinite S := hInf
    have hCount : ¬S.Countable := by
      intro small
      let _ : Countable S := small.to_subtype
      exact unc (j.injective.countable)
    have same : modelBits R∘j.symm=(Subtype.val : S→Cantor) := by
      funext x
      exact congrArg Subtype.val (j.apply_symm_apply x)
    have exactC : CommitmentTape (Subtype.val : S→Cantor) F :=
      same ▸ C.rebaseAlongBijection j
    refine ⟨S,hInf,hCount,?_⟩
    exact (CollapseCondition.actual_commitmentTape_iff_projection_value_top
      (Subtype.val : S→Cantor) e onto F).mp ⟨exactC⟩
  · rintro ⟨S,hInf,hCount,one⟩
    let _ : Infinite S := hInf
    have haveC := (CollapseCondition.actual_commitmentTape_iff_projection_value_top
      (Subtype.val : S→Cantor) e onto F).mpr one
    obtain ⟨R,_,hR⟩ := (analyticCommitmentSentence_expansion (Subtype.val : S→Cantor) F).mpr
      ⟨Subtype.val_injective,hInf,haveC⟩
    exact ⟨S,R,fun c=>hCount c.to_set,hR⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.original_large_commitment_model_iff_actual_ground_collapse
