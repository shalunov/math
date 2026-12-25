import IUGregoryActualRawAdmissibleProofTreeBounded

open Function
universe certD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- An actual proof certificate has one designated root and one
closed raw envelope, with the caller's actual sequent at that root. -/
def RawProofCertificate {D : Type certD} (R : D→D→Prop)
    (rule : D→D→D→Prop) (conclusion certificate : D) : Prop :=
  ∃ root envelope,ModelsSetPair R certificate root envelope ∧ R root envelope ∧
    RawProofEnvelope R rule envelope ∧ ∃ tail,ModelsSetPair R root conclusion tail

theorem RawProofCertificate.sound {D : Type certD} {R : D→D→Prop}
    (wf : WellFounded R) {rule : D→D→D→Prop} {conclusion certificate : D}
    (certificateOK : RawProofCertificate R rule conclusion certificate) (valid : D→Prop)
    (step : ∀ judgment evidence children,rule judgment evidence children →
      (∀ child,R child children→∃ j e c,RawProofNode R child j e c ∧ valid j) →
      valid judgment) :
    valid conclusion := by
  obtain ⟨root,envelope,_,hRoot,hTree,tail,hShape⟩ := certificateOK
  obtain ⟨j,e,c,⟨p,hNode,hRest⟩,_,_⟩ := hTree root hRoot
  have eJ := (hNode.components_unique hShape).1
  subst j
  exact rawProofEnvelope_sound_and_child_read wf hTree valid step root hRoot _ e c ⟨p,hNode,hRest⟩

theorem actual_rawProofCertificate_of_envelope {D : Type certD} {R : D→D→Prop}
    (pair : ∀ a b,∃ c,ModelsSetPair R c a b)
    {rule : D→D→D→Prop} {envelope root j e c : D}
    (hRoot : R root envelope) (hNode : RawProofNode R root j e c)
    (hTree : RawProofEnvelope R rule envelope) :
    ∃ cert,RawProofCertificate R rule j cert := by
  obtain ⟨cert,hCert⟩ := pair root envelope
  obtain ⟨payload,hP,_⟩ := hNode
  exact ⟨cert,root,envelope,hCert,hRoot,hTree,payload,hP⟩

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

def rawProofConclusionIsF {n : ℕ} (conclusion root : Fin n) : DeltaFormula n :=
  bindActualPair root fun up j _=>.equal j (up conclusion)

theorem realize_rawProofConclusionIsF {D : Type certD} (R : D→D→Prop)
    {n : ℕ} (conclusion root : Fin n) (v : Fin n→D) :
    (rawProofConclusionIsF conclusion root).realize R v ↔
      ∃ tail,ModelsSetPair R (v root) (v conclusion) tail := by
  unfold rawProofConclusionIsF
  have read : (bindActualPair root (fun up j _=>.equal j (up conclusion))).realize R v ↔
      ∃ j tail,ModelsSetPair R (v root) j tail ∧ j=v conclusion := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s j t tail
    simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨j,tail,h,rfl⟩
    exact ⟨tail,h⟩
  · rintro ⟨tail,h⟩
    exact ⟨v conclusion,tail,h,rfl⟩

def rawProofCertificateF {m n : ℕ} (q : DeltaFormula (m+3))
    (old : Fin m→Fin n) (conclusion cert : Fin n) : DeltaFormula n :=
  bindActualPair cert fun up root envelope =>
    (rawCheckedProofEnvelopeF q (up ∘ old) root envelope).and
      (rawProofConclusionIsF (up conclusion) root)

theorem realize_rawProofCertificateF {D : Type certD} (R : D→D→Prop)
    {m n : ℕ} (q : DeltaFormula (m+3))
    (old : Fin m→Fin n) (conclusion cert : Fin n) (v : Fin n→D) :
    (rawProofCertificateF q old conclusion cert).realize R v ↔
      RawProofCertificate R
        (fun j e c=>q.realize R (Fin.snoc (Fin.snoc (Fin.snoc (v ∘ old) j) e) c))
        (v conclusion) (v cert) := by
  unfold rawProofCertificateF RawProofCertificate
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s root t env
  have kept : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) root) t) env ∘
      ((fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) ∘ old)=v ∘ old := by
    funext i
    simp only [Function.comp_apply,Fin.snoc_castSucc]
  simp only [DeltaFormula.realize,realize_rawCheckedProofEnvelopeF,
    realize_rawProofConclusionIsF,kept,Fin.snoc_castSucc,Fin.snoc_last]
  exact and_assoc

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.RawProofCertificate.sound
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawProofCertificateF
