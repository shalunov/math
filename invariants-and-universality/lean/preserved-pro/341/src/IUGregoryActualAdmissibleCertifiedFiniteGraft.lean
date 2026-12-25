import Mathlib.Tactic.Choose
import IUGregoryActualAdmissibleCertificateRootRead
import IUGregoryActualRawFiniteSyntaxObjects

universe graftD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- Zero, one and finite-many proof children use the same formation.
The chosen roots preserve their exact earlier sequents, and every
actual envelope member is certified for the same local rule program. -/
theorem actual_finite_proof_children
    {D : Type graftD} (R : D→D→Prop) (empty : D) (hEmpty : ∀ z,¬R z empty)
    (ins : HasInternalInsert R) (rule : D→D→D→Prop)
    {n : ℕ} (earlier : Fin n→D)
    (proved : ∀ i,∃ cert,RawProofCertificate R rule (earlier i) cert) :
    ∃ (roots : Fin n→D) (children pool : D),
      (∀ i,R (roots i) children ∧ ∃ tail,ModelsSetPair R (roots i) (earlier i) tail) ∧
      (∀ root,R root children→∃ envelope,R envelope pool ∧ R root envelope) ∧
      (∀ envelope,R envelope pool→RawProofEnvelope R rule envelope) ∧
      ∀ child,R child children→∃ i,child=roots i := by
  have chosen (i : Fin n) :
      ∃ root env tail,R root env ∧ RawProofEnvelope R rule env ∧ ModelsSetPair R root (earlier i) tail := by
    obtain ⟨_,root,env,_,hRoot,hTree,tail,hShape⟩ := proved i
    exact ⟨root,env,tail,hRoot,hTree,hShape⟩
  choose roots pools tails each using chosen
  obtain ⟨children,childRead⟩ := actual_finite_member_set R empty hEmpty ins roots
  obtain ⟨pool,poolRead⟩ := actual_finite_member_set R empty hEmpty ins pools
  refine ⟨roots,children,pool,
    fun i=>⟨(childRead _).mpr ⟨i,rfl⟩,tails i,(each i).2.2⟩,?_,?_,fun child=>(childRead child).mp⟩
  · intro child hChild
    obtain ⟨i,rfl⟩ := (childRead child).mp hChild
    exact ⟨pools i,(poolRead _).mpr ⟨i,rfl⟩,(each i).1⟩
  · intro envelope hEnv
    obtain ⟨i,rfl⟩ := (poolRead envelope).mp hEnv
    exact (each i).2.1

/-- After constructing the actual rule evidence and one physical
child collection, the complete certificate is formed by the same
native graft. No witness to well-foundedness is inserted in the code. -/
theorem actual_certified_graft
    {D : Type graftD} (R : D→D→Prop)
    (pair : ∀ a b,∃ c,ModelsSetPair R c a b)
    (ins : HasInternalInsert R) (union : HasInternalUnion R)
    {rule : D→D→D→Prop} {pool judgment evidence children : D}
    (hStep : rule judgment evidence children)
    (hPool : ∀ envelope,R envelope pool→RawProofEnvelope R rule envelope)
    (hChild : ∀ child,R child children→∃ envelope,R envelope pool ∧ R child envelope) :
    ∃ cert,RawProofCertificate R rule judgment cert := by
  obtain ⟨root,envelope,hr,shape,proof⟩ :=
    actual_rawProofEnvelope_graft pair ins union pool judgment evidence children hStep hPool hChild
  exact actual_rawProofCertificate_of_envelope pair hr shape proof

theorem actual_certified_finite_graft
    {D : Type graftD} (R : D→D→Prop)
    (pair : ∀ a b,∃ c,ModelsSetPair R c a b) (empty : D) (hEmpty : ∀ z,¬R z empty)
    (ins : HasInternalInsert R) (union : HasInternalUnion R)
    {rule : D→D→D→Prop} {judgment : D} {n : ℕ} (earlier : Fin n→D)
    (proved : ∀ i,∃ cert,RawProofCertificate R rule (earlier i) cert)
    (form : ∀ (roots : Fin n→D) children,
      (∀ i,R (roots i) children ∧ ∃ tail,ModelsSetPair R (roots i) (earlier i) tail) →
      (∀ child,R child children→∃ i,child=roots i) →
      ∃ evidence,rule judgment evidence children) :
    ∃ cert,RawProofCertificate R rule judgment cert := by
  obtain ⟨roots,children,pool,each,covered,poolOK,noJunk⟩ :=
    actual_finite_proof_children R empty hEmpty ins rule earlier proved
  obtain ⟨evidence,valid⟩ := form roots children each noJunk
  exact actual_certified_graft R pair ins union valid poolOK covered

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_finite_proof_children
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_certified_finite_graft
