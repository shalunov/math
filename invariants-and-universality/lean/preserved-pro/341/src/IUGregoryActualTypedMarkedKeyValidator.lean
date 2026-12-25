import IUGregoryActualTypedMarkedAtomValidator
import IUGregoryActualUpperWholeFormation

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawMarkedKeyValidation {D : Type u} (R : D→D→Prop)
    (omega z o two three key domain graph out cert : D) : Prop :=
  ∃ root width,ModelsSetPair R key root width ∧
    (((∀ a,¬R a domain) ∧ RawTypedMarkedAtom R omega z two width root) ∨
      RawUpperUnaryKeyStep R false omega o root width domain graph out cert ∨
      RawUpperUnaryKeyStep R true omega two root width domain graph out cert ∨
      RawUpperConjunctionKeyStep R three root width domain graph out cert)

namespace DeltaFormula

def rawMarkedKeyValidationF {n : ℕ} (om z o two three key domain graph out cert : Fin n) : DeltaFormula n :=
  bindActualPair key (fun a root width=>
    (((bAll (a domain) (fun _ x=>(DeltaFormula.equal x x).neg)).and
        (rawTypedMarkedAtomF (a om) (a z) (a two) width root)).bOr
     ((rawUpperUnaryKeyStepF false (a om) (a o) root width (a domain) (a graph) (a out) (a cert)).bOr
       ((rawUpperUnaryKeyStepF true (a om) (a two) root width (a domain) (a graph) (a out) (a cert)).bOr
         (rawUpperConjunctionKeyStepF (a three) root width (a domain) (a graph) (a out) (a cert))))))

theorem realize_rawMarkedKeyValidationF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (om z o two three key domain graph out cert : Fin n) (t : Fin n→D) :
    (rawMarkedKeyValidationF om z o two three key domain graph out cert).realize R t ↔
      RawMarkedKeyValidation R (t om) (t z) (t o) (t two) (t three) (t key)
        (t domain) (t graph) (t out) (t cert) := by
  unfold rawMarkedKeyValidationF RawMarkedKeyValidation
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intros
  simp [realize_bOr,realize_bAll,DeltaFormula.realize,realize_rawTypedMarkedAtomF,
    realize_rawUpperUnaryKeyStepF,realize_rawUpperConjunctionKeyStepF,Fin.snoc_castSucc,Fin.snoc_last]

def actualMarkedKeyValidatorF : DeltaFormula 6 :=
  bindActualNumeralF 0 0 (fun a z=>bindActualNumeralF 1 (a 0) (fun b o=>
    bindActualNumeralF 2 ((b ∘ a) 0) (fun c two=>bindActualNumeralF 3 ((c ∘ b ∘ a) 0) (fun d three=>
      rawMarkedKeyValidationF ((d ∘ c ∘ b ∘ a) 0) ((d ∘ c ∘ b) z) ((d ∘ c) o) (d two) three
        ((d ∘ c ∘ b ∘ a) 1) ((d ∘ c ∘ b ∘ a) 2) ((d ∘ c ∘ b ∘ a) 3)
        ((d ∘ c ∘ b ∘ a) 4) ((d ∘ c ∘ b ∘ a) 5)))))

theorem realize_actualMarkedKeyValidatorF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (key dom graph out cert : ℕ) :
    actualMarkedKeyValidatorF.realize (rawMem E) ![omega,key,dom,graph,out,cert] ↔
      RawMarkedKeyValidation (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3) key dom graph out cert := by
  unfold actualMarkedKeyValidatorF
  rw [realize_bindActualNumeralF H ext 0 _ _ _ rfl,realize_bindActualNumeralF H ext 1 _ _ _ rfl,
    realize_bindActualNumeralF H ext 2 _ _ _ rfl,realize_bindActualNumeralF H ext 3 _ _ _ rfl]
  simp only [realize_rawMarkedKeyValidationF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last] <;> rfl

end DeltaFormula

theorem RawMarkedKeyValidation.dependencies {D : Type u} {R : D→D→Prop}
    {om z o two three key domain graph out cert : D}
    (h : RawMarkedKeyValidation R om z o two three key domain graph out cert) :
    ∀ k,R k domain→FreshPhysicalKeyChild R o two three k key := by
  intro k hk
  obtain ⟨root,width,hKey,atomic|steps⟩ := h
  · exact (atomic.1 k hk).elim
  · have bounded : RawUpperKeyLocalInstruction R om z o two three z key domain graph out cert :=
      ⟨root,width,hKey,Or.inr steps⟩
    exact bounded.dependencies k hk

def ActualMarkedKeyReadback (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank) (key : ℕ) : Prop :=
  ∀ n p,ModelsSetPair (rawMem E) key p (nums n)→
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4)

theorem ActualMarkedKeyReadback.local_sound {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {B : RawBank} {omega key c g out cert : ℕ} (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (h : RawMarkedKeyValidation (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3)
      key c g out cert) (over : RawRunGraphOn (rawMem E) c g)
    (below : ∀ k v,RawRunValue (rawMem E) g k v→ActualMarkedKeyReadback E nums B k) :
    ActualMarkedKeyReadback E nums B key := by
  let R := rawMem E
  intro n p keyRead
  obtain ⟨a,w,hA,step⟩ := h
  obtain ⟨rfl,rfl⟩ := keyRead.components_unique hA
  rcases step with ⟨_,atom⟩|neg|binder|all
  · obtain ⟨k,l,args,shape,label⟩ := H.actual_typed_marked_atom_extract atom
    exact ⟨.atomNode shape,RawBank.mark_physical_atom parser shape label⟩
  · obtain ⟨a,w,next,hP,hKey,_,rfl,hV,_⟩ := neg
    obtain ⟨typed,mark⟩ := below cert next hV n a hKey
    exact ⟨.negNode hP typed,RawBank.mark_actual_unary_wrapper false parser hP mark⟩
  · obtain ⟨a,w,next,hP,hKey,_,hW,hV,_⟩ := binder
    have ew : w=nums (n+1) := ext _ _ (fun y=>(hW.2 y).trans (H.2.1 n y).symm)
    subst w
    obtain ⟨typed,mark⟩ := below cert next hV (n+1) a hKey
    exact ⟨.binderNode hP typed.as_existential_body,RawBank.mark_actual_unary_wrapper true parser hP mark⟩
  · obtain ⟨roster,hP,keys,_,_⟩ := all
    have read (a : ℕ) (ha : R a roster) :
        TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 a ∧
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (a+4) := by
      obtain ⟨k,hk,hKey⟩ := keys.2 a ha
      obtain ⟨v,hRead⟩ := over.2 k hk
      exact below k v hRead n a hKey
    exact ⟨.allNode hP (fun a ha=>(read a ha).1),RawBank.mark_actual_conjunction_root parser hP
      (fun a ha=>(read a ha).2)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedKeyReadback.local_sound
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_actualMarkedKeyValidatorF
