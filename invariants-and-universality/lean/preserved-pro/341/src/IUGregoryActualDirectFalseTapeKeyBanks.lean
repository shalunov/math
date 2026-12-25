import IUGregoryActualValuationKeyChildren
import IUGregoryActualDirectFalseTapeBooleanFold
import IUGregoryActualNumeralBind

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawSameAssignmentKeyBank {D : Type u} (R : D→D→Prop) (src pack domain : D) : Prop :=
  (∀ k,R k domain→∃ p,R p src ∧ ModelsSetPair R k p pack) ∧
  ∀ p,R p src→∃ k,R k domain ∧ ModelsSetPair R k p pack

def RawNegAssignmentKeyBank {D : Type u} (R : D→D→Prop) (body pack domain : D) : Prop :=
  (∀ k,R k domain→ModelsSetPair R k body pack) ∧ ∃ k,R k domain

def RawExtendedAssignmentKeyBank {D : Type u} (R : D→D→Prop)
    (child width nextWidth old domain : D) : Prop :=
  (∀ k,R k domain→∃ val env,R val nextWidth ∧
    RawValuationKey R k child nextWidth env ∧ RawTupleSnoc R old width val env) ∧
  ∀ val,R val nextWidth→∃ k env,R k domain ∧
    RawValuationKey R k child nextWidth env ∧ RawTupleSnoc R old width val env

namespace DeltaFormula

def bindRawValuationKeyF {n : ℕ} (key : Fin n)
    (read : (Fin n→Fin (n+4+4))→Fin (n+4+4)→Fin (n+4+4)→Fin (n+4+4)→
      Fin (n+4+4)→DeltaFormula (n+4+4)) : DeltaFormula n :=
  bindActualPair key (fun a p pack=>bindActualPair pack (fun b width env=>
    read (b ∘ a) (b p) (b pack) width env))

theorem realize_bindRawValuationKeyF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (key : Fin n) (read : (Fin n→Fin (n+4+4))→Fin (n+4+4)→Fin (n+4+4)→Fin (n+4+4)→
      Fin (n+4+4)→DeltaFormula (n+4+4)) (t : Fin n→D)
    (Q : D→D→D→D→Prop)
    (hQ : ∀ s p r pack ss width rr env,
      (read (fun i=>i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        (Fin.last (n+3)).castSucc.castSucc.castSucc.castSucc
        (Fin.last (n+4+1)).castSucc.castSucc (Fin.last (n+4+3))).realize R
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t s) p) r) pack) ss) width) rr) env) ↔
      Q p pack width env) :
    (bindRawValuationKeyF key read).realize R t ↔
      ∃ p pack width env,ModelsSetPair R (t key) p pack ∧
        ModelsSetPair R pack width env ∧ Q p pack width env := by
  unfold bindRawValuationKeyF
  refine (realize_bindActualPair_of_exactRead R _ _ _
    (fun p pack=>∃ width env,ModelsSetPair R pack width env ∧ Q p pack width env) ?_).trans ?_
  · intro s p r pack
    refine (realize_bindActualPair_of_exactRead R _ _ _ (Q p pack) ?_).trans ?_
    · intro ss width rr env
      exact hQ s p r pack ss width rr env
    · simp only [Fin.snoc_last]
  · constructor
    · rintro ⟨p,pack,hPair,width,env,hEnv,h⟩
      exact ⟨p,pack,width,env,hPair,hEnv,h⟩
    · rintro ⟨p,pack,width,env,hPair,hEnv,h⟩
      exact ⟨p,pack,hPair,width,env,hEnv,h⟩

def rawSameAssignmentKeyBankF {n : ℕ} (src pack domain : Fin n) : DeltaFormula n :=
  (bAll domain (fun a k=>bExists (a src) (fun b p=>actualPair (b k) p ((b ∘ a) pack)))).and
    (bAll src (fun a p=>bExists (a domain) (fun b k=>actualPair k (b p) ((b ∘ a) pack))))

theorem realize_rawSameAssignmentKeyBankF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (src pack domain : Fin n) (t : Fin n→D) :
    (rawSameAssignmentKeyBankF src pack domain).realize R t ↔
      RawSameAssignmentKeyBank R (t src) (t pack) (t domain) := by
  simp only [rawSameAssignmentKeyBankF,RawSameAssignmentKeyBank,DeltaFormula.realize,
    realize_bAll,realize_bExists,realize_actualPair,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]

def rawNegAssignmentKeyBankF {n : ℕ} (body pack domain : Fin n) : DeltaFormula n :=
  (bAll domain (fun a k=>actualPair k (a body) (a pack))).and
    (bExists domain (fun _ _=>.equal domain.castSucc domain.castSucc))

theorem realize_rawNegAssignmentKeyBankF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (body pack domain : Fin n) (t : Fin n→D) :
    (rawNegAssignmentKeyBankF body pack domain).realize R t ↔
      RawNegAssignmentKeyBank R (t body) (t pack) (t domain) := by
  simp only [rawNegAssignmentKeyBankF,RawNegAssignmentKeyBank,DeltaFormula.realize,
    realize_bAll,realize_bExists,realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last,
    eq_self_iff_true,and_true]

def rawExtensionGivenValueF {n : ℕ} (k child width nextWidth old val : Fin n) : DeltaFormula n :=
  bindRawValuationKeyF k (fun lift p _ w env=>
    ((DeltaFormula.equal p (lift child)).and (.equal w (lift nextWidth))).and
      (rawTupleSnocF (lift old) (lift width) (lift val) env))

theorem realize_rawExtensionGivenValueF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (k child width nextWidth old val : Fin n) (t : Fin n→D) :
    (rawExtensionGivenValueF k child width nextWidth old val).realize R t ↔
      ∃ env,RawValuationKey R (t k) (t child) (t nextWidth) env ∧
        RawTupleSnoc R (t old) (t width) (t val) env := by
  unfold rawExtensionGivenValueF
  refine (realize_bindRawValuationKeyF R _ _ _
    (fun p _ w env=>(p=t child ∧ w=t nextWidth) ∧ RawTupleSnoc R (t old) (t width) (t val) env) ?_).trans ?_
  · intro s p rr pk ss w rr' env
    simp only [DeltaFormula.realize,realize_rawTupleSnocF,Fin.snoc_last,Fin.snoc_castSucc]
  · constructor
    · rintro ⟨p,pk,w,env,hP,hEnv,⟨rfl,rfl⟩,h⟩
      exact ⟨env,⟨pk,hP,hEnv⟩,h⟩
    · rintro ⟨env,⟨pk,hP,hEnv⟩,h⟩
      exact ⟨t child,pk,t nextWidth,env,hP,hEnv,⟨rfl,rfl⟩,h⟩

def rawExtendedAssignmentKeyBankF {n : ℕ} (child width nextWidth old domain : Fin n) : DeltaFormula n :=
  (bAll domain (fun a k=>bExists (a nextWidth) (fun b val=>
    rawExtensionGivenValueF (b k) ((b ∘ a) child) ((b ∘ a) width)
      ((b ∘ a) nextWidth) ((b ∘ a) old) val))).and
  (bAll nextWidth (fun a val=>bExists (a domain) (fun b k=>
    rawExtensionGivenValueF k ((b ∘ a) child) ((b ∘ a) width)
      ((b ∘ a) nextWidth) ((b ∘ a) old) (b val))))

theorem realize_rawExtendedAssignmentKeyBankF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (child width nextWidth old domain : Fin n) (t : Fin n→D) :
    (rawExtendedAssignmentKeyBankF child width nextWidth old domain).realize R t ↔
      RawExtendedAssignmentKeyBank R (t child) (t width) (t nextWidth) (t old) (t domain) := by
  simp only [rawExtendedAssignmentKeyBankF,RawExtendedAssignmentKeyBank,DeltaFormula.realize,
    realize_bAll,realize_bExists,realize_rawExtensionGivenValueF,Function.comp_apply,
    Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · rintro ⟨only,each⟩
    exact ⟨fun k hk=>by
      obtain ⟨v,hv,w,hw,ht⟩ := only k hk
      exact ⟨v,w,hv,hw,ht⟩,fun v hv=>by
      obtain ⟨k,hk,w,hw,ht⟩ := each v hv
      exact ⟨k,w,hk,hw,ht⟩⟩
  · rintro ⟨only,each⟩
    exact ⟨fun k hk=>by
      obtain ⟨v,w,hv,hw,ht⟩ := only k hk
      exact ⟨v,hv,w,hw,ht⟩,fun v hv=>by
      obtain ⟨k,w,hk,hw,ht⟩ := each v hv
      exact ⟨k,hk,w,hw,ht⟩⟩

end DeltaFormula

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_bindRawValuationKeyF
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawExtendedAssignmentKeyBankF
