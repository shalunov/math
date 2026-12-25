import IUGregoryActualDirectFalseTapeKeyBanks

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawFalseTapeFlip {D : Type u} (R : D→D→Prop) (dom graph zero one out : D) : Prop :=
  (out=one ∧ RawRunSomeValue R dom graph zero) ∨
  (out=zero ∧ RawRunSomeValue R dom graph one)

def RawFalseTapeNodeCheck {D : Type u} (R : D→D→Prop)
    (omega zero one two three p pack width env dom graph out : D) : Prop :=
  ((∀ k,¬R k dom) ∧ RawFalseTapeAtomicRead R zero one two p env out) ∨
  ∃ tag child,ModelsSetPair R p tag child ∧
    ((tag=one ∧ RawNegAssignmentKeyBank R child pack dom ∧ RawFalseTapeFlip R dom graph zero one out) ∨
     (tag=two ∧ ∃ next,R next omega ∧ (∀ a,R a next ↔ R a width ∨ a=width) ∧
        RawExtendedAssignmentKeyBank R child width next env dom ∧ RawRunBooleanFold R false dom graph zero one out) ∨
     (tag=three ∧ RawSameAssignmentKeyBank R child pack dom ∧ RawRunBooleanFold R true dom graph zero one out))

def RawFalseTapeLocalCheck {D : Type u} (R : D→D→Prop)
    (omega zero one two three key dom graph out : D) : Prop :=
  ∃ p pack width env,ModelsSetPair R key p pack ∧ ModelsSetPair R pack width env ∧
    RawFalseTapeNodeCheck R omega zero one two three p pack width env dom graph out

namespace DeltaFormula

def rawFalseTapeFlipF {n : ℕ} (dom graph zero one out : Fin n) : DeltaFormula n :=
  ((DeltaFormula.equal out one).and (rawRunSomeValueF dom graph zero)).bOr
    ((DeltaFormula.equal out zero).and (rawRunSomeValueF dom graph one))

theorem realize_rawFalseTapeFlipF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (dom graph zero one out : Fin n) (t : Fin n→D) :
    (rawFalseTapeFlipF dom graph zero one out).realize R t ↔
      RawFalseTapeFlip R (t dom) (t graph) (t zero) (t one) (t out) := by
  simp only [rawFalseTapeFlipF,RawFalseTapeFlip,realize_bOr,DeltaFormula.realize,realize_rawRunSomeValueF]

def rawFalseTapeBinderCheckF {n : ℕ} (omega zero one child width env dom graph out : Fin n) :
    DeltaFormula n :=
  bExists omega (fun up next=>
    ((actualNumeralSuccessorF (up width) next).and
      (rawExtendedAssignmentKeyBankF (up child) (up width) next (up env) (up dom))).and
      (rawRunBooleanFoldF false (up dom) (up graph) (up zero) (up one) (up out)))

theorem realize_rawFalseTapeBinderCheckF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (omega zero one child width env dom graph out : Fin n) (t : Fin n→D) :
    (rawFalseTapeBinderCheckF omega zero one child width env dom graph out).realize R t ↔
      ∃ next,R next (t omega) ∧ (∀ a,R a next ↔ R a (t width) ∨ a=t width) ∧
        RawExtendedAssignmentKeyBank R (t child) (t width) next (t env) (t dom) ∧
        RawRunBooleanFold R false (t dom) (t graph) (t zero) (t one) (t out) := by
  simp only [rawFalseTapeBinderCheckF,realize_bExists,DeltaFormula.realize,
    realize_actualNumeralSuccessorF,realize_rawExtendedAssignmentKeyBankF,
    realize_rawRunBooleanFoldF,Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · rintro ⟨d,hd,⟨successor,keys⟩,fold⟩
    exact ⟨d,hd,successor,keys,fold⟩
  · rintro ⟨d,hd,successor,keys,fold⟩
    exact ⟨d,hd,⟨successor,keys⟩,fold⟩

def rawFalseTapeNodeCheckF {n : ℕ} (omega zero one two three p pack width env dom graph out : Fin n) :
    DeltaFormula n :=
  ((bAll dom (fun _ k=>(DeltaFormula.equal k k).neg)).and
    (rawFalseTapeAtomicReadF zero one two p env out)).bOr
  (bindActualPair p (fun a tag child=>
    (((DeltaFormula.equal tag (a one)).and (rawNegAssignmentKeyBankF child (a pack) (a dom))).and
      (rawFalseTapeFlipF (a dom) (a graph) (a zero) (a one) (a out))).bOr
    (((DeltaFormula.equal tag (a two)).and
      (rawFalseTapeBinderCheckF (a omega) (a zero) (a one) child (a width) (a env) (a dom) (a graph) (a out))).bOr
      (((DeltaFormula.equal tag (a three)).and (rawSameAssignmentKeyBankF child (a pack) (a dom))).and
        (rawRunBooleanFoldF true (a dom) (a graph) (a zero) (a one) (a out))))))

theorem realize_rawFalseTapeNodeCheckF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (omega zero one two three p pack width env dom graph out : Fin n) (t : Fin n→D) :
    (rawFalseTapeNodeCheckF omega zero one two three p pack width env dom graph out).realize R t ↔
      RawFalseTapeNodeCheck R (t omega) (t zero) (t one) (t two) (t three)
        (t p) (t pack) (t width) (t env) (t dom) (t graph) (t out) := by
  unfold rawFalseTapeNodeCheckF RawFalseTapeNodeCheck
  rw [realize_bOr]
  refine or_congr ?_ ?_
  · simp [DeltaFormula.realize,realize_bAll,realize_rawFalseTapeAtomicReadF]
  · refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s tag r child
    simp only [realize_bOr,DeltaFormula.realize,realize_rawNegAssignmentKeyBankF,
      realize_rawFalseTapeFlipF,realize_rawFalseTapeBinderCheckF,realize_rawSameAssignmentKeyBankF,
      realize_rawRunBooleanFoldF,Fin.snoc_castSucc,Fin.snoc_last,and_assoc]

def rawFalseTapeLocalCheckF {n : ℕ} (omega zero one two three key dom graph out : Fin n) : DeltaFormula n :=
  bindRawValuationKeyF key (fun a root pack width env=>
    rawFalseTapeNodeCheckF (a omega) (a zero) (a one) (a two) (a three)
      root pack width env (a dom) (a graph) (a out))

theorem realize_rawFalseTapeLocalCheckF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (omega zero one two three key dom graph out : Fin n) (t : Fin n→D) :
    (rawFalseTapeLocalCheckF omega zero one two three key dom graph out).realize R t ↔
      RawFalseTapeLocalCheck R (t omega) (t zero) (t one) (t two) (t three)
        (t key) (t dom) (t graph) (t out) := by
  unfold rawFalseTapeLocalCheckF RawFalseTapeLocalCheck
  refine realize_bindRawValuationKeyF R _ _ _ _ ?_
  intro s p r pk ss w rr env
  simp only [realize_rawFalseTapeNodeCheckF,Fin.snoc_castSucc,Fin.snoc_last]

def actualFalseTapeInstructionF : DeltaFormula 6 :=
  bindActualNumeralF 0 0 (fun a zero=>bindActualNumeralF 1 (a 0) (fun b one=>
    bindActualNumeralF 2 ((b ∘ a) 0) (fun c two=>bindActualNumeralF 3 ((c ∘ b ∘ a) 0) (fun d three=>
      rawFalseTapeLocalCheckF ((d ∘ c ∘ b ∘ a) 0) ((d ∘ c ∘ b) zero) ((d ∘ c) one) (d two) three
        ((d ∘ c ∘ b ∘ a) 1) ((d ∘ c ∘ b ∘ a) 2) ((d ∘ c ∘ b ∘ a) 3) ((d ∘ c ∘ b ∘ a) 4)))))

theorem realize_actualFalseTapeInstructionF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b) (key dom graph out spare : ℕ) :
    actualFalseTapeInstructionF.realize (rawMem E) ![omega,key,dom,graph,out,spare] ↔
      RawFalseTapeLocalCheck (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3) key dom graph out := by
  unfold actualFalseTapeInstructionF
  rw [realize_bindActualNumeralF H ext 0 _ _ _ rfl,
    realize_bindActualNumeralF H ext 1 _ _ _ rfl,
    realize_bindActualNumeralF H ext 2 _ _ _ rfl,
    realize_bindActualNumeralF H ext 3 _ _ _ rfl]
  simp only [realize_rawFalseTapeLocalCheckF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last] <;> rfl

end DeltaFormula

theorem RawFalseTapeLocalCheck.dependencies {D : Type u} {R : D→D→Prop}
    {omega z o b c key domain graph out : D}
    (h : RawFalseTapeLocalCheck R omega z o b c key domain graph out) :
    ∀ k,R k domain→RawValuationKeyBelow R o b c k key := by
  intro k hk
  obtain ⟨p,pack,width,env,hP,hEnv,hn⟩ := h
  have parent : RawValuationKey R key p width env := ⟨pack,hP,hEnv⟩
  rcases hn with ⟨empty,_⟩|⟨tag,body,hTag,hN|hB|hA⟩
  · exact (empty k hk).elim
  · obtain ⟨rfl,hKeys,_⟩ := hN
    exact ⟨p,width,env,body,width,env,parent,⟨pack,hKeys.1 k hk,hEnv⟩,Or.inl hTag⟩
  · obtain ⟨rfl,next,_,_,keys,_⟩ := hB
    obtain ⟨v,changed,_,hKey,_⟩ := keys.1 k hk
    exact ⟨p,width,env,body,next,changed,parent,hKey,Or.inr (Or.inl hTag)⟩
  · obtain ⟨rfl,hKeys,_⟩ := hA
    obtain ⟨a,ha,hKey⟩ := hKeys.1 k hk
    exact ⟨p,width,env,a,width,env,parent,⟨pack,hKey,hEnv⟩,Or.inr (Or.inr ⟨body,hTag,ha⟩)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_actualFalseTapeInstructionF
#print axioms InvariantsUniversality.GregoryFragment.RawFalseTapeLocalCheck.dependencies
