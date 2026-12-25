import IUGregoryActualBoundedTypedConnectiveTruth
import IUGregoryActualLowerAtomRewriteInstruction

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Physical implementation of ∀ over the final slot:
negation, existential, negation, in that order from the old child. -/
def RawAllOneWrap {D : Type u} (R : D→D→Prop) (neg binder child root : D) : Prop :=
  ∃ a b,ModelsSetPair R a neg child ∧ ModelsSetPair R b binder a ∧ ModelsSetPair R root neg b

theorem actual_allOne_wrap_exists {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (neg binder child : D) :
    ∃ root,RawAllOneWrap R neg binder child root := by
  obtain ⟨a,ha⟩ := pair neg child
  obtain ⟨b,hb⟩ := pair binder a
  obtain ⟨root,hr⟩ := pair neg b
  exact ⟨root,a,b,ha,hb,hr⟩

namespace DeltaFormula

def rawAllOneWrapF {n : ℕ} (neg binder child root : Fin n) : DeltaFormula n :=
  bindActualPair root (fun up t b =>
    (.and (.equal t (up neg))
      (bindActualPair b (fun lift t' a =>
        (.and (.equal t' (lift (up binder))) (actualPair a (lift (up neg)) (lift (up child))))))))

theorem realize_rawAllOneWrapF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (neg binder child root : Fin n) (t : Fin n→D) :
    (rawAllOneWrapF neg binder child root).realize R t ↔
      RawAllOneWrap R (t neg) (t binder) (t child) (t root) := by
  have inner (m : ℕ) (s : Fin m→D) (bn na ch k : Fin m) :
      (bindActualPair k (fun lift tag arg =>
        (.and (.equal tag (lift bn)) (actualPair arg (lift na) (lift ch))))).realize R s ↔
        ∃ a,ModelsSetPair R (s k) (s bn) a ∧ ModelsSetPair R a (s na) (s ch) := by
    refine (realize_bindActualPair_of_exactRead R _ _ _
      (fun tag a=>tag=s bn ∧ ModelsSetPair R a (s na) (s ch)) ?_).trans ?_
    · intro ss tag rr a
      simp [DeltaFormula.realize,realize_actualPair]
    · constructor
      · rintro ⟨tag,a,hP,rfl,hA⟩
        exact ⟨a,hP,hA⟩
      · rintro ⟨a,hP,hA⟩
        exact ⟨s bn,a,hP,rfl,hA⟩
  unfold rawAllOneWrapF
  refine (realize_bindActualPair_of_exactRead R _ _ _
    (fun tag b=>tag=t neg ∧
      ∃ a,ModelsSetPair R b (t binder) a ∧ ModelsSetPair R a (t neg) (t child)) ?_).trans ?_
  · intro ss tag rr b
    simp [DeltaFormula.realize,inner]
  · constructor
    · rintro ⟨tag,b,hP,rfl,a,hB,hA⟩
      exact ⟨a,b,hA,hB,hP⟩
    · rintro ⟨a,b,hA,hB,hP⟩
      exact ⟨t neg,b,hP,rfl,a,hB,hA⟩

end DeltaFormula

namespace ActualMarkedFormulaRead

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

include H parser tags hn hb hnb in
theorem read_given_negation {n r : ℕ} {p : Formula n}
    (A : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (root : ModelsSetPair (rawMem E) r (nums 1) A.root) :
    ∃ P : ActualMarkedFormulaRead.{u} (E:=E) nums B p.neg,P.root=r := by
  refine ⟨⟨r,.negNode root A.typed,RawBank.mark_actual_unary_wrapper false parser root A.marked,?_⟩,rfl⟩
  intro D I hEq t
  exact (OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb root A.typed I t).trans
    (not_congr (A.truth D I hEq t))

include H parser tags hn hb hnb in
theorem read_given_existential {n r : ℕ} {p : Formula (n+1)}
    (A : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (root : ModelsSetPair (rawMem E) r (nums 2) A.root) :
    ∃ P : ActualMarkedFormulaRead.{u} (E:=E) nums B p.existsOne,P.root=r := by
  have typed := A.typed.as_existential_body
  have marked := RawBank.mark_actual_unary_wrapper true parser root A.marked
  obtain ⟨q,code,_⟩ := A.typed.rawCodes_signed.{u} parser
  refine ⟨⟨r,.binderNode root typed,marked,?_⟩,rfl⟩
  intro D I hEq t
  refine (OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb root typed I t).trans ?_
  apply exists_congr
  intro a
  exact (typed.true_sign_of_same_code parser H tags hn hb hnb code I (Fin.snoc t a)).trans
    ((A.typed.true_sign_of_same_code parser H tags hn hb hnb code I (Fin.snoc t a)).symm.trans
      (A.truth D I hEq (Fin.snoc t a)))

include H parser tags hn hb hnb in
theorem read_given_allOne {n r : ℕ} {p : Formula (n+1)}
    (A : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (root : RawAllOneWrap (rawMem E) (nums 1) (nums 2) A.root r) :
    ∃ P : ActualMarkedFormulaRead.{u} (E:=E) nums B p.allOne,P.root=r := by
  obtain ⟨a,b,ha,hb',hr⟩ := root
  obtain ⟨P1,e1⟩ := read_given_negation H parser tags hn hb hnb A ha
  have hb'' : ModelsSetPair (rawMem E) b (nums 2) P1.root := e1.symm ▸ hb'
  obtain ⟨P2,e2⟩ := read_given_existential H parser tags hn hb hnb P1 hb''
  have hr' : ModelsSetPair (rawMem E) r (nums 1) P2.root := e2.symm ▸ hr
  exact read_given_negation H parser tags hn hb hnb P2 hr'

end ActualMarkedFormulaRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawAllOneWrapF
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.read_given_allOne
