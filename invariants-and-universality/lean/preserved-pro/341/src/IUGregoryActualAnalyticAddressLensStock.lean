import IUGregoryActualAnalyticLiteralAddressDigit
import IUGregoryAnalyticCommitmentSentence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical
universe lensU lensI
namespace Formula

def HasBorelAddressReads {X : Type lensU} [MeasurableSpace X]
    {n : ℕ} (p : X→Formula n) : Prop :=
  ∀ w,Measurable (fun x=>addressDigit w (p x))

theorem constant_hasBorelAddressReads {X : Type lensU} [MeasurableSpace X]
    {n : ℕ} (p : Formula n) : HasBorelAddressReads (fun _ : X=>p) :=
  fun _=>measurable_const

theorem select_constant_hasBorelAddressReads {X : Type lensU} [MeasurableSpace X]
    {n : ℕ} {S : Set X} (mS : MeasurableSet S) (p q : Formula n) :
    HasBorelAddressReads (fun x=>if x∈S then p else q) := by
  intro w
  have e : (fun x=>addressDigit w (if x∈S then p else q)) =
      S.piecewise (fun _=>addressDigit w p) (fun _=>addressDigit w q) := by
    funext x
    by_cases h : x∈S <;> simp [h,Set.piecewise]
  rw [e]
  exact measurable_const.piecewise mS measurable_const

theorem conjunction_hasBorelAddressReads {X : Type lensU} [MeasurableSpace X]
    {n : ℕ} (p : ℕ→X→Formula n) (h : ∀ i,HasBorelAddressReads (p i)) :
    HasBorelAddressReads (fun x=>.conjunction (fun i=>p i x)) := by
  intro w
  cases w with
  | nil => exact measurable_const
  | cons i w => exact h i w

theorem andTwo_hasBorelAddressReads {X : Type lensU} [MeasurableSpace X]
    {n : ℕ} (p q : X→Formula n) (hp : HasBorelAddressReads p) (hq : HasBorelAddressReads q) :
    HasBorelAddressReads (fun x=>(p x).andTwo (q x)) := by
  apply conjunction_hasBorelAddressReads (fun i x=>if i=0 then p x else q x)
  intro i
  by_cases h : i=0
  · simpa only [ite_eq_left h] using hp
  · simpa only [ite_eq_right h] using hq

theorem allIndexed_hasBorelAddressReads {X : Type lensU} [MeasurableSpace X]
    {I : Type lensI} [Countable I] {n : ℕ} (p : I→X→Formula n)
    (h : ∀ i,HasBorelAddressReads (p i)) :
    HasBorelAddressReads (fun x=>.allIndexed (fun i=>p i x)) := by
  let e := Classical.choose (exists_surjective_nat (Option I))
  change HasBorelAddressReads (fun x=>.conjunction fun k=>match e k with
    | none=>Formula.triv n
    | some i=>p i x)
  apply conjunction_hasBorelAddressReads
  intro k
  cases eq : e k with
  | none => simpa only [eq] using (constant_hasBorelAddressReads (X:=X) (Formula.triv n))
  | some i => simpa only [eq] using h i

end Formula

private noncomputable def fixedAvoidLeaf (n : ℕ) (w : List ℕ) (b : ForbiddenCylinder)
    (hn : b.width≤n) (hw : b.width≤w.length) : Formula 0 :=
  Formula.allTuple ((Formula.inj n).implies ((relationAsk w).implies
    (.neg ((Formula.allIndexed fun (i : Fin b.width) =>
      .allIndexed fun (j : Fin b.width) => signRead (Fin.castLE hn i) j.val (b.bits i j)).andTwo
        (Formula.closedTruth n (∀ i : Fin b.width,
          w[i.val]'(i.isLt.trans_le hw)=b.digits i))))))

theorem avoidSentence_hasBorelAddressReads {X : Type lensU} [MeasurableSpace X]
    (F : X→Set ForbiddenCylinder) (hF : ∀ b,MeasurableSet {x | b∈F x}) :
    Formula.HasBorelAddressReads (fun x=>avoidSentence (F x)) := by
  unfold avoidSentence
  apply Formula.allIndexed_hasBorelAddressReads
  intro n
  apply Formula.allIndexed_hasBorelAddressReads
  intro w
  apply Formula.allIndexed_hasBorelAddressReads
  intro b
  by_cases hn : b.width≤n <;> by_cases hw : b.width≤w.length
  · have e : (fun x=>if h : b∈F x ∧ b.width≤n ∧ b.width≤w.length then
        fixedAvoidLeaf n w b h.2.1 h.2.2 else Formula.triv 0) =
        fun x=>if b∈F x then fixedAvoidLeaf n w b hn hw else Formula.triv 0 := by
      funext x
      by_cases hb : b∈F x <;> simp [hb,hn,hw]
    change Formula.HasBorelAddressReads
      (fun x=>if h : b∈F x ∧ b.width≤n ∧ b.width≤w.length then
        fixedAvoidLeaf n w b h.2.1 h.2.2 else Formula.triv 0)
    rw [e]
    exact Formula.select_constant_hasBorelAddressReads (hF b) _ _
  all_goals
    simpa [hn,hw] using (Formula.constant_hasBorelAddressReads (X:=X) (Formula.triv 0))

theorem analyticCommitmentSentence_hasBorelAddressReads {X : Type lensU} [MeasurableSpace X]
    (F : X→Set ForbiddenCylinder) (hF : ∀ b,MeasurableSet {x | b∈F x}) :
    Formula.HasBorelAddressReads (fun x=>analyticCommitmentSentence (F x)) := by
  unfold analyticCommitmentSentence commitmentSentence
  apply Formula.andTwo_hasBorelAddressReads _ _ (Formula.constant_hasBorelAddressReads _)
  apply Formula.andTwo_hasBorelAddressReads _ _ (Formula.constant_hasBorelAddressReads _)
  apply Formula.andTwo_hasBorelAddressReads _ _ (Formula.constant_hasBorelAddressReads _)
  apply Formula.andTwo_hasBorelAddressReads _ _ (Formula.constant_hasBorelAddressReads _)
  apply Formula.andTwo_hasBorelAddressReads _ _ (Formula.constant_hasBorelAddressReads _)
  exact avoidSentence_hasBorelAddressReads F hF

theorem analyticCommitmentSentence_addressCode_borel {X : Type lensU} [MeasurableSpace X]
    (F : X→Set ForbiddenCylinder) (hF : ∀ b,MeasurableSet {x | b∈F x}) :
    Measurable (fun (x : X) (w : List ℕ)=> Formula.addressDigit w (analyticCommitmentSentence (F x))) :=
  measurable_pi_iff.mpr (analyticCommitmentSentence_hasBorelAddressReads F hF)

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.analyticCommitmentSentence_addressCode_borel


namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe planI

inductive FixedAddressEntry where
  | literalDigit : ℕ → FixedAddressEntry
  | branchDigit : ForbiddenCylinder → ℕ → ℕ → FixedAddressEntry

noncomputable def FixedAddressEntry.value (F : Set ForbiddenCylinder) : FixedAddressEntry→ℕ
  | .literalDigit k => k
  | .branchDigit b y n => if b∈F then y else n

namespace Formula

def HasFixedAddressTemplate {n : ℕ} (p : Set ForbiddenCylinder→Formula n) : Prop :=
  ∀ w,∃ e : FixedAddressEntry,∀ F,addressDigit w (p F)=e.value F

theorem constant_fixedAddressTemplate {n : ℕ} (p : Formula n) :
    HasFixedAddressTemplate (fun _=>p) :=
  fun w=>⟨.literalDigit (addressDigit w p),fun _=>rfl⟩

theorem test_fixedAddressTemplate {n : ℕ} (b : ForbiddenCylinder) (p q : Formula n) :
    HasFixedAddressTemplate (fun F=>if b∈F then p else q) := by
  intro w
  refine ⟨.branchDigit b (addressDigit w p) (addressDigit w q),?_⟩
  intro F
  by_cases h : b∈F <;> simp [FixedAddressEntry.value,h]

theorem conjunction_fixedAddressTemplate {n : ℕ} (p : ℕ→Set ForbiddenCylinder→Formula n)
    (hp : ∀ i,HasFixedAddressTemplate (p i)) :
    HasFixedAddressTemplate (fun F=>.conjunction (fun i=>p i F)) := by
  intro w
  cases w with
  | nil => exact ⟨.literalDigit (Encodable.encode [n,3]+1),fun _=>rfl⟩
  | cons i w => exact hp i w

theorem andTwo_fixedAddressTemplate {n : ℕ} (p q : Set ForbiddenCylinder→Formula n)
    (hp : HasFixedAddressTemplate p) (hq : HasFixedAddressTemplate q) :
    HasFixedAddressTemplate (fun F=>(p F).andTwo (q F)) := by
  apply conjunction_fixedAddressTemplate (fun i F=>if i=0 then p F else q F)
  intro i
  by_cases h : i=0
  · simpa only [ite_eq_left h] using hp
  · simpa only [ite_eq_right h] using hq

theorem allIndexed_fixedAddressTemplate {I : Type planI} [Countable I]
    {n : ℕ} (p : I→Set ForbiddenCylinder→Formula n) (h : ∀ i,HasFixedAddressTemplate (p i)) :
    HasFixedAddressTemplate (fun F=>.allIndexed (fun i=>p i F)) := by
  let e := Classical.choose (exists_surjective_nat (Option I))
  change HasFixedAddressTemplate (fun F=>.conjunction fun k=>match e k with
    | none=>Formula.triv n
    | some i=>p i F)
  apply conjunction_fixedAddressTemplate
  intro k
  cases eq : e k with
  | none => simpa only [eq] using constant_fixedAddressTemplate (Formula.triv n)
  | some i => simpa only [eq] using h i
end Formula

theorem avoidSentence_fixedAddressTemplate : Formula.HasFixedAddressTemplate avoidSentence := by
  unfold avoidSentence
  apply Formula.allIndexed_fixedAddressTemplate
  intro n
  apply Formula.allIndexed_fixedAddressTemplate
  intro w
  apply Formula.allIndexed_fixedAddressTemplate
  intro b
  by_cases hn : b.width≤n <;> by_cases hw : b.width≤w.length
  · have eq : (fun F : Set ForbiddenCylinder=>if h : b∈F ∧ b.width≤n ∧ b.width≤w.length then
        fixedAvoidLeaf n w b h.2.1 h.2.2 else Formula.triv 0) =
        fun F=>if b∈F then fixedAvoidLeaf n w b hn hw else Formula.triv 0 := by
      funext F
      by_cases hb : b∈F <;> simp [hb,hn,hw]
    change Formula.HasFixedAddressTemplate
      (fun F=>if h : b∈F ∧ b.width≤n ∧ b.width≤w.length then
        fixedAvoidLeaf n w b h.2.1 h.2.2 else Formula.triv 0)
    rw [eq]
    exact Formula.test_fixedAddressTemplate b _ _
  all_goals simpa [hn,hw] using Formula.constant_fixedAddressTemplate (Formula.triv 0)

theorem analyticCommitmentSentence_fixedAddressTemplate :
    Formula.HasFixedAddressTemplate analyticCommitmentSentence := by
  unfold analyticCommitmentSentence commitmentSentence
  apply Formula.andTwo_fixedAddressTemplate _ _ (Formula.constant_fixedAddressTemplate _)
  apply Formula.andTwo_fixedAddressTemplate _ _ (Formula.constant_fixedAddressTemplate _)
  apply Formula.andTwo_fixedAddressTemplate _ _ (Formula.constant_fixedAddressTemplate _)
  apply Formula.andTwo_fixedAddressTemplate _ _ (Formula.constant_fixedAddressTemplate _)
  apply Formula.andTwo_fixedAddressTemplate _ _ (Formula.constant_fixedAddressTemplate _)
  exact avoidSentence_fixedAddressTemplate

noncomputable def fixedAddressInputIndex (e : ℕ→ForbiddenCylinder) (onto : Surjective e) :
    FixedAddressEntry→Option ℕ
  | .literalDigit _ => none
  | .branchDigit b _ _ => some ((onto b).choose)

def FixedAddressEntry.yesDigit : FixedAddressEntry→ℕ
  | .literalDigit k => k
  | .branchDigit _ y _ => y

def FixedAddressEntry.noDigit : FixedAddressEntry→ℕ
  | .literalDigit k => k
  | .branchDigit _ _ n => n

/-- One single fixed table (a test address and its two literal output
numbers) works for every forbidden bank. No classical choice depends
on the varying bank, or on its proof-derived model. -/
theorem analyticCommitmentSentence_uniform_single_test
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e) :
    ∃ (test : List ℕ→Option ℕ) (yes no : List ℕ→ℕ),
      ∀ F w,Formula.addressDigit w (analyticCommitmentSentence F) =
        if ∃ n,test w=some n ∧e n∈F then yes w else no w := by
  choose table spec using analyticCommitmentSentence_fixedAddressTemplate
  refine ⟨fun w=>fixedAddressInputIndex e onto (table w),
    fun w=>(table w).yesDigit,fun w=>(table w).noDigit,?_⟩
  intro F w
  rw [spec w F]
  cases h : table w with
  | literalDigit k => simp [h,fixedAddressInputIndex,FixedAddressEntry.value,
      FixedAddressEntry.noDigit]
  | branchDigit b y n =>
    have read : e ((onto b).choose)=b := (onto b).choose_spec
    simp [h,fixedAddressInputIndex,FixedAddressEntry.value,
      FixedAddressEntry.yesDigit,FixedAddressEntry.noDigit,read]

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.analyticCommitmentSentence_uniform_single_test
