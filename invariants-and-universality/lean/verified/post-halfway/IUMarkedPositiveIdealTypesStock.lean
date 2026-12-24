import IUMarkedFreezeClassificationClauseIIStock
import IUMarkedFreezeTheorem948Stock

namespace InvariantsUniversality.MarkedFreeze
open Set Function MeasureTheory
open MarkedRoster (Base Row Marked R T HeadT sameBase headMarked moveMarkToHead)
open scoped Classical
noncomputable section

def IsFinIdeal (I : BorelNatIdeal) : Prop := ∀ D : Set ℕ, I.small D ↔ D.Finite

def IsFinPlusFullIdeal (I : BorelNatIdeal) : Prop :=
  ∃ e : ℕ⊕ℕ ≃ ℕ, ∀ D : Set ℕ, I.small D ↔ {i | e (.inl i) ∈ D}.Finite

def IsJThreeIdeal (I : BorelNatIdeal) : Prop :=
  ∃ e : ℕ×ℕ ≃ ℕ, ∀ D : Set ℕ, I.small D ↔ ∀ r, {i | e (r,i) ∈ D}.Finite

theorem head_marked_bireduction : BorelRed HeadT.r T.r ∧ BorelRed T.r HeadT.r :=
  ⟨⟨headMarked,MarkedRoster.measurable_headMarked,fun _ _=>Iff.rfl⟩,
    ⟨moveMarkToHead,MarkedRoster.measurable_moveMarkToHead,MarkedRoster.moveMarkToHead_reduces⟩⟩

theorem idealHead_fin_iff (I : BorelNatIdeal) (hI : IsFinIdeal I) (a b : Base) :
    IdealHead I a b ↔ HeadT a b :=
  (and_congr_right fun _=>hI _).trans (headT_finite a b).symm

theorem idealHead_fin_bireduction (I : BorelNatIdeal) (hI : IsFinIdeal I) :
    BorelRed (IdealHead I) T.r ∧ BorelRed T.r (IdealHead I) :=
  ⟨(show BorelRed (IdealHead I) HeadT.r from ⟨id,measurable_id,idealHead_fin_iff I hI⟩).trans
    head_marked_bireduction.1,head_marked_bireduction.2.trans
    ⟨id,measurable_id,fun a b=>(idealHead_fin_iff I hI a b).symm⟩⟩

def flattenEvenOdd (x y : Base) : Base :=
  fun n=>if n%2=0 then x (n/2) else y (n/2)

theorem flattenEvenOdd_measurable : Measurable (fun p : Base×Base=>flattenEvenOdd p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro n
  by_cases h : n%2=0
  · rw [show (fun a : Base×Base=>flattenEvenOdd a.1 a.2 n) = (fun a=>a.1 (n/2)) from
      funext fun _=>ite_eq_left h]
    exact (measurable_pi_apply (X:=fun _ : ℕ=>Row) (n/2)).comp measurable_fst
  · rw [show (fun a : Base×Base=>flattenEvenOdd a.1 a.2 n) = (fun a=>a.2 (n/2)) from
      funext fun _=>ite_eq_right h]
    exact (measurable_pi_apply (X:=fun _ : ℕ=>Row) (n/2)).comp measurable_snd

theorem flattenEvenOdd_even (x y : Base) (n : ℕ) : flattenEvenOdd x y (2*n)=x n := by
  rw [flattenEvenOdd,ite_eq_left (by omega),show 2*n/2=n by omega]

theorem flattenEvenOdd_odd (x y : Base) (n : ℕ) : flattenEvenOdd x y (2*n+1)=y n := by
  rw [flattenEvenOdd,ite_eq_right (by omega),show (2*n+1)/2=n by omega]

theorem flattenEvenOdd_sameBase (x x' y y' : Base) :
    sameBase (flattenEvenOdd x y) (flattenEvenOdd x' y') ↔ sameBase x x' ∧ sameBase y y' := by
  constructor
  · intro h
    exact ⟨fun i=>by simpa only [flattenEvenOdd_even] using h (2*i),
      fun i=>by simpa only [flattenEvenOdd_odd] using h (2*i+1)⟩
  · rintro ⟨hx,hy⟩ n
    by_cases h : n%2=0
    · simpa only [flattenEvenOdd,ite_eq_left h] using hx (n/2)
    · simpa only [flattenEvenOdd,ite_eq_right h] using hy (n/2)

theorem flattenEvenOdd_heads (x x' y y' : Base)
    (hy : ∀ i,(y i).val 0=(y' i).val 0) :
    (headDifferences (flattenEvenOdd x y) (flattenEvenOdd x' y')).Finite ↔
      (headDifferences x x').Finite := by
  have he : headDifferences (flattenEvenOdd x y) (flattenEvenOdd x' y') =
      (fun i : ℕ=>2*i) '' headDifferences x x' := by
    ext n
    constructor
    · intro h
      change (flattenEvenOdd x y n).val 0 ≠ (flattenEvenOdd x' y' n).val 0 at h
      by_cases hn : n%2=0
      · exact ⟨n/2,by simpa only [flattenEvenOdd,ite_eq_left hn,headDifferences,mem_ofPred_eq] using h,
          show 2*(n/2)=n by omega⟩
      · exact (h (by simpa only [flattenEvenOdd,ite_eq_right hn] using hy (n/2))).elim
    · rintro ⟨i,hi,rfl⟩
      simpa only [headDifferences,mem_ofPred_eq,flattenEvenOdd_even] using hi
  rw [he]
  exact Set.finite_image_iff (show InjOn (fun i : ℕ=>2*i) _ from fun i _ j _ h=>by change 2*i=2*j at h; omega)

theorem headT_absorbs_base :
    BorelRed (fun x y : Base×Base=>HeadT x.1 y.1 ∧ sameBase x.2 y.2) HeadT.r := by
  obtain ⟨q,hq,_,hqR⟩ := MarkedRoster.exists_embedding_base_to_EThree
  let p (a : Base) : Base := fun i=>protectedRow (q a i)
  have hmp : Measurable p := measurable_pi_iff.mpr fun i=>
    protectedRow_measurable.comp ((measurable_pi_apply i).comp hq)
  have hp (a b : Base) : sameBase (p a) (p b) ↔ sameBase a b :=
    (forall_congr' fun i=>protectedRow_exact (q a i) (q b i)).trans (hqR a b).symm
  refine ⟨fun z=>flattenEvenOdd z.1 (p z.2),flattenEvenOdd_measurable.comp
    (measurable_fst.prodMk (hmp.comp measurable_snd)),?_⟩
  intro a b
  change (HeadT a.1 b.1 ∧ sameBase a.2 b.2) ↔
    HeadT (flattenEvenOdd a.1 (p a.2)) (flattenEvenOdd b.1 (p b.2))
  rw [headT_finite a.1 b.1]
  rw [headT_finite,flattenEvenOdd_sameBase,hp,flattenEvenOdd_heads]
  · tauto
  · intro i
    exact protectedRow_same_head (q a.2 i) (q b.2 i)

def splitRoster (e : ℕ⊕ℕ ≃ ℕ) (a : Base) : Base×Base :=
  (fun i=>a (e (.inl i)),fun i=>a (e (.inr i)))

theorem splitRoster_measurable (e : ℕ⊕ℕ ≃ ℕ) : Measurable (splitRoster e) :=
  (measurable_pi_iff.mpr fun i=>measurable_pi_apply (e (.inl i))).prodMk
    (measurable_pi_iff.mpr fun i=>measurable_pi_apply (e (.inr i)))

theorem splitRoster_exact (I : BorelNatIdeal) (e : ℕ⊕ℕ ≃ ℕ)
    (hI : ∀ D : Set ℕ,I.small D ↔ {i | e (.inl i)∈D}.Finite) (a b : Base) :
    IdealHead I a b ↔ HeadT (splitRoster e a).1 (splitRoster e b).1 ∧
      sameBase (splitRoster e a).2 (splitRoster e b).2 := by
  have hb : sameBase a b ↔ sameBase (splitRoster e a).1 (splitRoster e b).1 ∧
      sameBase (splitRoster e a).2 (splitRoster e b).2 := by
    constructor
    · intro h
      exact ⟨fun i=>h (e (.inl i)),fun i=>h (e (.inr i))⟩
    · rintro ⟨h₀,h₁⟩ n
      obtain ⟨i,rfl⟩ := e.surjective n
      cases i with
      | inl i=>exact h₀ i
      | inr i=>exact h₁ i
  unfold IdealHead
  rw [headT_finite,hb,hI]
  change (_ ∧ _) ∧ (headDifferences (splitRoster e a).1 (splitRoster e b).1).Finite ↔ _
  tauto

def insertActive (e : ℕ⊕ℕ ≃ ℕ) (a : Base) : Base :=
  fun n=>match e.symm n with
    | .inl i=>a i
    | .inr _=>defaultBase 0

theorem insertActive_measurable (e : ℕ⊕ℕ ≃ ℕ) : Measurable (insertActive e) := by
  apply measurable_pi_iff.mpr
  intro n
  cases h : e.symm n with
  | inl i=>simpa only [insertActive,h] using (measurable_pi_apply (X:=fun _ : ℕ=>Row) i)
  | inr _=>simpa only [insertActive,h] using (show Measurable (fun _ : Base=>defaultBase 0) from measurable_const)

theorem split_insert_active (e : ℕ⊕ℕ ≃ ℕ) (a : Base) :
    splitRoster e (insertActive e a) = (a,fun _=>defaultBase 0) := by
  apply Prod.ext <;> funext i <;> simp [splitRoster,insertActive]

theorem idealHead_finPlusFull_bireduction (I : BorelNatIdeal) (hI : IsFinPlusFullIdeal I) :
    BorelRed (IdealHead I) T.r ∧ BorelRed T.r (IdealHead I) := by
  obtain ⟨e,he⟩ := hI
  refine ⟨(?_ : BorelRed (IdealHead I) HeadT.r).trans head_marked_bireduction.1,
    head_marked_bireduction.2.trans ?_⟩
  · exact (show BorelRed (IdealHead I)
      (fun x y : Base×Base=>HeadT x.1 y.1 ∧ sameBase x.2 y.2) from
      ⟨splitRoster e,splitRoster_measurable e,splitRoster_exact I e he⟩).trans headT_absorbs_base
  · refine ⟨insertActive e,insertActive_measurable e,fun a b=>?_⟩
    rw [splitRoster_exact I e he,split_insert_active,split_insert_active,and_iff_left]
    exact MarkedRoster.sameBase_equivalence.refl _

def readBlocks {K : Type*} (e : K×ℕ ≃ ℕ) (a : Base) : K→Base := fun i j=>a (e (i,j))
def writeBlocks {K : Type*} (e : K×ℕ ≃ ℕ) (a : K→Base) : Base :=
  fun n=>a (e.symm n).1 (e.symm n).2

theorem readBlocks_measurable {K : Type*} (e : K×ℕ ≃ ℕ) : Measurable (readBlocks e) :=
  measurable_pi_iff.mpr fun i=>measurable_pi_iff.mpr fun j=>measurable_pi_apply (e (i,j))

theorem writeBlocks_measurable {K : Type*} (e : K×ℕ ≃ ℕ) : Measurable (writeBlocks e) :=
  measurable_pi_iff.mpr fun n=>(measurable_pi_apply (X:=fun _ : ℕ=>Row) (e.symm n).2).comp
    (measurable_pi_apply (X:=fun _ : K=>Base) (e.symm n).1)

theorem read_writeBlocks {K : Type*} (e : K×ℕ ≃ ℕ) (a : K→Base) :
    readBlocks e (writeBlocks e a)=a := by
  funext i j
  simp [readBlocks,writeBlocks]

theorem idealHead_blocks_iff {K : Type*} (I : BorelNatIdeal)
    (e : K×ℕ ≃ ℕ) (hI : ∀ D : Set ℕ,I.small D ↔ ∀ i,{j | e (i,j)∈D}.Finite)
    (a b : Base) :
    IdealHead I a b ↔ ∀ i, HeadT (readBlocks e a i) (readBlocks e b i) := by
  have hb : sameBase a b ↔ ∀ i,sameBase (readBlocks e a i) (readBlocks e b i) := by
    constructor
    · exact fun h i j=>h (e (i,j))
    · intro h n
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective n
      exact h i j
  unfold IdealHead
  simp only [hb,hI,headT_finite,forall_and]
  rfl

theorem headPower_markedPower {K : Type*} :
    BorelRed (fun a b : K→Base=>∀ i,HeadT (a i) (b i)) (fun a b : K→Marked=>∀ i,T (a i) (b i)) ∧
    BorelRed (fun a b : K→Marked=>∀ i,T (a i) (b i)) (fun a b : K→Base=>∀ i,HeadT (a i) (b i)) :=
  ⟨⟨fun a i=>headMarked (a i),measurable_pi_iff.mpr fun i=>
    MarkedRoster.measurable_headMarked.comp (measurable_pi_apply i),fun _ _=>Iff.rfl⟩,
    ⟨fun a i=>moveMarkToHead (a i),measurable_pi_iff.mpr fun i=>
      MarkedRoster.measurable_moveMarkToHead.comp (measurable_pi_apply i),
      fun a b=>forall_congr' fun i=>MarkedRoster.moveMarkToHead_reduces (a i) (b i)⟩⟩

theorem idealHead_jThree_bireduction (I : BorelNatIdeal) (hI : IsJThreeIdeal I) :
    BorelRed (IdealHead I) actualTPower ∧ BorelRed actualTPower (IdealHead I) := by
  obtain ⟨e,he⟩ := hI
  refine ⟨(?_ : BorelRed (IdealHead I) (fun a b : ℕ→Base=>∀ i,HeadT (a i) (b i))).trans
      headPower_markedPower.1,headPower_markedPower.2.trans ?_⟩
  · exact ⟨readBlocks e,readBlocks_measurable e,idealHead_blocks_iff I e he⟩
  · refine ⟨writeBlocks e,writeBlocks_measurable e,?_⟩
    intro a b
    rw [idealHead_blocks_iff I e he,read_writeBlocks,read_writeBlocks]

end
end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.idealHead_fin_bireduction
#print axioms InvariantsUniversality.MarkedFreeze.idealHead_finPlusFull_bireduction
#print axioms InvariantsUniversality.MarkedFreeze.idealHead_jThree_bireduction
