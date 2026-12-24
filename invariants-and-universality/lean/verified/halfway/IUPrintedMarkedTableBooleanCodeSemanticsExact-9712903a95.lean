module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.BooleanSubalgebra

@[expose] public section

open Set

namespace InvariantsUniversality.MarkedTable

universe u v w z

/-- Fixed-size Boolean syntax and finite defects. A later canonical record may
require sorted essential variables and distinct defect columns; these plain
records compute the exact values before that normalization. -/
abbrev StageCode (R : Type u) (C : Type v) (n m : ℕ) :=
  (Fin n → R) × (((Fin n → Bool) → Bool) × (Fin m → C))

def StageCode.base {R : Type u} {C : Type v} {n m : ℕ}
    (p : StageCode R C n m) (e : R → Bool) : Prop :=
  p.2.1 (fun i => e (p.1 i)) = true

def StageCode.marked {R : Type u} {C : Type v} {n m : ℕ}
    (p : StageCode R C n m) (c : C) : Prop :=
  ∃ i, p.2.2 i = c

def StageCode.right {R : Type u} {C : Type v} {n m : ℕ}
    (p : StageCode R C n m) (D : R → C → Bool) (c : C) : Prop :=
  p.base (fun r => D r c) ↔ ¬ p.marked c

theorem StageCode.actual_defect {R : Type u} {C : Type v} {n m : ℕ}
    (p : StageCode R C n m) (D : R → C → Bool) (c : C) :
    (¬ (p.right D c ↔ p.base (fun r => D r c))) ↔ p.marked c := by
  classical
  unfold StageCode.right
  by_cases h : p.base (fun r => D r c) <;> simp [h]

private theorem measurable_finite_truth_eval (n : ℕ) :
    Measurable (fun p : ((Fin n → Bool) → Bool) × (Fin n → Bool) => p.1 p.2) :=
  measurable_of_countable _

section Joint
variable {R : Type u} {C : Type v} {Z : Type w} {W : Type z} [MeasurableSpace R]
  [MeasurableSpace C] [MeasurableSpace Z] [MeasurableSpace W]
  {n m : ℕ} {D : Z → R → C → Bool}
  {p : W → StageCode R C n m} {z : W → Z} {y : W → C}

/-- Finite truth-table evaluation is jointly Borel for variable records and
a variable column, using only the original marked family incidence. -/
theorem measurable_stage_base
    (hD : Measurable fun p : Z × (R × C) => D p.1 p.2.1 p.2.2)
    (hp : Measurable p) (hz : Measurable z) (hy : Measurable y) :
    Measurable (fun x => (p x).base (fun r => D (z x) r (y x))) := by
  have hw : Measurable (fun x => (fun i : Fin n => D (z x) ((p x).1 i) (y x))) :=
    measurable_pi_iff.2 fun i =>
      hD.comp (hz.prodMk (((measurable_pi_apply i).comp hp.fst).prodMk hy))
  exact ((measurable_finite_truth_eval n).comp (hp.snd.fst.prodMk hw)).eq_const true

theorem measurable_stage_marked [MeasurableEq C] (hp : Measurable p) (hy : Measurable y) :
    Measurable (fun x => (p x).marked (y x)) :=
  Measurable.exists fun i => ((measurable_pi_apply i).comp hp.snd.snd).eq hy

theorem measurable_stage_right [MeasurableEq C]
    (hD : Measurable fun p : Z × (R × C) => D p.1 p.2.1 p.2.2)
    (hp : Measurable p) (hz : Measurable z) (hy : Measurable y) :
    Measurable (fun x => (p x).right (D (z x)) (y x)) :=
  (measurable_stage_base hD hp hz hy).iff (measurable_stage_marked hp hy).not

end Joint

section Update
variable {R : Type u} {C : Type v} {n m n' m' : ℕ}

abbrev BinaryTest := Prop → Prop → Prop

/-- Exact new discrepancy at a column. The apparent operation need only
respect logical equivalence; this includes all Boolean operations. -/
def defectUpdate (op : BinaryTest) (D : R → C → Bool)
    (p : StageCode R C n m) (q : StageCode R C n' m') (c : C) : Prop :=
  ¬ (op (p.right D c) (q.right D c) ↔
    op (p.base (fun r => D r c)) (q.base (fun r => D r c)))

theorem defectUpdate_on_old_columns (op : BinaryTest)
    (hop : ∀ {a a' b b' : Prop}, (a ↔ a') → (b ↔ b') → (op a b ↔ op a' b'))
    (D : R → C → Bool) (p : StageCode R C n m) (q : StageCode R C n' m') (c : C) :
    defectUpdate op D p q c → p.marked c ∨ q.marked c := by
  classical
  intro hh
  by_contra hn
  have hp' : ¬ p.marked c := fun h => hn (Or.inl h)
  have hq' : ¬ q.marked c := fun h => hn (Or.inr h)
  have hp : p.right D c ↔ p.base (fun r => D r c) := by simp [StageCode.right, hp']
  have hq : q.right D c ↔ q.base (fun r => D r c) := by simp [StageCode.right, hq']
  exact hh (hop hp hq)

/-- Only actual old defect labels have to be tested. Enumerating them with
duplicates is harmless; filtering their finite flags gives exactly the new set. -/
theorem defectUpdate_exact_finite_test {k : ℕ} (op : BinaryTest)
    (hop : ∀ {a a' b b' : Prop}, (a ↔ a') → (b ↔ b') → (op a b ↔ op a' b'))
    (D : R → C → Bool) (p : StageCode R C n m) (q : StageCode R C n' m') (v : Fin k → C)
    (hCover : ∀ c, p.marked c ∨ q.marked c → ∃ j, v j = c) (c : C) :
    defectUpdate op D p q c ↔ ∃ j, v j = c ∧ defectUpdate op D p q (v j) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hCover c (defectUpdate_on_old_columns op hop D p q c h)
    exact ⟨j, hj, by simpa only [hj] using h⟩
  · rintro ⟨j, hj, h⟩
    simpa only [hj] using h

theorem measurable_defectUpdate {Z : Type w} {W : Type z} [MeasurableSpace R]
    [MeasurableSpace C] [MeasurableEq C] [MeasurableSpace Z] [MeasurableSpace W]
    {D : Z → R → C → Bool}
    (hD : Measurable fun p : Z × (R × C) => D p.1 p.2.1 p.2.2)
    (op : BinaryTest) (hop : Measurable fun p : Prop × Prop => op p.1 p.2)
    {p : W → StageCode R C n m} {q : W → StageCode R C n' m'}
    {z : W → Z} {y : W → C}
    (hp : Measurable p) (hq : Measurable q) (hz : Measurable z) (hy : Measurable y) :
    Measurable fun x => defectUpdate op (D (z x)) (p x) (q x) (y x) :=
  ((hop.comp ((measurable_stage_right hD hp hz hy).prodMk
      (measurable_stage_right hD hq hz hy))).iff
    (hop.comp ((measurable_stage_base hD hp hz hy).prodMk
      (measurable_stage_base hD hq hz hy)))).not

end Update

/-- A canonical re-coding selected from countably many concrete candidates is
Borel once equality of the selected value and each candidate is a Borel test. -/
theorem measurable_of_selected_record {A : Type u} {B : Type v} {I : Type w}
    [MeasurableSpace A] [MeasurableSpace B] [Countable I] (g : A → B)
    (f : I → A → B) (hf : ∀ i, Measurable (f i))
    (hm : ∀ i, MeasurableSet {x | g x = f i x})
    (h : ∀ x, ∃ i, g x = f i x) : Measurable g := by
  intro U hU
  have e : g ⁻¹' U = ⋃ i, {x | g x = f i x} ∩ (f i ⁻¹' U) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx => by obtain ⟨i, hi⟩ := h x; exact ⟨i, hi, hi ▸ hx⟩,
      fun ⟨i, hi, hx⟩ => hi.symm ▸ hx⟩
  rw [e]
  exact MeasurableSet.iUnion (fun i => (hm i).inter (hf i hU))

end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.StageCode.actual_defect
#print axioms InvariantsUniversality.MarkedTable.measurable_stage_right
#print axioms InvariantsUniversality.MarkedTable.defectUpdate_exact_finite_test
#print axioms InvariantsUniversality.MarkedTable.measurable_defectUpdate
#print axioms InvariantsUniversality.MarkedTable.measurable_of_selected_record

open Set

namespace InvariantsUniversality.MarkedTable

universe u v w

section Equality
variable {R : Type u} {C : Type v} {n m n' m' : ℕ}

/-- All variables from two encoded formulas, retaining repeated variables
as separate positions until the finite consistency test. -/
def stageVariables (p : StageCode R C n m) (q : StageCode R C n' m') :
    Fin n ⊕ Fin n' → R := Sum.elim p.1 q.1

/-- Equality of left formulas tests exactly the consistent Boolean words
over the union of their two finite supports. -/
def sameLeftTest (p : StageCode R C n m) (q : StageCode R C n' m') : Prop :=
  ∀ a : Fin n ⊕ Fin n' → Bool,
    (∀ i j, stageVariables p q i = stageVariables p q j → a i = a j) →
    p.2.1 (a ∘ Sum.inl) = q.2.1 (a ∘ Sum.inr)

private theorem extends_consistent_word {I : Type*} (row : I → R) (v : I → Bool)
    (h : ∀ i j, row i = row j → v i = v j) :
    ∃ e : R → Bool, ∀ i, e (row i) = v i := by
  classical
  let e (r : R) : Bool := if hr : ∃ i, row i = r then v (Classical.choose hr) else false
  refine ⟨e, fun i => ?_⟩
  have hi : ∃ j, row j = row i := ⟨i, rfl⟩
  change (if hr : ∃ j, row j = row i then v (Classical.choose hr) else false) = v i
  rw [dite_eq_left hi]
  exact h _ _ (Classical.choose_spec hi)

theorem sameLeftTest_iff (p : StageCode R C n m) (q : StageCode R C n' m') :
    sameLeftTest p q ↔ ∀ e : R → Bool, p.base e ↔ q.base e := by
  constructor
  · intro h e
    exact Iff.of_eq (congrArg (· = true) (h (e ∘ stageVariables p q) (fun _ _ e' => congrArg e e')))
  · intro h a ha
    obtain ⟨e, he⟩ := extends_consistent_word (stageVariables p q) a ha
    have hL : (fun i => e (p.1 i)) = a ∘ Sum.inl := funext (fun i => he (.inl i))
    have hR : (fun i => e (q.1 i)) = a ∘ Sum.inr := funext (fun i => he (.inr i))
    have h' := h e
    unfold StageCode.base at h'
    rw [hL,hR] at h'
    cases h₁ : p.2.1 (a ∘ Sum.inl) <;>
      cases h₂ : q.2.1 (a ∘ Sum.inr) <;> simp_all

/-- Equality of the underlying finite defect sets is unaffected by order
or repetitions in either list. -/
def sameDefectsTest (p : StageCode R C n m) (q : StageCode R C n' m') : Prop :=
  (∀ i, ∃ j, p.2.2 i = q.2.2 j) ∧ (∀ j, ∃ i, q.2.2 j = p.2.2 i)

theorem sameDefectsTest_iff (p : StageCode R C n m) (q : StageCode R C n' m') :
    sameDefectsTest p q ↔ ∀ c : C, p.marked c ↔ q.marked c := by
  constructor
  · rintro ⟨hL,hR⟩ c
    exact ⟨fun ⟨i,ei⟩ => let ⟨j,ej⟩ := hL i; ⟨j,ej.symm.trans ei⟩,
      fun ⟨j,ej⟩ => let ⟨i,ei⟩ := hR j; ⟨i,ei.symm.trans ej⟩⟩
  · intro h
    constructor
    · intro i
      obtain ⟨j,hj⟩ := (h (p.2.2 i)).1 ⟨i,rfl⟩
      exact ⟨j,hj.symm⟩
    · intro j
      obtain ⟨i,hi⟩ := (h (q.2.2 j)).2 ⟨j,rfl⟩
      exact ⟨i,hi.symm⟩

theorem sameStageTest_iff (D : R → C → Bool) (p : StageCode R C n m) (q : StageCode R C n' m') :
    sameLeftTest p q ∧ sameDefectsTest p q ↔
      (∀ e : R → Bool, p.base e ↔ q.base e) ∧ (∀ c : C, p.right D c ↔ q.right D c) := by
  rw [sameLeftTest_iff, sameDefectsTest_iff]
  constructor
  · rintro ⟨hL,hR⟩
    exact ⟨hL,fun c => iff_congr (hL _) (not_congr (hR c))⟩
  · rintro ⟨hL,hR⟩
    refine ⟨hL,fun c => ?_⟩
    rw [← p.actual_defect D c, ← q.actual_defect D c]
    exact not_congr (iff_congr (hR c) (hL _))

section Borel
variable {X : Type w} [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace C]
  {p : X → StageCode R C n m} {q : X → StageCode R C n' m'}

theorem measurable_sameLeftTest [MeasurableEq R] (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => sameLeftTest (p x) (q x)) := by
  have hVar (i : Fin n ⊕ Fin n') : Measurable (fun x => stageVariables (p x) (q x) i) := by
    cases i with
    | inl i => exact (measurable_pi_apply i).comp hp.fst
    | inr j => exact (measurable_pi_apply j).comp hq.fst
  exact Measurable.forall fun a => (Measurable.forall fun i => Measurable.forall fun j =>
    ((hVar i).eq (hVar j)).imp measurable_const).imp
    (((measurable_pi_apply (a ∘ Sum.inl)).comp hp.snd.fst).eq
      ((measurable_pi_apply (a ∘ Sum.inr)).comp hq.snd.fst))

theorem measurable_sameDefectsTest [MeasurableEq C] (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => sameDefectsTest (p x) (q x)) := by
  exact (Measurable.forall fun i => Measurable.exists fun j =>
    ((measurable_pi_apply i).comp hp.snd.snd).eq ((measurable_pi_apply j).comp hq.snd.snd)).and
    (Measurable.forall fun j => Measurable.exists fun i =>
      ((measurable_pi_apply j).comp hq.snd.snd).eq ((measurable_pi_apply i).comp hp.snd.snd))

theorem measurable_same_stage_mask [MeasurableEq R] [MeasurableEq C]
    {D : X → R → C → Bool} (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x =>
      (∀ e : R → Bool, (p x).base e ↔ (q x).base e) ∧
      (∀ c : C, (p x).right (D x) c ↔ (q x).right (D x) c)) := by
  have h := (measurable_sameLeftTest hp hq).and (measurable_sameDefectsTest hp hq)
  convert h using 1
  exact funext fun x => propext (sameStageTest_iff (D x) (p x) (q x)).symm

end Borel
end Equality
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.sameStageTest_iff
#print axioms InvariantsUniversality.MarkedTable.measurable_same_stage_mask

open Set

namespace InvariantsUniversality.MarkedTable

universe u v w
variable {R : Type u} {A : Type v} {V : Type w}

/-- Equality on these coordinates determines the actual truth read. -/
def Supports (f : (R → A) → V) (s : Set R) : Prop :=
  ∀ x y, (∀ r ∈ s, x r = y r) → f x = f y

theorem supports_inter {f : (R → A) → V} {s t : Set R}
    (hs : Supports f s) (ht : Supports f t) : Supports f (s ∩ t) := by
  classical
  intro x y h
  let z (r : R) := if r ∈ s then x r else y r
  have h₁ : f x = f z := hs x z (fun r hr => by simp [z,hr])
  have h₂ : f z = f y := ht z y (fun r hr => by
    by_cases hs' : r ∈ s
    · simpa [z,hs'] using h r ⟨hs',hr⟩
    · simp [z,hs'])
  exact h₁.trans h₂

/-- Canonical finite formula supports are absolute, not only minimal
among the finite lists supplied by a particular input syntax. -/
theorem exists_least_finite_support {f : (R → A) → V} {s : Set R}
    (hs : s.Finite) (hf : Supports f s) :
    ∃ v : Finset R, (↑v : Set R) ⊆ s ∧ Supports f (↑v : Set R) ∧
      ∀ t : Set R, Supports f t → (↑v : Set R) ⊆ t := by
  classical
  let Candidate (n : ℕ) := ∃ v : Finset R, (↑v : Set R) ⊆ s ∧ Supports f (↑v : Set R) ∧ v.card = n
  have h : ∃ n, Candidate n :=
    ⟨hs.toFinset.card, hs.toFinset, by simp, by simpa using hf, rfl⟩
  obtain ⟨v,hvs,hv,hcard⟩ := Nat.find_spec h
  refine ⟨v,hvs,hv,fun t ht => ?_⟩
  have hI : ((↑v : Set R) ∩ t).Finite := v.finite_toSet.subset inter_subset_left
  have hsub : hI.toFinset ⊆ v := by
    intro r hr
    exact (hI.mem_toFinset.mp hr).1
  have hmin : v.card ≤ hI.toFinset.card := by
    rw [hcard]
    apply Nat.find_min' h
    refine ⟨hI.toFinset, ?_, ?_, rfl⟩
    · rw [hI.coe_toFinset]
      exact inter_subset_left.trans hvs
    · rw [hI.coe_toFinset]
      exact supports_inter hv ht
  have he := Finset.eq_of_subset_of_card_le hsub hmin
  intro r hr
  have hr' : r ∈ hI.toFinset := he.symm ▸ hr
  exact (hI.mem_toFinset.mp hr').2

/-- An actual coordinate belongs to the least support exactly when replacing
only that coordinate can change the truth test. -/
theorem mem_least_support_iff_sensitive {f : (R → A) → V} {s : Set R}
    (hs : Supports f s) (least : ∀ t, Supports f t → s ⊆ t) (r : R) :
    r ∈ s ↔ ∃ x y : R → A, (∀ j, j ≠ r → x j = y j) ∧ f x ≠ f y := by
  classical
  constructor
  · intro hr
    by_contra hn
    have h' : Supports f (s \ {r}) := by
      intro x y e
      let z (j : R) := if j = r then y j else x j
      have hx : f x = f z := by
        by_contra hne
        exact hn ⟨x,z,fun j hj => by simp [z,hj],hne⟩
      exact hx.trans (hs z y (by
        intro j hj
        by_cases hjr : j = r
        · simp [z,hjr]
        · simpa [z,hjr] using e j ⟨hj,hjr⟩))
    exact (least (s \ {r}) h' hr).2 rfl
  · rintro ⟨x,y,h,hn⟩
    by_contra hr
    exact hn (hs x y (fun j hj => h j (fun e => hr (e ▸ hj))))

end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.exists_least_finite_support
#print axioms InvariantsUniversality.MarkedTable.mem_least_support_iff_sensitive

open Set

namespace InvariantsUniversality.MarkedTable

universe u v w
variable {R : Type u} {C : Type v} {n m : ℕ}

/-- A supplied finite truth table can detect its essential variables by two
consistent rows, agreeing on all positions outside the chosen variable. -/
def StageCode.essentialTest (p : StageCode R C n m) (r : R) : Prop :=
  ∃ a b : Fin n → Bool,
    (∀ i j, p.1 i = p.1 j → a i = a j) ∧
    (∀ i j, p.1 i = p.1 j → b i = b j) ∧
    (∀ i, p.1 i ≠ r → a i = b i) ∧ p.2.1 a ≠ p.2.1 b

theorem StageCode.essentialTest_iff_sensitive (p : StageCode R C n m) (r : R) :
    p.essentialTest r ↔ ∃ x y : R → Bool,
      (∀ j, j ≠ r → x j = y j) ∧ p.2.1 (fun i => x (p.1 i)) ≠ p.2.1 (fun i => y (p.1 i)) := by
  classical
  constructor
  · rintro ⟨a,b,ha,hb,hab,hval⟩
    let x (q : R) := if h : ∃ i, p.1 i = q then a (Classical.choose h) else false
    let y (q : R) := if h : ∃ i, p.1 i = q then b (Classical.choose h) else false
    have hx (i : Fin n) : x (p.1 i) = a i := by
      have h : ∃ j, p.1 j = p.1 i := ⟨i,rfl⟩
      simp only [x, dite_eq_left h]
      exact ha _ _ (Classical.choose_spec h)
    have hy (i : Fin n) : y (p.1 i) = b i := by
      have h : ∃ j, p.1 j = p.1 i := ⟨i,rfl⟩
      simp only [y, dite_eq_left h]
      exact hb _ _ (Classical.choose_spec h)
    refine ⟨x,y,fun j hj=>?_,by rwa [funext hx,funext hy]⟩
    by_cases h : ∃ i, p.1 i = j
    · simp only [x,y,dite_eq_left h]
      exact hab _ (fun e => hj ((Classical.choose_spec h).symm.trans e))
    · simp [x,y,h]
  · rintro ⟨x,y,h,hval⟩
    exact ⟨fun i=>x (p.1 i), fun i=>y (p.1 i),
      fun _ _ e => congrArg x e, fun _ _ e => congrArg y e, fun _ hi => h _ hi,hval⟩

theorem StageCode.essentialTest_iff_mem_least (p : StageCode R C n m) (r : R) (s : Set R)
    (hs : Supports (fun x : R → Bool => p.2.1 (fun i => x (p.1 i))) s)
    (least : ∀ t, Supports (fun x : R → Bool => p.2.1 (fun i => x (p.1 i))) t → s ⊆ t) :
    p.essentialTest r ↔ r ∈ s :=
  (p.essentialTest_iff_sensitive r).trans (mem_least_support_iff_sensitive hs least r).symm

section Borel
variable {W : Type w} [MeasurableSpace W] [MeasurableSpace R] [MeasurableSpace C] [MeasurableEq R]
  {p : W → StageCode R C n m} {r : W → R}

theorem measurable_stage_essentialTest (hp : Measurable p) (hr : Measurable r) :
    Measurable fun t => (p t).essentialTest (r t) := by
  have H (i : Fin n) : Measurable (fun t => (p t).1 i) := (measurable_pi_apply i).comp hp.fst
  have H' (a : Fin n → Bool) : Measurable (fun t => (p t).2.1 a) :=
    (measurable_pi_apply a).comp hp.snd.fst
  exact Measurable.exists fun a => Measurable.exists fun b =>
    (Measurable.forall fun i => Measurable.forall fun j => ((H i).eq (H j)).imp measurable_const).and
    ((Measurable.forall fun i => Measurable.forall fun j => ((H i).eq (H j)).imp measurable_const).and
    ((Measurable.forall fun i => ((H i).eq hr).not.imp measurable_const).and
    ((H' a).eq (H' b)).not))

end Borel
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.StageCode.essentialTest_iff_mem_least
#print axioms InvariantsUniversality.MarkedTable.measurable_stage_essentialTest

open Set Function

namespace InvariantsUniversality.MarkedTable

universe u v w
variable {R : Type u} {C : Type v} {n m n' m' : ℕ}

/-- The truth function (before evaluation at any table column) and the
actual finite defect set determine the mask. -/
def StageCode.samePresentation (p : StageCode R C n m) (q : StageCode R C n' m') : Prop :=
  (∀ e : R → Bool, p.2.1 (fun i => e (p.1 i)) = q.2.1 (fun i => e (q.1 i))) ∧
    ∀ c : C, p.marked c ↔ q.marked c

section Canonical
variable [LinearOrder R] [LinearOrder C]

def StageCode.canonical (p : StageCode R C n m) : Prop :=
  StrictMono p.1 ∧ (∀ i, p.essentialTest (p.1 i)) ∧ StrictMono p.2.2

omit [LinearOrder R] [LinearOrder C] in
private theorem supports_stage (p : StageCode R C n m) :
    Supports (fun e : R → Bool => p.2.1 (fun i => e (p.1 i))) (range p.1) := by
  intro x y h
  exact congrArg p.2.1 (funext fun i => h _ ⟨i,rfl⟩)

omit [LinearOrder R] [LinearOrder C] in
private theorem extend_from_injective {I : Type*} {U : Type*} (vs : I → U)
    (h : Injective vs) (w : I → Bool) :
    ∃ e : U → Bool, ∀ i, e (vs i) = w i := by
  classical
  let e (u : U) := if hu : ∃ i, vs i = u then w (Classical.choose hu) else false
  refine ⟨e,fun i=>?_⟩
  have hi : ∃ j, vs j = vs i := ⟨i,rfl⟩
  simp only [e,dite_eq_left hi]
  exact congrArg w (h (Classical.choose_spec hi))

/-- Sorting the absolute least support and the actual defect set gives
one bounded canonical presentation of every finite record. -/
theorem StageCode.exists_canonical (p : StageCode R C n m) :
    ∃ (k l : ℕ) (q : StageCode R C k l), q.canonical ∧ p.samePresentation q ∧ range q.1 ⊆ range p.1 ∧
      range q.2.2 = range p.2.2 := by
  classical
  let f (e : R → Bool) := p.2.1 (fun i => e (p.1 i))
  obtain ⟨V,hVsub,hV,hLeast⟩ := exists_least_finite_support (finite_range p.1) (supports_stage p)
  let vs := V.orderEmbOfFin rfl
  have hvs : range vs = V := V.range_orderEmbOfFin rfl
  have ext (w : Fin V.card → Bool) : ∃ e : R → Bool, ∀ i, e (vs i) = w i :=
    extend_from_injective vs vs.injective w
  let g (w : Fin V.card → Bool) := f (Classical.choose (ext w))
  let S : Finset C := (finite_range p.2.2).toFinset
  let cs := S.orderEmbOfFin rfl
  have hcs : range cs = range p.2.2 := (S.range_orderEmbOfFin rfl).trans (finite_range p.2.2).coe_toFinset
  let q : StageCode R C V.card S.card := (vs,g,cs)
  have hRead (x : R → Bool) : q.2.1 (fun i => x (q.1 i)) = f x := by
    apply hV
    intro r hr
    obtain ⟨i, rfl⟩ := (show r ∈ range vs from hvs.symm ▸ hr)
    exact Classical.choose_spec (ext (fun i => x (vs i))) i
  refine ⟨_,_,q, ⟨vs.strictMono, ?_, cs.strictMono⟩, ⟨fun x => (hRead x).symm, ?_⟩,
    hvs.symm ▸ hVsub,hcs⟩
  · intro i
    obtain ⟨x,y,he,hne⟩ := (mem_least_support_iff_sensitive hV hLeast (vs i)).1 (V.orderEmbOfFin_mem rfl i)
    exact (q.essentialTest_iff_sensitive _).2 ⟨x,y,he,by simpa only [hRead] using hne⟩
  · intro c
    change c ∈ range p.2.2 ↔ c ∈ range cs
    rw [hcs]

private theorem stage_range_eq_of_canonical_of_same {p : StageCode R C n m} {q : StageCode R C n' m'}
    (hp : p.canonical) (hq : q.canonical) (h : p.samePresentation q) :
    range p.1 = range q.1 ∧ range p.2.2 = range q.2.2 := by
  have congr (r : R) : p.essentialTest r ↔ q.essentialTest r := by
    rw [p.essentialTest_iff_sensitive, q.essentialTest_iff_sensitive]
    simp only [h.1]
  have bound (p : StageCode R C n m) (r : R) (ht : p.essentialTest r) : r ∈ range p.1 := by
    obtain ⟨x,y,he,hne⟩ := (p.essentialTest_iff_sensitive r).1 ht
    by_contra hn
    exact hne (supports_stage p x y (fun j hj => he j (fun e => hn (e ▸ hj))))
  have bound' (q : StageCode R C n' m') (r : R) (ht : q.essentialTest r) : r ∈ range q.1 := by
    obtain ⟨x,y,he,hne⟩ := (q.essentialTest_iff_sensitive r).1 ht
    by_contra hn
    exact hne (supports_stage q x y (fun j hj => he j (fun e => hn (e ▸ hj))))
  refine ⟨Set.ext (fun r=>?_), Set.ext h.2⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact bound' q _ ((congr _).1 (hp.2.1 i))
  · rintro ⟨j,rfl⟩
    exact bound p _ ((congr _).2 (hq.2.1 j))

omit [LinearOrder R] [LinearOrder C] in
private theorem ordered_length_of_range {K : Type*} {p : Fin n → K} {q : Fin n' → K}
    (hp : Injective p) (hq : Injective q) (h : range p = range q) : n = n' := by
  classical
  have e : Finset.univ.image p = Finset.univ.image q := by
    apply Finset.coe_injective
    simpa using h
  have ec := congrArg Finset.card e
  rwa [Finset.card_image_of_injective _ hp, Finset.card_image_of_injective _ hq,
    Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at ec

/-- Canonical records of unequal shape cannot describe the same object.
On the recovered shape, the actual records, not merely their values,
agree. -/
theorem StageCode.canonical_unique {p : StageCode R C n m} {q : StageCode R C n' m'}
    (hp : p.canonical) (hq : q.canonical) (h : p.samePresentation q) :
    n = n' ∧ m = m' ∧ HEq p q := by
  obtain ⟨hVars,hCols⟩ := stage_range_eq_of_canonical_of_same hp hq h
  have hN := ordered_length_of_range hp.1.injective hq.1.injective hVars
  have hM := ordered_length_of_range hp.2.2.injective hq.2.2.injective hCols
  refine ⟨hN,hM,?_⟩
  subst n'
  subst m'
  have ev : p.1 = q.1 := (hp.1.range_inj_of_wellFoundedLT hq.1).1 hVars
  have ec : p.2.2 = q.2.2 := (hp.2.2.range_inj_of_wellFoundedLT hq.2.2).1 hCols
  have et : p.2.1 = q.2.1 := by
    funext w
    obtain ⟨x,hx⟩ := extend_from_injective p.1 hp.1.injective w
    have ex : (fun i => x (p.1 i)) = w := funext hx
    simpa only [← ev,ex] using h.1 x
  exact heq_of_eq (Prod.ext ev (Prod.ext et ec))

end Canonical

section Borel
variable {W : Type w} [MeasurableSpace W] [MeasurableSpace R] [MeasurableSpace C]
  [MeasurableEq R] [LinearOrder R] [LinearOrder C]
  {p : W → StageCode R C n m}

theorem measurable_stage_canonical (hR : Measurable fun x : R × R => x.1 < x.2)
    (hC : Measurable fun x : C × C => x.1 < x.2) (hp : Measurable p) :
    Measurable fun x => (p x).canonical := by
  have hRow (i : Fin n) : Measurable (fun x => (p x).1 i) :=
    (measurable_pi_apply i).comp hp.fst
  have hCol (i : Fin m) : Measurable (fun x => (p x).2.2 i) :=
    (measurable_pi_apply i).comp hp.snd.snd
  have hR' : Measurable (fun x => StrictMono (p x).1) :=
    Measurable.forall fun i => Measurable.forall fun j =>
      (measurable_const : Measurable (fun _ : W => i < j)).imp (hR.comp ((hRow i).prodMk (hRow j)))
  have hC' : Measurable (fun x => StrictMono (p x).2.2) :=
    Measurable.forall fun i => Measurable.forall fun j =>
      (measurable_const : Measurable (fun _ : W => i < j)).imp (hC.comp ((hCol i).prodMk (hCol j)))
  exact hR'.and ((Measurable.forall fun i=>measurable_stage_essentialTest hp (hRow i)).and hC')

end Borel
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.StageCode.exists_canonical
#print axioms InvariantsUniversality.MarkedTable.StageCode.canonical_unique
#print axioms InvariantsUniversality.MarkedTable.measurable_stage_canonical

open Set Function

namespace InvariantsUniversality.MarkedTable

universe u v w
variable {R : Type u} {C : Type v} {n m : ℕ}

/-- All finite record shapes, with the ordinary sigma measurable structure. -/
abbrev MarkedCode (R : Type u) (C : Type v) :=
  Σ k : ℕ, Σ l : ℕ, StageCode R C k l

def MarkedCode.stage (p : StageCode R C n m) : MarkedCode R C := ⟨n,m,p⟩

/-- A candidate does not choose any new variable or defect column.
Its finite syntax uses only indices from the given raw record. -/
abbrev NormalizationChoice (n m : ℕ) :=
  Σ k : ℕ, Σ l : ℕ, (Fin k → Fin n) × (((Fin k → Bool) → Bool) × (Fin l → Fin m))

def NormalizationChoice.record (d : NormalizationChoice n m) (p : StageCode R C n m) :
    StageCode R C d.1 d.2.1 :=
  (p.1 ∘ d.2.2.1, d.2.2.2.1, p.2.2 ∘ d.2.2.2.2)

def NormalizationChoice.code (d : NormalizationChoice n m) (p : StageCode R C n m) :
    MarkedCode R C := MarkedCode.stage (d.record p)

def MarkedCode.same (a b : MarkedCode R C) : Prop := a.2.2.samePresentation b.2.2

theorem MarkedCode.same_symm {p q : MarkedCode R C} (h : p.same q) : q.same p :=
  ⟨fun e => (h.1 e).symm,fun c=>(h.2 c).symm⟩

theorem MarkedCode.same_trans {p q r : MarkedCode R C} (h : p.same q) (h' : q.same r) : p.same r :=
  ⟨fun e => (h.1 e).trans (h'.1 e),fun c=>(h.2 c).trans (h'.2 c)⟩

section Orders
variable [LinearOrder R] [LinearOrder C]

def MarkedCode.canonical (a : MarkedCode R C) : Prop := a.2.2.canonical

theorem MarkedCode.eq_of_canonical_same {a b : MarkedCode R C}
    (ha : a.canonical) (hb : b.canonical) (h : a.same b) : a = b := by
  obtain ⟨n,m,p⟩ := a
  obtain ⟨n',m',q⟩ := b
  change p.canonical at ha
  change q.canonical at hb
  change p.samePresentation q at h
  obtain ⟨hn,hm,he⟩ := StageCode.canonical_unique ha hb h
  subst n'
  subst m'
  exact congrArg (MarkedCode.stage (R:=R) (C:=C)) (eq_of_heq he)

theorem exists_normalization_choice (p : StageCode R C n m) :
    ∃ d : NormalizationChoice n m, (d.code p).canonical ∧ (MarkedCode.stage p).same (d.code p) := by
  obtain ⟨k,l,q,hq,hSame,hVars,hCols⟩ := p.exists_canonical
  choose v hv using fun i : Fin k => hVars (show q.1 i ∈ range q.1 from ⟨i,rfl⟩)
  choose w hw using fun j : Fin l => (show q.2.2 j ∈ range p.2.2 from hCols ▸ ⟨j,rfl⟩)
  let d : NormalizationChoice n m := ⟨k,l,v,q.2.1,w⟩
  have e : d.record p = q := Prod.ext (funext hv) (Prod.ext rfl (funext hw))
  refine ⟨d, ?_⟩
  change (d.record p).canonical ∧ p.samePresentation (d.record p)
  rw [e]
  exact ⟨hq,hSame⟩

/-- The description is independent of the choice of indices for duplicate
entries, because all accepting candidate records are literally equal. -/
noncomputable def normalizeStage (p : StageCode R C n m) : MarkedCode R C :=
  (Classical.choose (exists_normalization_choice p)).code p

theorem normalizeStage_spec (p : StageCode R C n m) :
    (normalizeStage p).canonical ∧ (MarkedCode.stage p).same (normalizeStage p) :=
  Classical.choose_spec (exists_normalization_choice p)

theorem normalizeStage_eq_candidate (p : StageCode R C n m) (d : NormalizationChoice n m) :
    normalizeStage p = d.code p ↔ (d.record p).canonical ∧ p.samePresentation (d.record p) := by
  change normalizeStage p = d.code p ↔ (d.code p).canonical ∧ (MarkedCode.stage p).same (d.code p)
  constructor
  · intro h
    exact h ▸ normalizeStage_spec p
  · rintro ⟨h,s⟩
    exact MarkedCode.eq_of_canonical_same (normalizeStage_spec p).1 h
      (MarkedCode.same_trans (MarkedCode.same_symm (normalizeStage_spec p).2) s)

end Orders

section Measurable
variable [MeasurableSpace R] [MeasurableSpace C]

private theorem measurable_stage_sigmaMk {I : Type*} {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (i : I) : Measurable (@Sigma.mk I Y i) := by
  intro S hS
  exact MeasurableSpace.measurableSet_iInf.1 hS i

theorem measurable_marked_stage (n m : ℕ) :
    Measurable (MarkedCode.stage (R:=R) (C:=C) (n:=n) (m:=m)) :=
  (measurable_stage_sigmaMk n).comp (measurable_stage_sigmaMk m)

theorem NormalizationChoice.measurable_record (d : NormalizationChoice n m) :
    Measurable (d.record (R:=R) (C:=C)) :=
  (measurable_pi_iff.2 fun i => (measurable_pi_apply (d.2.2.1 i)).comp measurable_fst).prodMk
    (measurable_const.prodMk (measurable_pi_iff.2 fun j =>
      (measurable_pi_apply (d.2.2.2.2 j)).comp measurable_snd.snd))

theorem NormalizationChoice.measurable_code (d : NormalizationChoice n m) :
    Measurable (d.code (R:=R) (C:=C)) :=
  (measurable_marked_stage d.1 d.2.1).comp d.measurable_record

theorem measurable_samePresentation {X : Type w} [MeasurableSpace X] [MeasurableEq R] [MeasurableEq C]
    {n' m' : ℕ} {p : X → StageCode R C n m} {q : X → StageCode R C n' m'}
    (hp : Measurable p) (hq : Measurable q) : Measurable fun x => (p x).samePresentation (q x) := by
  have h := (measurable_sameLeftTest hp hq).and (measurable_sameDefectsTest hp hq)
  convert h using 1
  funext x
  apply propext
  rw [sameLeftTest_iff, sameDefectsTest_iff]
  constructor
  · rintro ⟨hh,hc⟩
    exact ⟨fun e => Iff.of_eq (congrArg (· = true) (hh e)), hc⟩
  · rintro ⟨hh,hc⟩
    refine ⟨fun e=>?_,hc⟩
    have H := hh e
    unfold StageCode.base at H
    cases he : (p x).2.1 (fun i => e ((p x).1 i)) <;>
      cases he' : (q x).2.1 (fun i => e ((q x).1 i)) <;> simp_all

/-- A completely specified finite-record normalizer is jointly Borel.
No measurable selector of arbitrary new real variables is used. -/
theorem measurable_normalizeStage [MeasurableEq R] [MeasurableEq C] [LinearOrder R] [LinearOrder C]
    (hR : Measurable fun x : R × R => x.1 < x.2)
    (hC : Measurable fun x : C × C => x.1 < x.2) :
    Measurable (normalizeStage (R:=R) (C:=C) (n:=n) (m:=m)) := by
  apply measurable_of_selected_record _ (fun d : NormalizationChoice n m => d.code)
  · exact (fun d=>d.measurable_code)
  · intro d
    have h := (measurable_stage_canonical hR hC d.measurable_record).and
      (measurable_samePresentation measurable_id d.measurable_record)
    exact measurableSet_setOfPred.2 (by simpa only [normalizeStage_eq_candidate, id_eq] using h)
  · intro p
    exact ⟨Classical.choose (exists_normalization_choice p),rfl⟩

end Measurable
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.normalizeStage_spec
#print axioms InvariantsUniversality.MarkedTable.measurable_normalizeStage

open Set Function Topology

namespace InvariantsUniversality.MarkedTable

universe u v

/-- A countable disjoint union of the literal standard Borel pieces keeps
the original sigma measurable structure. -/
theorem standardBorel_countable_sigma {I : Type u} [Countable I] {Y : I → Type v}
    [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)] :
    StandardBorelSpace (Sigma Y) := by
  let U (i : I) := upgradeStandardBorel (Y i)
  let _ : ∀ i, TopologicalSpace (Y i) := fun i => (U i).toTopologicalSpace
  let _ : ∀ i, BorelSpace (Y i) := fun i => (U i).toBorelSpace
  let _ : ∀ i, PolishSpace (Y i) := fun i => (U i).toPolishSpace
  let τ : TopologicalSpace (Sigma Y) := inferInstance
  let μ : MeasurableSpace (Sigma Y) := inferInstance
  let _ : PolishSpace (Sigma Y) := ⟨⟩
  have hB : μ = @borel _ τ := by
    ext S
    change @MeasurableSet (Sigma Y) μ S ↔ @MeasurableSet (Sigma Y) (@borel _ τ) S
    constructor
    · intro hs
      let _ : MeasurableSpace (Sigma Y) := @borel _ τ
      let _ : BorelSpace (Sigma Y) := ⟨rfl⟩
      change MeasurableSet S
      have e : S = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' S) := by
        ext r
        obtain ⟨j,x⟩ := r
        exact ⟨fun hr => mem_iUnion.2 ⟨j,x,hr,rfl⟩,
          fun hr => by
            obtain ⟨i,y,hy,he⟩ := mem_iUnion.1 hr
            rw [← he]
            exact hy⟩
      rw [e]
      apply MeasurableSet.iUnion
      intro i
      have hmk : MeasurableEmbedding (@Sigma.mk I Y i) :=
        continuous_sigmaMk.measurable.measurableEmbedding sigma_mk_injective
      exact hmk.measurableSet_image.2 (MeasurableSpace.measurableSet_iInf.1 hs i)
    · intro hs
      apply MeasurableSpace.measurableSet_iInf.2
      intro i
      let _ : MeasurableSpace (Sigma Y) := @borel _ τ
      let _ : BorelSpace (Sigma Y) := ⟨rfl⟩
      exact continuous_sigmaMk.measurable hs
  exact ⟨τ,⟨hB⟩,inferInstance⟩

/-- Exact countable branch criterion for joint measurability out of these codes. -/
theorem measurable_countable_sigma_iff {I : Type u} [Countable I] {Y : I → Type v}
    [∀ i, MeasurableSpace (Y i)] {A : Type*} [MeasurableSpace A] (f : Sigma Y → A) :
    Measurable f ↔ ∀ i, Measurable (fun y : Y i => f ⟨i,y⟩) := by
  constructor
  · intro hf i S hS
    exact MeasurableSpace.measurableSet_iInf.1 (hf hS) i
  · intro h S hs
    exact MeasurableSpace.measurableSet_iInf.2 (fun i=>h i hs)

abbrev MarkedCantor := Lex (ℕ → Bool)

instance : MeasurableSpace MarkedCantor := inferInstanceAs (MeasurableSpace (ℕ → Bool))

instance : StandardBorelSpace MarkedCantor := inferInstanceAs (StandardBorelSpace (ℕ → Bool))

/-- The least differing bit is a countable Borel test; the lexicographic
sort does not introduce a new Borel presentation of Cantor space. -/
theorem measurable_markedCantor_lt : Measurable fun p : MarkedCantor × MarkedCantor => p.1 < p.2 := by
  change Measurable (fun p : MarkedCantor × MarkedCantor =>
    ∃ i : ℕ, (∀ j : ℕ, j < i → ofLex p.1 j = ofLex p.2 j) ∧ ofLex p.1 i < ofLex p.2 i)
  have hL (i : ℕ) : Measurable (fun p : MarkedCantor × MarkedCantor => ofLex p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hR (i : ℕ) : Measurable (fun p : MarkedCantor × MarkedCantor => ofLex p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact Measurable.exists fun i : ℕ =>
    (Measurable.forall fun j : ℕ => (measurable_const : Measurable (fun _ : MarkedCantor × MarkedCantor => j < i)).imp
      ((hL j).eq (hR j))).and ((measurable_of_countable (fun p : Bool×Bool => p.1 < p.2)).comp
      ((hL i).prodMk (hR i)))

end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.standardBorel_countable_sigma
#print axioms InvariantsUniversality.MarkedTable.measurable_countable_sigma_iff
#print axioms InvariantsUniversality.MarkedTable.measurable_markedCantor_lt

open Set Function

namespace InvariantsUniversality.MarkedTable

universe u v w z

section Branch
variable {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B]
  {I : Type w} [Countable I] {F : I → Type z} [∀ i, MeasurableSpace (F i)]

/-- Joint charts may preserve an arbitrary other parameter; this is
measurability on an exhausting countable union, not separate measurability. -/
theorem measurable_of_chart_cover (f : A → B) (c : ∀ i, F i → A)
    (hc : ∀ i, MeasurableEmbedding (c i))
    (hf : ∀ i, Measurable fun x => f (c i x))
    (hCover : ∀ x, ∃ i, x ∈ range (c i)) : Measurable f := by
  intro S hS
  have e : f ⁻¹' S = ⋃ i, c i '' ((fun x => f (c i x)) ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,y,rfl⟩ := hCover x
      exact mem_iUnion.2 ⟨i,y,hx,rfl⟩
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.1 hx
      exact hy
  rw [e]
  exact MeasurableSet.iUnion fun i => (hc i).measurableSet_image.2 (hf i hS)

theorem measurable_sigma_left_prod_iff [StandardBorelSpace A]
    [∀ i, StandardBorelSpace (F i)] (f : Sigma F × A → B) :
    Measurable f ↔ ∀ i, Measurable (fun p : F i × A => f (⟨i,p.1⟩,p.2)) := by
  let _ : StandardBorelSpace (Sigma F) := standardBorel_countable_sigma
  let c (i : I) (p : F i × A) : Sigma F × A := (⟨i,p.1⟩,p.2)
  have hMk (i : I) : Measurable (@Sigma.mk I F i) := by
    intro S hS
    exact MeasurableSpace.measurableSet_iInf.1 hS i
  have hc (i : I) : MeasurableEmbedding (c i) :=
    ((hMk i).comp measurable_fst |>.prodMk measurable_snd).measurableEmbedding (by
      intro p q h
      exact Prod.ext (sigma_mk_injective (congrArg (Prod.fst : Sigma F × A → Sigma F) h))
        (congrArg (Prod.snd : Sigma F × A → A) h))
  exact ⟨fun h i => h.comp (hc i).measurable,fun h => measurable_of_chart_cover f c hc h (by
    rintro ⟨⟨i,x⟩,a⟩
    exact ⟨i,(x,a),rfl⟩)⟩

end Branch

section Code
variable {R : Type u} {C : Type v} [MeasurableSpace R] [MeasurableSpace C]

theorem standardBorel_markedCode [StandardBorelSpace R] [StandardBorelSpace C] :
    StandardBorelSpace (MarkedCode R C) := by
  let _ : ∀ n : ℕ, StandardBorelSpace (Σ m : ℕ, StageCode R C n m) :=
    fun _ => standardBorel_countable_sigma
  exact standardBorel_countable_sigma

theorem measurableSet_canonicalCodes [LinearOrder R] [LinearOrder C] [MeasurableEq R]
    (hR : Measurable fun p : R × R => p.1 < p.2) (hC : Measurable fun p : C × C => p.1 < p.2) :
    MeasurableSet {p : MarkedCode R C | p.canonical} := by
  apply measurableSet_setOfPred.2
  apply (measurable_countable_sigma_iff _).2
  intro n
  apply (measurable_countable_sigma_iff _).2
  intro m
  exact measurable_stage_canonical hR hC measurable_id

theorem standardBorel_canonicalCodes [LinearOrder R] [LinearOrder C] [StandardBorelSpace R]
    [StandardBorelSpace C] (hR : Measurable fun p : R × R => p.1 < p.2)
    (hC : Measurable fun p : C × C => p.1 < p.2) :
    StandardBorelSpace {p : MarkedCode R C | p.canonical} := by
  let _ : StandardBorelSpace (MarkedCode R C) := standardBorel_markedCode
  exact (measurableSet_canonicalCodes hR hC).standardBorel

end Code
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.measurable_sigma_left_prod_iff
#print axioms InvariantsUniversality.MarkedTable.standardBorel_canonicalCodes

open Set Function

namespace InvariantsUniversality.MarkedTable

universe u v w z
variable {R : Type u} {C : Type v} {n m n' m' : ℕ}

def andVariables (p : StageCode R C n m) (q : StageCode R C n' m') :
    Fin (n + n') → R :=
  Sum.elim p.1 q.1 ∘ finSumFinEquiv.symm

def andColumns (p : StageCode R C n m) (q : StageCode R C n' m') :
    Fin (m + m') → C :=
  Sum.elim p.2.2 q.2.2 ∘ finSumFinEquiv.symm

private theorem andColumns_cover (p : StageCode R C n m) (q : StageCode R C n' m')
    (c : C) (h : p.marked c ∨ q.marked c) : ∃ i, andColumns p q i = c := by
  rcases h with ⟨i,h⟩ | ⟨j,h⟩
  · exact ⟨finSumFinEquiv (.inl i), by simpa [andColumns] using h⟩
  · exact ⟨finSumFinEquiv (.inr j), by simpa [andColumns] using h⟩

noncomputable def andSelection (D : R → C → Bool)
    (p : StageCode R C n m) (q : StageCode R C n' m') : Finset (Fin (m + m')) := by
  classical
  exact Finset.univ.filter (fun i => defectUpdate And D p q (andColumns p q i))

private theorem mem_andSelection (D : R → C → Bool)
    (p : StageCode R C n m) (q : StageCode R C n' m') (i : Fin (m+m')) :
    i ∈ andSelection D p q ↔ defectUpdate And D p q (andColumns p q i) := by
  classical
  simp [andSelection]

noncomputable def andRaw (p : StageCode R C n m) (q : StageCode R C n' m')
    (s : Finset (Fin (m + m'))) : StageCode R C (n+n') s.card :=
  (andVariables p q,
    fun a => p.2.1 (fun i => a (finSumFinEquiv (.inl i))) &&
      q.2.1 (fun j => a (finSumFinEquiv (.inr j))),
    andColumns p q ∘ s.orderEmbOfFin rfl)

private theorem andRaw_base (p : StageCode R C n m) (q : StageCode R C n' m')
    (s : Finset (Fin (m + m'))) (x : R → Bool) :
    (andRaw p q s).base x ↔ p.base x ∧ q.base x := by
  simp [andRaw, StageCode.base, andVariables]

private theorem andRaw_marked (D : R → C → Bool)
    (p : StageCode R C n m) (q : StageCode R C n' m') (c : C) :
    (andRaw p q (andSelection D p q)).marked c ↔ defectUpdate And D p q c := by
  classical
  let s := andSelection D p q
  have h := defectUpdate_exact_finite_test And (fun ha hb => and_congr ha hb) D p q
    (andColumns p q) (andColumns_cover p q) c
  rw [h]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨s.orderEmbOfFin rfl i,hi,?_⟩
    exact (mem_andSelection D p q _).1 (s.orderEmbOfFin_mem rfl i)
  · rintro ⟨i,hi,hd⟩
    have hm : i ∈ s := (mem_andSelection D p q i).2 hd
    have hRange : range (s.orderEmbOfFin rfl) = s := s.range_orderEmbOfFin rfl
    obtain ⟨j,hj⟩ := (show i ∈ range (s.orderEmbOfFin rfl) from hRange.symm ▸ hm)
    exact ⟨j,(congrArg (andColumns p q) hj).trans hi⟩

private theorem andRaw_right (D : R → C → Bool)
    (p : StageCode R C n m) (q : StageCode R C n' m') (c : C) :
    (andRaw p q (andSelection D p q)).right D c ↔ p.right D c ∧ q.right D c := by
  classical
  unfold StageCode.right
  rw [andRaw_base, andRaw_marked]
  change ((p.base (fun r => D r c) ∧ q.base (fun r => D r c)) ↔
    ¬ ¬ (p.right D c ∧ q.right D c ↔ p.base (fun r => D r c) ∧ q.base (fun r => D r c))) ↔
    p.right D c ∧ q.right D c
  tauto

/-- A canonical Boolean record for intersection; all fresh right defects
come from the two input records, and every actual changed column is kept. -/
noncomputable def intersectStage [LinearOrder R] [LinearOrder C] (D : R → C → Bool)
    (p : StageCode R C n m) (q : StageCode R C n' m') : MarkedCode R C :=
  normalizeStage (andRaw p q (andSelection D p q))

theorem intersectStage_spec [LinearOrder R] [LinearOrder C] (D : R → C → Bool)
    (p : StageCode R C n m) (q : StageCode R C n' m') :
    let r := intersectStage D p q
    r.canonical ∧ (∀ x, r.2.2.base x ↔ p.base x ∧ q.base x) ∧
      ∀ c, r.2.2.right D c ↔ p.right D c ∧ q.right D c := by
  let s := andRaw p q (andSelection D p q)
  have h := normalizeStage_spec s
  have hBase (x : R → Bool) : (normalizeStage s).2.2.base x ↔ s.base x :=
    Iff.of_eq (congrArg (· = true) (h.2.1 x).symm)
  refine ⟨h.1,fun x=>(hBase x).trans (andRaw_base p q _ x),fun c=>?_⟩
  exact (iff_congr (hBase _) (not_congr (h.2.2 c).symm)).trans (andRaw_right D p q c)

/-- Complements preserve all exact defect columns, changing only the finite
truth word. Normalization is the same deterministic Borel map. -/
def complementRaw (p : StageCode R C n m) : StageCode R C n m :=
  (p.1, fun a => !(p.2.1 a), p.2.2)

noncomputable def complementStage [LinearOrder R] [LinearOrder C] (p : StageCode R C n m) :
    MarkedCode R C := normalizeStage (complementRaw p)

theorem complementStage_spec [LinearOrder R] [LinearOrder C] (D : R → C → Bool)
    (p : StageCode R C n m) :
    let r := complementStage p
    r.canonical ∧ (∀ x, r.2.2.base x ↔ ¬ p.base x) ∧
      ∀ c, r.2.2.right D c ↔ ¬ p.right D c := by
  classical
  have h := normalizeStage_spec (complementRaw p)
  have hBase (x : R → Bool) : (complementStage p).2.2.base x ↔ ¬ p.base x := by
    have H := h.2.1 x
    change (!(p.2.1 (fun i => x (p.1 i)))) = (complementStage p).2.2.2.1
      (fun i => x ((complementStage p).2.2.1 i)) at H
    unfold StageCode.base
    rw [← H]
    cases p.2.1 (fun i => x (p.1 i)) <;> simp
  refine ⟨h.1,hBase,fun c=>?_⟩
  have hm : (complementStage p).2.2.marked c ↔ p.marked c := (h.2.2 c).symm
  exact (iff_congr (hBase _) (not_congr hm)).trans (by unfold StageCode.right; tauto)

section Borel
variable {Z : Type w} {X : Type z} [MeasurableSpace R] [MeasurableSpace C]
  [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableEq R] [MeasurableEq C] [LinearOrder R] [LinearOrder C]

private theorem measurable_chosen_by_pieces {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable I] (g : A → B) (pieces : I → Set A) (hP : ∀ i, MeasurableSet (pieces i))
    (f : I → A → B) (hf : ∀ i, Measurable (f i)) (h : ∀ x, ∃ i, x ∈ pieces i)
    (he : ∀ i x, x ∈ pieces i → g x = f i x) : Measurable g := by
  intro S hS
  have e : g ⁻¹' S = ⋃ i, pieces i ∩ (f i ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := h x
      refine mem_iUnion.2 ⟨i,hi,?_⟩
      show f i x ∈ S
      rw [← he i x hi]
      exact hx
    · intro hx
      obtain ⟨i,hi,hi'⟩ := mem_iUnion.1 hx
      show g x ∈ S
      have hb : f i x ∈ S := hi'
      exact (he i x hi).symm ▸ hb
  rw [e]
  exact MeasurableSet.iUnion fun i => (hP i).inter (hf i hS)

omit [MeasurableEq R] [MeasurableEq C] [LinearOrder R] [LinearOrder C] in
private theorem measurable_andColumns {p : X → StageCode R C n m} {q : X → StageCode R C n' m'}
    (hp : Measurable p) (hq : Measurable q) (i : Fin (m+m')) :
    Measurable fun x => andColumns (p x) (q x) i := by
  cases e : finSumFinEquiv.symm i with
  | inl l => simpa [andColumns,e,Function.comp_def] using (measurable_pi_apply l).comp hp.snd.snd
  | inr j => simpa [andColumns,e,Function.comp_def] using (measurable_pi_apply j).comp hq.snd.snd

omit [MeasurableEq R] [MeasurableEq C] [LinearOrder R] [LinearOrder C] in
private theorem measurable_andRaw {p : X → StageCode R C n m} {q : X → StageCode R C n' m'}
    (hp : Measurable p) (hq : Measurable q) (s : Finset (Fin (m+m'))) :
    Measurable (fun x => andRaw (p x) (q x) s) := by
  have hv (i : Fin (n+n')) : Measurable fun x => andVariables (p x) (q x) i := by
    cases e : finSumFinEquiv.symm i with
    | inl l => simpa [andVariables,e,Function.comp_def] using (measurable_pi_apply l).comp hp.fst
    | inr j => simpa [andVariables,e,Function.comp_def] using (measurable_pi_apply j).comp hq.fst
  have ht : Measurable fun x => (andRaw (p x) (q x) s).2.1 := measurable_pi_iff.2 (by
    intro a
    exact (measurable_of_countable (fun yz : Bool × Bool => yz.1 && yz.2)).comp
      (((measurable_pi_apply (fun i => a (finSumFinEquiv (.inl i)))).comp hp.snd.fst).prodMk
        ((measurable_pi_apply (fun j => a (finSumFinEquiv (.inr j)))).comp hq.snd.fst)))
  exact (measurable_pi_iff.2 hv).prodMk (ht.prodMk
    (measurable_pi_iff.2 fun i => measurable_andColumns hp hq (s.orderEmbOfFin rfl i)))

theorem measurable_intersectStage
    (hR : Measurable fun p : R × R => p.1 < p.2) (hC : Measurable fun p : C × C => p.1 < p.2)
    {D : Z → R → C → Bool} (hD : Measurable (fun p : Z × (R × C) => D p.1 p.2.1 p.2.2))
    {p : X → StageCode R C n m} {q : X → StageCode R C n' m'} {z : X → Z}
    (hp : Measurable p) (hq : Measurable q) (hz : Measurable z) :
    Measurable (fun x => intersectStage (D (z x)) (p x) (q x)) := by
  classical
  let P (s : Finset (Fin (m+m'))) := {x | andSelection (D (z x)) (p x) (q x) = s}
  have hP (s : Finset (Fin (m+m'))) : MeasurableSet (P s) := by
    apply measurableSet_setOfPred.2
    have H (i : Fin (m+m')) : Measurable fun x => defectUpdate And (D (z x)) (p x) (q x)
        (andColumns (p x) (q x) i) :=
      measurable_defectUpdate hD And (measurable_fst.and measurable_snd)
        hp hq hz (measurable_andColumns hp hq i)
    have e (x : X) : andSelection (D (z x)) (p x) (q x) = s ↔
        ∀ i, defectUpdate And (D (z x)) (p x) (q x) (andColumns (p x) (q x) i) ↔ i ∈ s := by
      rw [Finset.ext_iff]
      simp only [mem_andSelection]
    simpa only [e] using Measurable.forall (fun i => (H i).iff measurable_const)
  apply measurable_chosen_by_pieces _ P hP (fun s x=>normalizeStage (andRaw (p x) (q x) s))
  · exact (fun s=>(measurable_normalizeStage hR hC).comp (measurable_andRaw hp hq s))
  · exact fun x=>⟨_,rfl⟩
  · intro s x hs
    change andSelection (D (z x)) (p x) (q x) = s at hs
    unfold intersectStage
    rw [hs]

theorem measurable_complementStage
    (hR : Measurable fun p : R × R => p.1 < p.2) (hC : Measurable fun p : C × C => p.1 < p.2)
    {p : X → StageCode R C n m} (hp : Measurable p) :
    Measurable (fun x => complementStage (p x)) := by
  apply (measurable_normalizeStage hR hC).comp
  exact hp.fst.prodMk ((measurable_pi_iff.2 fun a=>(measurable_of_countable Bool.not).comp
    ((measurable_pi_apply a).comp hp.snd.fst)).prodMk hp.snd.snd)

end Borel
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.intersectStage_spec
#print axioms InvariantsUniversality.MarkedTable.measurable_intersectStage
#print axioms InvariantsUniversality.MarkedTable.complementStage_spec
#print axioms InvariantsUniversality.MarkedTable.measurable_complementStage

open Set Function

namespace InvariantsUniversality.MarkedTable

universe u v w
variable {R : Type u} {C : Type v} {n m : ℕ}

abbrev BooleanMaskCode (R : Type u) (C : Type v) [LinearOrder R] [LinearOrder C] :=
  {p : MarkedCode R C // p.canonical}

namespace BooleanMaskCode

variable [LinearOrder R] [LinearOrder C]

def left (p : BooleanMaskCode R C) (a : R → Bool) : Prop := p.1.2.2.base a

def right (D : R → C → Bool) (p : BooleanMaskCode R C) (c : C) : Prop := p.1.2.2.right D c

theorem eq_of_reads (D : R → C → Bool) (p q : BooleanMaskCode R C)
    (hl : ∀ a, p.left a ↔ q.left a) (hr : ∀ c, p.right D c ↔ q.right D c) : p = q := by
  apply Subtype.ext
  apply MarkedCode.eq_of_canonical_same p.property q.property
  constructor
  · intro e
    have H := hl e
    unfold left StageCode.base at H
    cases h : p.1.2.2.2.1 (fun i => e (p.1.2.2.1 i)) <;>
      cases h' : q.1.2.2.2.1 (fun i => e (q.1.2.2.1 i)) <;> simp_all
  · intro c
    rw [← p.1.2.2.actual_defect D c, ← q.1.2.2.actual_defect D c]
    exact not_congr (iff_congr (hr c) (hl _))

noncomputable def meet (D : R → C → Bool) (p q : BooleanMaskCode R C) : BooleanMaskCode R C :=
  ⟨intersectStage D p.1.2.2 q.1.2.2,(intersectStage_spec D p.1.2.2 q.1.2.2).1⟩

noncomputable def compl (p : BooleanMaskCode R C) : BooleanMaskCode R C :=
  ⟨complementStage p.1.2.2,(complementStage_spec (fun _ _=>false) p.1.2.2).1⟩

noncomputable def join (D : R → C → Bool) (p q : BooleanMaskCode R C) : BooleanMaskCode R C :=
  (p.compl.meet D q.compl).compl

theorem meet_left (D : R → C → Bool) (p q : BooleanMaskCode R C) (a : R → Bool) :
    (p.meet D q).left a ↔ p.left a ∧ q.left a :=
  (intersectStage_spec D p.1.2.2 q.1.2.2).2.1 a

theorem meet_right (D : R → C → Bool) (p q : BooleanMaskCode R C) (c : C) :
    (p.meet D q).right D c ↔ p.right D c ∧ q.right D c :=
  (intersectStage_spec D p.1.2.2 q.1.2.2).2.2 c

theorem compl_left (p : BooleanMaskCode R C) (a : R → Bool) : p.compl.left a ↔ ¬ p.left a :=
  (complementStage_spec (fun _ _=>false) p.1.2.2).2.1 a

theorem compl_right (D : R → C → Bool) (p : BooleanMaskCode R C) (c : C) :
    p.compl.right D c ↔ ¬ p.right D c :=
  (complementStage_spec D p.1.2.2).2.2 c

theorem join_left (D : R → C → Bool) (p q : BooleanMaskCode R C) (a : R → Bool) :
    (p.join D q).left a ↔ p.left a ∨ q.left a := by
  classical
  simp only [join,compl_left,meet_left]
  tauto

theorem join_right (D : R → C → Bool) (p q : BooleanMaskCode R C) (c : C) :
    (p.join D q).right D c ↔ p.right D c ∨ q.right D c := by
  classical
  simp only [join,compl_right,meet_right]
  tauto

def constRaw (b : Bool) : StageCode R C 0 0 := (Fin.elim0,fun _=>b,Fin.elim0)

theorem constRaw_canonical (b : Bool) : (constRaw (R:=R) (C:=C) b).canonical :=
  ⟨fun i=>Fin.elim0 i, fun i=>Fin.elim0 i, fun i=>Fin.elim0 i⟩

def zero : BooleanMaskCode R C := ⟨MarkedCode.stage (constRaw false),constRaw_canonical false⟩
def one : BooleanMaskCode R C := ⟨MarkedCode.stage (constRaw true),constRaw_canonical true⟩

theorem zero_left (a : R → Bool) : ¬ (zero (C:=C)).left a := by
  change ¬ (false = true)
  decide

theorem one_left (a : R → Bool) : (one (C:=C)).left a := by
  rfl

theorem zero_right (D : R → C → Bool) (c : C) : ¬ zero.right D c := by
  change ¬ (false = true ↔ ¬ ∃ i : Fin 0, Fin.elim0 i = c)
  simp

theorem one_right (D : R → C → Bool) (c : C) : one.right D c := by
  change (true = true ↔ ¬ ∃ i : Fin 0, Fin.elim0 i = c)
  simp

def rowRaw (r : R) : StageCode R C 1 0 := (fun _=>r,fun a=>a 0,Fin.elim0)

def colRaw (c : C) : StageCode R C 0 1 := (Fin.elim0,fun _=>false,fun _=>c)

noncomputable def row (r : R) : BooleanMaskCode R C :=
  ⟨normalizeStage (rowRaw r),(normalizeStage_spec (rowRaw r)).1⟩

noncomputable def column (c : C) : BooleanMaskCode R C :=
  ⟨normalizeStage (colRaw c),(normalizeStage_spec (colRaw c)).1⟩

private theorem normal_read_left (p : StageCode R C n m) (a : R → Bool) :
    (normalizeStage p).2.2.base a ↔ p.base a :=
  Iff.of_eq (congrArg (· = true) ((normalizeStage_spec p).2.1 a).symm)

private theorem normal_read_right (D : R → C → Bool) (p : StageCode R C n m) (c : C) :
    (normalizeStage p).2.2.right D c ↔ p.right D c :=
  iff_congr (normal_read_left p _) (not_congr ((normalizeStage_spec p).2.2 c).symm)

theorem row_left (r : R) (a : R → Bool) : (row (C:=C) r).left a ↔ a r = true :=
  normal_read_left (rowRaw r) a

theorem row_right (D : R → C → Bool) (r : R) (c : C) : (row r).right D c ↔ D r c = true := by
  apply (normal_read_right D (rowRaw r) c).trans
  simp [rowRaw,StageCode.right, StageCode.base,StageCode.marked]

theorem column_left (c : C) (a : R → Bool) : ¬ (column c).left a := by
  rw [show (column c).left a ↔ (colRaw c).base a from normal_read_left (colRaw c) a]
  simp [colRaw,StageCode.base]

theorem column_right (D : R → C → Bool) (c c' : C) : (column c).right D c' ↔ c = c' := by
  apply (normal_read_right D (colRaw c) c').trans
  simp [colRaw, StageCode.right, StageCode.base,StageCode.marked]

section Borel
variable [MeasurableSpace R] [MeasurableSpace C] [MeasurableEq R] [MeasurableEq C]
variable (hR : Measurable fun t : R×R => t.1 < t.2) (hC : Measurable fun t : C×C => t.1 < t.2)

include hR hC

theorem measurable_row : Measurable (row (R:=R) (C:=C)) := by
  apply Measurable.subtype_mk
  exact (measurable_normalizeStage hR hC).comp ((measurable_pi_iff.2 fun _=>measurable_id).prodMk measurable_const)

theorem measurable_column : Measurable (column (R:=R) (C:=C)) := by
  apply Measurable.subtype_mk
  exact (measurable_normalizeStage hR hC).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_pi_iff.2 fun _=>measurable_id)))

theorem measurable_code_compl : Measurable (compl (R:=R) (C:=C)) := by
  have h : Measurable (fun p : MarkedCode R C => complementStage p.2.2) := by
    apply (measurable_countable_sigma_iff _).2
    intro n
    apply (measurable_countable_sigma_iff _).2
    intro m
    exact measurable_complementStage hR hC measurable_id
  exact (h.comp measurable_subtype_coe).subtype_mk

end Borel

section Joint
variable [MeasurableSpace R] [MeasurableSpace C] [StandardBorelSpace R] [StandardBorelSpace C]
variable {Z : Type w} [MeasurableSpace Z] [StandardBorelSpace Z]
variable (hR : Measurable fun t : R×R => t.1 < t.2) (hC : Measurable fun t : C×C => t.1 < t.2)
variable {D : Z → R → C → Bool} (hD : Measurable fun p : Z × (R × C) => D p.1 p.2.1 p.2.2)

include hR hC hD

theorem measurable_raw_intersect : Measurable (fun p : MarkedCode R C × (MarkedCode R C × Z) =>
    intersectStage (D p.2.2) p.1.2.2 p.2.1.2.2) := by
  let _ : StandardBorelSpace (MarkedCode R C) := standardBorel_markedCode
  let _ (n : ℕ) : StandardBorelSpace (Σ m : ℕ, StageCode R C n m) := standardBorel_countable_sigma
  apply (measurable_sigma_left_prod_iff _).2
  intro n
  apply (measurable_sigma_left_prod_iff _).2
  intro m
  have H : Measurable (fun p : MarkedCode R C × (StageCode R C n m × Z) =>
      intersectStage (D p.2.2) p.2.1 p.1.2.2) := by
    apply (measurable_sigma_left_prod_iff _).2
    intro n'
    apply (measurable_sigma_left_prod_iff _).2
    intro m'
    exact measurable_intersectStage hR hC hD measurable_snd.fst measurable_fst measurable_snd.snd
  exact H.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem measurable_code_meet : Measurable (fun p : Z × (BooleanMaskCode R C × BooleanMaskCode R C) =>
    p.2.1.meet (D p.1) p.2.2) := by
  apply Measurable.subtype_mk
  exact (measurable_raw_intersect hR hC hD).comp
    ((measurable_subtype_coe.comp measurable_snd.fst).prodMk
      ((measurable_subtype_coe.comp measurable_snd.snd).prodMk measurable_fst))

theorem measurable_code_join : Measurable (fun p : Z × (BooleanMaskCode R C × BooleanMaskCode R C) =>
    p.2.1.join (D p.1) p.2.2) :=
  (measurable_code_compl hR hC).comp ((measurable_code_meet hR hC hD).comp
    (measurable_fst.prodMk (((measurable_code_compl hR hC).comp measurable_snd.fst).prodMk
      ((measurable_code_compl hR hC).comp measurable_snd.snd))))

end Joint
end BooleanMaskCode
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.eq_of_reads
#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.row_right
#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.column_right
#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.measurable_code_meet
#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.measurable_code_join

open Set

namespace InvariantsUniversality.MarkedTable

universe u v w z

/-- An assignment for the free variables is kept separate from a column of the table. -/
abbrev Point (R : Type u) (C : Type v) := (R → Bool) ⊕ C

/-- The right-coordinate membership differs from evaluation of the left formula
at the actual table column on only a finite set. -/
def defect {R : Type u} {C : Type v} (D : R → C → Bool) (S : Set (Point R C)) : Set C :=
  {c | ¬ (Sum.inr c ∈ S ↔ Sum.inl (fun r => D r c) ∈ S)}

/-- Only finitely many Boolean variables are required to read the left coordinate. -/
def finitelySupported {R : Type u} {C : Type v} (S : Set (Point R C)) : Prop :=
  ∃ V : Set R, V.Finite ∧ ∀ x x' : R → Bool, (∀ i ∈ V, x i = x' i) →
    (Sum.inl x ∈ S ↔ Sum.inl x' ∈ S)

theorem defect_union_subset {R : Type u} {C : Type v} (D : R → C → Bool)
    (A B : Set (Point R C)) : defect D (A ∪ B) ⊆ defect D A ∪ defect D B := by
  classical
  intro y hy
  by_contra h
  have hA : Sum.inr y ∈ A ↔ Sum.inl (fun r => D r y) ∈ A :=
    not_not.mp (fun hA => h (Or.inl hA))
  have hB : Sum.inr y ∈ B ↔ Sum.inl (fun r => D r y) ∈ B :=
    not_not.mp (fun hB => h (Or.inr hB))
  exact hy (or_congr hA hB)

theorem defect_inter_subset {R : Type u} {C : Type v} (D : R → C → Bool)
    (A B : Set (Point R C)) : defect D (A ∩ B) ⊆ defect D A ∪ defect D B := by
  classical
  intro y hy
  by_contra h
  have hA : Sum.inr y ∈ A ↔ Sum.inl (fun r => D r y) ∈ A :=
    not_not.mp (fun hA => h (Or.inl hA))
  have hB : Sum.inr y ∈ B ↔ Sum.inl (fun r => D r y) ∈ B :=
    not_not.mp (fun hB => h (Or.inr hB))
  exact hy (and_congr hA hB)

theorem defect_compl {R : Type u} {C : Type v} (D : R → C → Bool) (S : Set (Point R C)) :
    defect D Sᶜ = defect D S := by
  ext y
  change (¬ (¬ Sum.inr y ∈ S ↔ ¬ Sum.inl (fun r => D r y) ∈ S)) ↔
    (¬ (Sum.inr y ∈ S ↔ Sum.inl (fun r => D r y) ∈ S))
  exact not_congr not_iff_not

/-- The literal free-table Boolean algebra, embedded into sets on assignments
and table columns. Finite syntax support and finite defect are both required. -/
def algebra {R : Type u} {C : Type v} (D : R → C → Bool) :
    BooleanSubalgebra (Set (Point R C)) where
  carrier := {S | finitelySupported S ∧ (defect D S).Finite}
  bot_mem' := by
    change finitelySupported (∅ : Set (Point R C)) ∧ (defect D ∅).Finite
    exact ⟨⟨∅, finite_empty, fun _ _ _ => Iff.rfl⟩, by simp [defect]⟩
  supClosed' := by
    rintro A ⟨⟨U, hU, hA⟩, dA⟩ B ⟨⟨V, hV, hB⟩, dB⟩
    refine ⟨⟨U ∪ V, hU.union hV, ?_⟩, (dA.union dB).subset (defect_union_subset D A B)⟩
    intro x x' h
    exact or_congr (hA x x' (fun i hi => h i (Or.inl hi))) (hB x x' (fun i hi => h i (Or.inr hi)))
  infClosed' := by
    rintro A ⟨⟨U, hU, hA⟩, dA⟩ B ⟨⟨V, hV, hB⟩, dB⟩
    refine ⟨⟨U ∪ V, hU.union hV, ?_⟩, (dA.union dB).subset (defect_inter_subset D A B)⟩
    intro x x' h
    exact and_congr (hA x x' (fun i hi => h i (Or.inl hi))) (hB x x' (fun i hi => h i (Or.inr hi)))
  compl_mem' := by
    rintro A ⟨⟨U, hU, hA⟩, dA⟩
    exact ⟨⟨U, hU, fun x x' h => not_congr (hA x x' h)⟩,
      (defect_compl D A).symm ▸ dA⟩

/-- The left generator is evaluated at each actual table column, with no defect. -/
def row {R : Type u} {C : Type v} (D : R → C → Bool) (r : R) : Set (Point R C) :=
  {p | Sum.elim (fun x => x r = true) (fun c => D r c = true) p}

/-- The right generator has precisely the singleton defect of this column. -/
def column {R : Type u} {C : Type v} (c : C) : Set (Point R C) :=
  {Sum.inr c}

theorem row_mem {R : Type u} {C : Type v} (D : R → C → Bool) (r : R) :
    row D r ∈ algebra D := by
  change finitelySupported (row D r) ∧ (defect D (row D r)).Finite
  refine ⟨⟨{r}, finite_singleton r, ?_⟩, by simp [defect, row]⟩
  intro x x' h
  change x r = true ↔ x' r = true
  rw [h r rfl]

theorem column_mem {R : Type u} {C : Type v} (D : R → C → Bool) (c : C) :
    column (R:=R) c ∈ algebra D := by
  change finitelySupported (column (R:=R) c) ∧ (defect D (column (R:=R) c)).Finite
  exact ⟨⟨∅, finite_empty, fun x x' _ => by simp [column]⟩, by
    simp [defect, column]⟩

theorem actual_table_mask {R : Type u} {C : Type v} (D : R → C → Bool) (r : R) (c : C) :
    (row D r ∩ column c).Nonempty ↔ D r c = true := by
  constructor
  · rintro ⟨p, hp, hq⟩
    have e : p = Sum.inr c := hq
    subst p
    exact hp
  · intro h
    exact ⟨Sum.inr c, h, rfl⟩

/-- A finite labelled partition is represented by its actual value function.
The finite range indexes exactly the nonempty fibers; each is a Boolean block. -/
structure Power {Ω : Type u} (B : BooleanSubalgebra (Set Ω)) (K : Type v) where
  val : Ω → K
  finiteRange : (range val).Finite
  fiber_mem : ∀ k, {x | val x = k} ∈ B

section Partition
variable {Ω : Type u} {B : BooleanSubalgebra (Set Ω)} {K : Type v}

/-- Two Boolean cells suffice to install any one chosen pair of values. -/
noncomputable def Power.mask (S : Set Ω) (hS : S ∈ B) (yes no : K) : Power B K := by
  classical
  let f (x : Ω) := if x ∈ S then yes else no
  have hfin : (range f).Finite := (finite_singleton no |>.insert yes).subset (by
    rintro z ⟨x, rfl⟩
    by_cases h : x ∈ S <;> simp [f, h])
  refine ⟨f, hfin, fun k => ?_⟩
  by_cases hy : yes = k <;> by_cases hn : no = k
  · have e : {x | f x = k} = univ := by ext x; simp [f, hy, hn]
    rw [e]
    exact B.top_mem
  · have e : {x | f x = k} = S := by ext x; by_cases h : x ∈ S <;> simp [f, h, hy, hn]
    rw [e]
    exact hS
  · have e : {x | f x = k} = Sᶜ := by ext x; by_cases h : x ∈ S <;> simp [f, h, hy, hn]
    rw [e]
    exact B.compl_mem hS
  · have e : {x | f x = k} = ∅ := by ext x; by_cases h : x ∈ S <;> simp [f, h, hy, hn]
    rw [e]
    exact B.bot_mem

theorem Power.mask_read (S : Set Ω) (hS : S ∈ B) (yes no : K) (x : Ω) [Decidable (x ∈ S)] :
    (Power.mask S hS yes no).val x = if x ∈ S then yes else no := by
  unfold Power.mask
  split <;> rename_i h <;> simp [h]

/-- The common refinement keeps the literal function values and merges exactly
those cells which carry the same output label. This includes nullary operations. -/
noncomputable def Power.lift {I : Type w} [Finite I] {A : I → Type v} {V : Type z}
    (op : ((i : I) → A i) → V) (p : (i : I) → Power B (A i)) : Power B V := by
  let g (x : Ω) (i : I) := (p i).val x
  have h := (Set.Finite.pi' (fun i => (p i).finiteRange)).subset
    (show range g ⊆ {f | ∀ i, f i ∈ range (p i).val} from by
      rintro _ ⟨x, rfl⟩ i
      exact ⟨x,rfl⟩)
  refine ⟨op ∘ g, ?_, fun v => ?_⟩
  · have e : range (op ∘ g) = op '' (range g) := by
      ext n
      exact ⟨fun ⟨x,hx⟩ => ⟨g x, ⟨x,rfl⟩,hx⟩, fun ⟨_,⟨x,hx⟩,hu⟩ => ⟨x,(congrArg op hx).trans hu⟩⟩
    rw [e]
    exact h.image op
  · let L := {w | w ∈ range g ∧ op w = v}
    have hL : L.Finite := h.subset (fun _ hn => hn.1)
    let _ : Finite L := hL.to_subtype
    let cell (w : (i : I) → A i) : Set Ω := ⋂ i, {x | (p i).val x = w i}
    have hc (w : (i : I) → A i) : cell w ∈ B := B.iInf_mem (fun i => (p i).fiber_mem (w i))
    have e : {x | (op ∘ g) x = v} = ⋃ w : L, cell w.val := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, cell, mem_iInter]
      constructor
      · intro hx
        exact ⟨⟨g x, ⟨x,rfl⟩, hx⟩, fun _ => rfl⟩
      · rintro ⟨q,hq⟩
        have H : g x = q.val := funext hq
        exact congrArg op H |>.trans q.property.2
    rw [e]
    exact B.iSup_mem (fun w : L => hc w.val)

/-- The actual table appears as a term-inequality comparison of two Boolean-power
marks, with row values (b,a) and column values (d,c). -/
theorem masked_readout {R : Type u} {C : Type v} {A A' : Type w} {T : Type z}
    (D : R → C → Bool) (r : R) (q : C) (a b : A) (c d : A') (op : A → A' → T)
    (h₀ : op a c = op a d) (h₁ : op b c ≠ op b d) :
    (fun x => op ((Power.mask (row D r) (row_mem D r) b a).val x)
                 ((Power.mask (column (R:=R) q) (column_mem D q) d c).val x)) ≠
    (fun x => op ((Power.mask (row D r) (row_mem D r) b a).val x) c) ↔ D r q = true := by
  classical
  simp only [Power.mask_read]
  rw [← actual_table_mask D r q]
  constructor
  · intro h
    by_contra hn
    apply h
    funext x
    by_cases hR : x ∈ row D r <;> by_cases hC : x ∈ column (R:=R) q
    · exact False.elim (hn ⟨x,hR,hC⟩)
    · simp [hR, hC]
    · simpa [hR,hC] using h₀.symm
    · simp [hR,hC]
  · rintro ⟨x,hR,hC⟩ e
    exact h₁ (by simpa [hR,hC] using (congrFun e x).symm)

theorem Power.lift_read {I : Type w} [Finite I] {A : I → Type v} {V : Type z}
    (op : ((i : I) → A i) → V) (p : (i : I) → Power B (A i)) (x : Ω) :
    (Power.lift op p).val x = op (fun i => (p i).val x) := rfl

/-- A subset of points has an exact description as one nonempty cell of the canonical label partition. -/
theorem Power.range_iff_nonempty_fiber (p : Power B K) (k : K) :
    k ∈ range p.val ↔ {x | p.val x = k}.Nonempty := Iff.rfl

end Partition

end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.actual_table_mask
#print axioms InvariantsUniversality.MarkedTable.Power.lift_read
#print axioms InvariantsUniversality.MarkedTable.masked_readout


open Set Function

namespace InvariantsUniversality.MarkedTable.BooleanMaskCode

universe u v
variable {R : Type u} {C : Type v} [LinearOrder R] [LinearOrder C]

/-- Decode the fixed canonical record on both the free assignment space and
the actual table columns. This is the book's Boolean algebra, rather than
a quotient whose operations depend on the chosen presentation. -/
def asSet (D : R → C → Bool) (p : BooleanMaskCode R C) : Set (Point R C) :=
  {x | Sum.elim p.left (p.right D) x}

theorem asSet_mem (D : R → C → Bool) (p : BooleanMaskCode R C) : p.asSet D ∈ algebra D := by
  change finitelySupported (p.asSet D) ∧ (defect D (p.asSet D)).Finite
  refine ⟨⟨range p.1.2.2.1,finite_range _,?_⟩,?_⟩
  · intro a b hab
    have e : (fun i=>a (p.1.2.2.1 i)) = (fun i=>b (p.1.2.2.1 i)) :=
      funext fun i=>hab _ ⟨i,rfl⟩
    change p.left a ↔ p.left b
    unfold left StageCode.base
    rw [e]
  · have e : defect D (p.asSet D) = range p.1.2.2.2.2 := by
      ext c
      exact p.1.2.2.actual_defect D c
    rw [e]
    exact finite_range _

theorem asSet_inj (D : R → C → Bool) : Injective (asSet D) := by
  intro p q h
  apply eq_of_reads D p q
  · intro a
    change Sum.inl a ∈ p.asSet D ↔ Sum.inl a ∈ q.asSet D
    rw [h]
  · intro c
    change Sum.inr c ∈ p.asSet D ↔ Sum.inr c ∈ q.asSet D
    rw [h]

/-- Every genuinely finite-support left formula and finite-deviation column
function has a canonical record in the standard Borel carrier. -/
theorem asSet_surj (D : R → C → Bool) (A : Set (Point R C)) (hA : A ∈ algebra D) :
    ∃ p : BooleanMaskCode R C, p.asSet D = A := by
  classical
  have H : finitelySupported A ∧ (defect D A).Finite := hA
  obtain ⟨⟨V,hV,hdep⟩,hD⟩ := H
  let S := hV.toFinset
  let T := hD.toFinset
  let rowIdx := S.orderEmbOfFin rfl
  let colIdx := T.orderEmbOfFin rfl
  have hV' : range rowIdx = V := (S.range_orderEmbOfFin rfl).trans hV.coe_toFinset
  have hD' : range colIdx = defect D A := (T.range_orderEmbOfFin rfl).trans hD.coe_toFinset
  have he (a : Fin S.card → Bool) : ∃ x : R → Bool, ∀ i, x (rowIdx i) = a i := by
    let x (r : R) := if h : ∃ j, rowIdx j = r then a (Classical.choose h) else false
    refine ⟨x,fun i=>?_⟩
    have H : ∃ j, rowIdx j = rowIdx i := ⟨i,rfl⟩
    simp only [x,dite_eq_left H]
    exact congrArg a (rowIdx.injective (Classical.choose_spec H))
  let p : StageCode R C S.card T.card := (rowIdx,fun a=>decide (Sum.inl (Classical.choose (he a)) ∈ A),colIdx)
  let q : BooleanMaskCode R C := ⟨normalizeStage p,(normalizeStage_spec p).1⟩
  have hL (x : R → Bool) : p.base x ↔ Sum.inl x ∈ A := by
    have hh (r : R) (hr : r ∈ V) : Classical.choose (he (fun i=>x (rowIdx i))) r = x r := by
      obtain ⟨i,rfl⟩ := (show r ∈ range rowIdx from hV'.symm ▸ hr)
      exact Classical.choose_spec (he (fun i=>x (rowIdx i))) i
    simpa [p, StageCode.base] using hdep (Classical.choose (he (fun i=>x (rowIdx i)))) x hh
  have hM (c : C) : p.marked c ↔ c ∈ defect D A := by
    change c ∈ range colIdx ↔ c ∈ defect D A
    rw [hD']
  have hR (c : C) : p.right D c ↔ Sum.inr c ∈ A := by
    unfold StageCode.right
    rw [hL, hM]
    change ((Sum.inl (fun r => D r c) ∈ A) ↔ ¬ ¬
      (Sum.inr c ∈ A ↔ Sum.inl (fun r => D r c) ∈ A)) ↔ _
    tauto
  have N := normalizeStage_spec p
  have Nl (a : R → Bool) : q.left a ↔ p.base a :=
    Iff.of_eq (congrArg (· = true) (N.2.1 a).symm)
  have Nr (c : C) : q.right D c ↔ p.right D c :=
    iff_congr (Nl _) (not_congr (N.2.2 c).symm)
  refine ⟨q,Set.ext ?_⟩
  intro point
  cases point with
  | inl a => exact (Nl a).trans (hL a)
  | inr c => exact (Nr c).trans (hR c)

/-- The raw-code carrier is equivalent to the literal Boolean power base. -/
noncomputable def asAlgebraEquiv (D : R → C → Bool) : BooleanMaskCode R C ≃ algebra D :=
  Equiv.ofBijective (fun p => ⟨p.asSet D,p.asSet_mem D⟩) ⟨
    fun _ _ h => asSet_inj D (congrArg Subtype.val h), fun ⟨A,hA⟩ => by
      obtain ⟨p, hp⟩ := asSet_surj D A hA
      exact ⟨p,Subtype.ext hp⟩⟩

theorem asSet_meet (D : R → C → Bool) (p q : BooleanMaskCode R C) :
    (p.meet D q).asSet D = p.asSet D ∩ q.asSet D := by
  ext point
  cases point with
  | inl x => exact meet_left D p q x
  | inr c => exact meet_right D p q c

theorem asSet_join (D : R → C → Bool) (p q : BooleanMaskCode R C) :
    (p.join D q).asSet D = p.asSet D ∪ q.asSet D := by
  ext point
  cases point with
  | inl x => exact join_left D p q x
  | inr c => exact join_right D p q c

theorem asSet_compl (D : R → C → Bool) (p : BooleanMaskCode R C) :
    p.compl.asSet D = (p.asSet D)ᶜ := by
  ext point
  cases point with
  | inl x => exact compl_left p x
  | inr c => exact compl_right D p c

theorem asSet_zero (D : R → C → Bool) : (zero (R:=R) (C:=C)).asSet D = ∅ := by
  ext point
  cases point with
  | inl x => exact iff_false_intro (zero_left x)
  | inr c => exact iff_false_intro (zero_right D c)

theorem asSet_one (D : R → C → Bool) : (one (R:=R) (C:=C)).asSet D = univ := by
  ext point
  cases point with
  | inl x => exact iff_true_intro (one_left x)
  | inr c => exact iff_true_intro (one_right D c)

theorem asSet_row (D : R → C → Bool) (r : R) :
    (row (C:=C) r).asSet D = MarkedTable.row D r := by
  ext point
  cases point with
  | inl x => exact row_left r x
  | inr c => exact row_right D r c

theorem asSet_column (D : R → C → Bool) (c : C) :
    (column (R:=R) c).asSet D = MarkedTable.column c := by
  ext point
  cases point with
  | inl x =>
    exact ⟨fun h => (column_left c x h).elim,
      fun h => by
        have he : (Sum.inl x : Point R C) = Sum.inr c := h
        cases he⟩
  | inr c' =>
    exact (column_right D c c').trans (⟨fun h => congrArg Sum.inr h.symm,
      fun h => (Sum.inr.inj h).symm⟩)

end InvariantsUniversality.MarkedTable.BooleanMaskCode

#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.asAlgebraEquiv
#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.asSet_meet
#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.asSet_row
#print axioms InvariantsUniversality.MarkedTable.BooleanMaskCode.asSet_column
