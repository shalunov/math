import IUPrintedErasureNameEquivalenceStock
import Mathlib.Data.Nat.Pairing

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
variable {b : Ordinal.{u}}

/-- Countable finite expansion shapes, with occurrence slots only at
retained leaves. Forest syntax is kept explicit. -/
inductive ErasureTree (Q : Type*) where
  | keep : Q → ℕ → ErasureTree Q
  | erased : Q → ℕ → List (Q×ℕ) → ErasureTree Q → ErasureTree Q
  | nil : ErasureTree Q
  | cons : ErasureTree Q → ErasureTree Q → ErasureTree Q


private def fieldCode {Q : Type*} [Countable Q] : Q→ℕ :=
  (Countable.exists_injective_nat Q).choose

private theorem fieldCode_inj {Q : Type*} [Countable Q] : Injective (@fieldCode Q _) :=
  (Countable.exists_injective_nat Q).choose_spec

def ErasureTree.natCode {Q : Type*} [Countable Q] : ErasureTree Q→ℕ
  | .keep q i=>Nat.pair 0 (fieldCode (q,i))
  | .erased q n ts k=>Nat.pair 1 (Nat.pair (fieldCode (q,n,ts)) k.natCode)
  | .nil=>Nat.pair 2 0
  | .cons h t=>Nat.pair 3 (Nat.pair h.natCode t.natCode)

theorem ErasureTree.natCode_inj {Q : Type*} [Countable Q] :
    Injective (@ErasureTree.natCode Q _) := by
  intro a
  induction a with
  | keep q i =>
    intro b h
    cases b <;> simp only [natCode,Nat.pair_eq_pair] at h
    · have he := fieldCode_inj h.2
      cases he
      rfl
    all_goals omega
  | erased q n ts T ih =>
    intro b h
    cases b <;> simp only [natCode,Nat.pair_eq_pair] at h
    case erased r m us U =>
      have he := fieldCode_inj h.2.1
      cases he
      have eq := ih h.2.2
      cases eq
      rfl
    all_goals omega
  | nil =>
    intro b h
    cases b <;> simp only [natCode,Nat.pair_eq_pair] at h
    · omega
    · omega
    · rfl
    · omega
  | cons T U ihT ihU =>
    intro b h
    cases b <;> simp only [natCode,Nat.pair_eq_pair] at h
    case cons V W =>
      exact congrArg₂ ErasureTree.cons (ihT h.2.1) (ihU h.2.2)
    all_goals omega

instance {Q : Type*} [Countable Q] : Countable (ErasureTree Q) :=
  ErasureTree.natCode_inj.countable

def ErasureTree.shape {Q : Type*} : ErasureTree Q→ErasureTree Q
  | .keep q _=>.keep q 0
  | .erased q n ts k=>.erased q n ts k.shape
  | .nil=>.nil
  | .cons h t=>.cons h.shape t.shape

def ErasureTree.leaves {Q : Type*} : ErasureTree Q→List (Q×ℕ)
  | .keep q i=>[(q,i)]
  | .erased _ _ _ k=>k.leaves
  | .nil=>[]
  | .cons h t=>h.leaves++t.leaves

theorem ErasureTree.shape_leafCount {Q : Type*} (e : ErasureTree Q) :
    e.shape.leaves.length=e.leaves.length := by
  induction e <;> simp_all [ErasureTree.shape,ErasureTree.leaves]

abbrev RawSlot (b : Ordinal.{u}) := Rank b×ℕ

inductive ExpansionTask (b : Ordinal.{u}) where
  | one : RawSlot b → ExpansionTask b
  | many : List (RawSlot b) → ExpansionTask b

def ExpansionTask.below (r : Rank b) : ExpansionTask b→Prop
  | .one p=>p.1.1<r.1
  | .many l=>∀ p∈l,p.1.1<r.1

def sourceSlots {r : Rank b} (C : SlotRequirements r) : List (RawSlot b) :=
  C.map fun k=>(k.1.1,k.2.1)

def targetSlots {r : Rank b} (C : SlotRequirements r) : List (RawSlot b) :=
  C.map fun k=>(k.1.1,k.2.2)

abbrev ErasureReaders (H : Set (RawPlacementPresentation b)) (S : Set (Rank b)) :=
  ∀ r : Rank b,r∉S→ErasureReader H r

variable {H : Set (RawPlacementPresentation b)} {S : Set (Rank b)}
variable (D : ErasureReaders H S)

def expansionValid (x : RawPlacementPresentation b) :
    ErasureTree (Rank b) → ExpansionTask b → Prop
  | .keep q i,.one p=>p=(q,i) ∧ q∈S
  | .erased q n ts child,.one p=>p.1=q ∧ ∃ hq : q∉S, ∃ C : SlotRequirements q,
      targetSlots C=ts ∧ nameWorks (D q hq) (repeatedRaw x) p.2 n C ∧
        expansionValid x child (.many (sourceSlots C))
  | .nil,.many l=>l=[]
  | .cons h t,.many (p::l)=>expansionValid x h (.one p) ∧ expansionValid x t (.many l)
  | _,_=>False

theorem repeatedRaw_measurable : Measurable (@repeatedRaw b) := by
  refine Measurable.of_eval fun r=>Measurable.of_eval fun i=>Measurable.of_eval fun P=>?_
  let Q : PlacementRecord r := rewriteRecord (fun _ j=>j.unpair.1) P
  change Measurable fun x : RawPlacementPresentation b=>x r i.unpair.1 Q
  exact (measurable_pi_apply Q).comp ((measurable_pi_apply i.unpair.1).comp (measurable_pi_apply r))

theorem expansionValid_measurable [Countable (Rank b)] (T : ErasureTree (Rank b)) :
    ∀ a : ExpansionTask b,MeasurableSet {x | expansionValid D x T a} := by
  induction T with
  | keep q i =>
    intro a
    cases a
    · simp [expansionValid]
    · simp [expansionValid]
  | erased q n ts E ih =>
    intro a
    cases a with
    | one p =>
      by_cases hq : q∈S
      · simp [expansionValid,hq]
      · by_cases hp : p.1=q
        · have eq : {x | expansionValid D x (.erased q n ts E) (.one p)} =
              {x | ∃ C : SlotRequirements q, targetSlots C=ts ∧
                nameWorks (D q hq) (repeatedRaw x) p.2 n C ∧ expansionValid D x E (.many (sourceSlots C))} :=
            Set.ext fun x=>by simp [expansionValid,hp,hq]
          rw [eq]
          apply measurableSet_exists_countable_readout
          intro C
          by_cases hC : targetSlots C=ts
          · have hN : MeasurableSet {x | nameWorks (D q hq) (repeatedRaw x) p.2 n C} :=
              (nameWorks_measurable (D q hq) p.2 n C).preimage repeatedRaw_measurable
            simp only [hC,true_and]
            exact hN.inter (ih (.many (sourceSlots C)))
          · simp [hC]
        · simp [expansionValid,hp]
    | many l => simp [expansionValid]
  | nil =>
    intro a
    cases a <;> simp [expansionValid]
  | cons B C ihB ihC =>
    intro a
    cases a with
    | one p => simp [expansionValid]
    | many l =>
      cases l
      · simp [expansionValid]
      · exact (ihB _).inter (ihC _)

theorem sourceSlots_below {r : Rank b} (C : SlotRequirements r) :
    (ExpansionTask.many (sourceSlots C)).below r := by
  intro p hp
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
  exact k.1.2

theorem expansionValid_leaves {x : RawPlacementPresentation b}
    (r : Rank b) (T : ErasureTree (Rank b)) (a : ExpansionTask b)
    (hT : expansionValid D x T a) (ha : a.below r) :
    ∀ p∈T.leaves,p.1∈S ∧ p.1.1<r.1 := by
  induction T generalizing a r with
  | keep q k =>
    cases a with
    | one p =>
      obtain ⟨rfl,hq⟩ := hT
      intro p hp
      have e : p=(q,k) := List.mem_singleton.mp hp
      exact e.symm ▸ ⟨hq,ha⟩
    | many l => exact False.elim hT
  | erased q n ts K ih =>
    cases a with
    | one p =>
      obtain ⟨he,hq,C,_,_,hC⟩ := hT
      have old := ih q (.many (sourceSlots C)) hC (sourceSlots_below C)
      intro v hv
      have hr : q.1<r.1 := he ▸ ha
      exact ⟨(old v hv).1,(old v hv).2.trans hr⟩
    | many l => exact False.elim hT
  | nil => simp [ErasureTree.leaves]
  | cons B C ihB ihC =>
    cases a with
    | one p => exact False.elim hT
    | many l =>
      cases l with
      | nil => exact False.elim hT
      | cons p l =>
        intro t ht
        rcases List.mem_append.mp ht with h|h
        · exact ihB r (.one p) hT.1 (ha _ (List.mem_cons_self)) _ h
        · exact ihC r (.many l) hT.2 (fun q h=>ha q (List.mem_cons_of_mem _ h)) _ h

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.expansionValid_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.expansionValid_leaves
