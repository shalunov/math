module
public import WideRankFieldExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

abbrev EvalIndex (δ : Cardinal.{0}) := δ.ord.ToType
abbrev EvalCube (δ : Cardinal.{0}) := EvalIndex δ → Bool
abbrev EvalTag (δ : Cardinal.{0}) := EvalIndex δ ⊕ Fin 3
abbrev EvalRaw (δ : Cardinal.{0}) := List (EvalIndex δ) → EvalTag δ

def evalNode {δ : Cardinal.{0}} (tag : EvalTag δ) (t : EvalIndex δ → EvalRaw δ) : EvalRaw δ
  | [] => tag
  | i :: l => t i l

inductive EvalInterprets {X : Type} {δ : Cardinal.{0}} (i₀ : EvalIndex δ)
    (B : EvalIndex δ → Set X) : EvalRaw δ → Set X → Prop
  | bit {c i} : c [] = Sum.inl i → EvalInterprets i₀ B c (B i)
  | empty {c} : c [] = Sum.inr 0 → EvalInterprets i₀ B c ∅
  | compl {c s} : c [] = Sum.inr 1 →
      EvalInterprets i₀ B (fun l => c (i₀ :: l)) s → EvalInterprets i₀ B c sᶜ
  | union {c : EvalRaw δ} {s : EvalIndex δ → Set X} : c [] = Sum.inr 2 →
      (∀ i, EvalInterprets i₀ B (fun l => c (i :: l)) (s i)) →
      EvalInterprets i₀ B c (⋃ i, s i)

theorem EvalInterprets.unique {X : Type} {δ : Cardinal.{0}} {i₀ : EvalIndex δ}
    {B : EvalIndex δ → Set X} {c : EvalRaw δ} {s t : Set X}
    (hs : EvalInterprets i₀ B c s) (ht : EvalInterprets i₀ B c t) : s = t := by
  induction hs generalizing t with
  | bit e =>
    cases ht with
    | bit f => exact congrArg B (Sum.inl.inj (e.symm.trans f))
    | empty f => cases e.symm.trans f
    | compl f _ => cases e.symm.trans f
    | union f _ => cases e.symm.trans f
  | empty e =>
    cases ht with
    | bit f => cases e.symm.trans f
    | empty _ => rfl
    | compl f _ => have hef := Sum.inr.inj (e.symm.trans f); omega
    | union f _ => have hef := Sum.inr.inj (e.symm.trans f); omega
  | compl e _ ih =>
    cases ht with
    | bit f => cases e.symm.trans f
    | empty f => have hef := Sum.inr.inj (e.symm.trans f); omega
    | compl _ hh => exact congrArg Set.compl (ih hh)
    | union f _ => have hef := Sum.inr.inj (e.symm.trans f); omega
  | union e _ ih =>
    cases ht with
    | bit f => cases e.symm.trans f
    | empty f => have hef := Sum.inr.inj (e.symm.trans f); omega
    | compl f _ => have hef := Sum.inr.inj (e.symm.trans f); omega
    | union _ hh => congr 1; funext i; exact ih i (hh i)

theorem evalIndex_card (δ : Cardinal.{0}) : #(EvalIndex δ) = δ := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

theorem exists_evalRaw {X : Type} {δ : Cardinal.{0}} (i₀ : EvalIndex δ)
    {B : EvalIndex δ → Set X} {s : Set X} (hs : Generated δ (range B) s) :
    ∃ c, EvalInterprets i₀ B c s := by
  obtain ⟨a,h⟩ := hs
  induction h with
  | basic h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨fun _ => Sum.inl i,.bit rfl⟩
  | empty => exact ⟨fun _ => Sum.inr 0,.empty rfl⟩
  | compl _ ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨evalNode (Sum.inr 1) (fun _ => c),.compl rfl h⟩
  | @iUnion I _ s hI _ ih =>
    choose c hc using ih
    obtain ⟨e⟩ := (Cardinal.le_def I (EvalIndex δ)).mp (hI.trans_eq (evalIndex_card δ).symm)
    let cj (j : EvalIndex δ) : EvalRaw δ := if h : ∃ i, e i = j then c h.choose else fun _ => Sum.inr 0
    let sj (j : EvalIndex δ) : Set X := if h : ∃ i, e i = j then s h.choose else ∅
    have hj (j) : EvalInterprets i₀ B (cj j) (sj j) := by
      by_cases h : ∃ i, e i = j
      · simpa [cj,sj,h] using hc h.choose
      · simpa [cj,sj,h] using
          (EvalInterprets.empty (i₀ := i₀) (B := B) (c := fun _ => Sum.inr 0) rfl)
    have hEq : (⋃ j, sj j) = ⋃ i, s i := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j,hx⟩
        by_cases h : ∃ i, e i = j
        · exact ⟨h.choose,by simpa [sj,h] using hx⟩
        · simp [sj,h] at hx
      · rintro ⟨i,hx⟩
        have h : ∃ k, e k = e i := ⟨i,rfl⟩
        exact ⟨e i,by simpa [sj,h,e.injective h.choose_spec] using hx⟩
    rw [← hEq]
    exact ⟨evalNode (Sum.inr 2) cj,.union rfl hj⟩


theorem evalCube_card (δ : Cardinal.{0}) : #(EvalCube δ) = 2 ^ δ := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, evalIndex_card, Cardinal.mk_bool]

theorem evalIndex_nonempty {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) : Nonempty (EvalIndex δ) :=
  Cardinal.mk_ne_zero_iff.mp ((evalIndex_card δ).trans_ne (aleph0_pos.trans_le hδ).ne')

theorem evalPower {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) : ((2 : Cardinal.{0}) ^ δ) ^ δ = 2 ^ δ := by
  rw [← Cardinal.power_mul, Cardinal.mul_eq_self hδ]

theorem evalRaw_card_le {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) : #(EvalRaw δ) ≤ 2 ^ δ := by
  have hI : ℵ₀ ≤ #(EvalIndex δ) := (evalIndex_card δ).symm ▸ hδ
  let : Infinite (EvalIndex δ) := Cardinal.aleph0_le_mk_iff.mp hI
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_list_eq_mk,
    evalIndex_card, Cardinal.mk_sum, Cardinal.mk_fin, evalIndex_card]
  have h3 : ((3 : ℕ) : Cardinal.{0}) ≤ δ := (Cardinal.natCast_lt_aleph0 (n := 3)).le.trans hδ
  rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.add_eq_max hδ, max_eq_left h3]
  calc
    δ ^ δ ≤ ((2 : Cardinal.{0}) ^ δ) ^ δ := Cardinal.power_le_power_right (Cardinal.cantor δ).le
    _ = 2 ^ δ := evalPower hδ

theorem evalGenerated_card_le {X : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (B : EvalIndex δ → Set X) : #({s : Set X // Generated δ (range B) s}) ≤ 2 ^ δ := by
  let i₀ := (evalIndex_nonempty hδ).some
  let f (s : {s : Set X // Generated δ (range B) s}) := (exists_evalRaw i₀ s.property).choose
  apply le_trans (Cardinal.mk_le_of_injective (f := f) ?_) (evalRaw_card_le hδ)
  intro s t h
  apply Subtype.ext
  have hs := (exists_evalRaw i₀ s.property).choose_spec
  have ht := (exists_evalRaw i₀ t.property).choose_spec
  change f s = f t at h
  change EvalInterprets i₀ B (f s) s.val at hs
  change EvalInterprets i₀ B (f t) t.val at ht
  rw [h] at hs
  exact hs.unique ht

def evalBit {δ : Cardinal.{0}} (i : EvalIndex δ) : Set (EvalCube δ) := {z | z i = true}

abbrev EvalBorel (δ : Cardinal.{0}) := {s : Set (EvalCube δ) // Generated δ (range evalBit) s}
abbrev EvalCode (δ : Cardinal.{0}) := EvalIndex δ → EvalBorel δ

theorem evalCode_card_le {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) : #(EvalCode δ) ≤ 2 ^ δ := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, evalIndex_card]
  exact (Cardinal.power_le_power_right (evalGenerated_card_le hδ evalBit)).trans_eq (evalPower hδ)

def evalSectionwise {δ : Cardinal.{0}} (p : EvalCode δ) (q : EvalCube δ) : EvalCube δ :=
  fun i => decide (q ∈ (p i).val)

theorem evalSectionwise_bit {δ : Cardinal.{0}} (p : EvalCode δ) (q : EvalCube δ)
    (i : EvalIndex δ) : evalSectionwise p q i = true ↔ q ∈ (p i).val :=
  decide_eq_true_iff

end
end InvariantsUniversality.RankPacking

#print axioms InvariantsUniversality.RankPacking.evalCode_card_le
