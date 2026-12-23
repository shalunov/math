module
public import BBMRegularOntoExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

/-- Well-founded generating expressions and their literal ordinal heights. -/
inductive RankedSet {X : Type} (δ : Cardinal.{0}) (D : Set (Set X)) :
    Ordinal.{0} → Set X → Prop
  | basic {s : Set X} : s ∈ D → RankedSet δ D 0 s
  | empty : RankedSet δ D 0 ∅
  | compl {a : Ordinal.{0}} {s : Set X} : RankedSet δ D a s → RankedSet δ D (Order.succ a) sᶜ
  | iUnion {I : Type} {a : I → Ordinal.{0}} {s : I → Set X} :
      Cardinal.mk I ≤ δ → (∀ i, RankedSet δ D (a i) (s i)) →
      RankedSet δ D (⨆ i, Order.succ (a i)) (⋃ i, s i)

def Generated {X : Type} (δ : Cardinal.{0}) (D : Set (Set X)) (s : Set X) : Prop :=
  ∃ a, RankedSet δ D a s

def SmallUnionClosed {X : Type} (δ : Cardinal.{0}) (P : Set X → Prop) : Prop :=
  ∀ (I : Type), Cardinal.mk I ≤ δ → ∀ s : I → Set X, (∀ i, P (s i)) → P (⋃ i, s i)

theorem generated_is_closed {X : Type} (δ : Cardinal.{0}) (D : Set (Set X)) :
    (∀ s ∈ D, Generated δ D s) ∧ Generated δ D ∅ ∧
      (∀ s, Generated δ D s → Generated δ D sᶜ) ∧ SmallUnionClosed δ (Generated δ D) := by
  refine ⟨fun s hs => ⟨0,.basic hs⟩,⟨0,.empty⟩,?_,?_⟩
  · rintro _ ⟨a,h⟩
    exact ⟨Order.succ a,.compl h⟩
  · intro I hI s hs
    choose a h using hs
    exact ⟨⨆ i, Order.succ (a i),.iUnion hI h⟩

theorem generated_is_least {X : Type} (δ : Cardinal.{0}) (D : Set (Set X)) (P : Set X → Prop)
    (hb : ∀ s ∈ D, P s) (he : P ∅) (hc : ∀ s, P s → P sᶜ)
    (hu : SmallUnionClosed δ P) {s : Set X} (h : Generated δ D s) : P s := by
  obtain ⟨_,h⟩ := h
  induction h with
  | basic h => exact hb _ h
  | empty => exact he
  | compl h ih => exact hc _ ih
  | iUnion hI _ ih => exact hu _ hI _ ih

theorem RankedSet.lt_succ {X : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) {D : Set (Set X)}
    {a : Ordinal.{0}} {s : Set X} (h : RankedSet δ D a s) : a < (Order.succ δ).ord := by
  have hd := hδ.trans (Order.le_succ δ)
  have hlim := isSuccLimit_ord hd
  induction h with
  | basic => exact hlim.pos
  | empty => exact hlim.pos
  | compl h ih => exact hlim.succ_lt ih
  | iUnion hI _ ih =>
    apply Ordinal.iSup_lt_of_lt_cof _ (fun i => hlim.succ_lt (ih i))
    rw [(isRegular_succ hδ).cof_ord]
    exact hI.trans_lt (Order.lt_succ δ)

theorem RankedSet.preimage {X Y : Type} {δ : Cardinal.{0}} {D : Set (Set X)} {a : Ordinal.{0}}
    {s : Set X} (h : RankedSet δ D a s) (f : Y → X) :
    RankedSet δ ((fun U => f ⁻¹' U) '' D) a (f ⁻¹' s) := by
  induction h with
  | basic h => exact .basic ⟨_,h,rfl⟩
  | empty => exact .empty
  | compl h ih => exact .compl ih
  | iUnion hI _ ih =>
    rw [Set.preimage_iUnion]
    exact .iUnion hI ih

def SmallPresentation (δ : Cardinal.{0}) (X : Type) : Prop :=
  ∀ F : Set (Set X), Cardinal.mk F ≤ Cardinal.mk X →
    ∃ D : Set (Set X), Cardinal.mk D ≤ δ ∧ ∀ s ∈ F, Generated δ D s

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.RankedSet.lt_succ
#print axioms InvariantsUniversality.RankPacking.generated_is_least
