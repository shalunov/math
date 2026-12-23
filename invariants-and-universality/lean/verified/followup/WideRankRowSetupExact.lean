module
public import SimultaneousRankPackingExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

def RectFamily (X Y : Type) : Set (Set (X×Y)) := Set.image2 Set.prod Set.univ Set.univ

abbrev RectGenerated (δ : Cardinal.{0}) (X Y : Type) (S : Set (X×Y)) :=
  Generated δ (RectFamily X Y) S

def rowsOn {X Y : Type} (U : Set X) (f : X → Set Y) : Set (X×Y) :=
  {z | z.1 ∈ U ∧ z.2 ∈ f z.1}

theorem rect_basic {X Y : Type} (δ : Cardinal.{0}) (U : Set X) (V : Set Y) :
    RectGenerated δ X Y (U ×ˢ V) :=
  ⟨0,.basic ⟨U,Set.mem_univ _,V,Set.mem_univ _,rfl⟩⟩

theorem generated_double_union {X : Type} (δ : Cardinal.{0}) (hδ : ℵ₀ ≤ δ)
    (D : Set (Set X)) {P Q : Set X} (hP : Generated δ D P) (hQ : Generated δ D Q) :
    Generated δ D (P ∪ Q) := by
  let f (b : Bool) := if b then P else Q
  have hc : Cardinal.mk Bool ≤ δ := Cardinal.mk_le_aleph0.trans hδ
  have hm : ∀ b : Bool, Generated δ D (f b) := by
    intro b
    cases b <;> assumption
  have h := (generated_is_closed δ D).2.2.2 Bool hc f hm
  have e : (⋃ b, f b) = P ∪ Q := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_union]
    constructor
    · rintro ⟨b,hb⟩
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (h|h)
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
  exact e ▸ h

theorem generated_inter {X : Type} (δ : Cardinal.{0}) (hδ : ℵ₀ ≤ δ)
    (D : Set (Set X)) {P Q : Set X} (hP : Generated δ D P) (hQ : Generated δ D Q) :
    Generated δ D (P ∩ Q) := by
  have hc := (generated_is_closed δ D).2.2.1
  have h := hc _ (generated_double_union δ hδ D (hc _ hP) (hc _ hQ))
  simpa only [Set.compl_union, compl_compl] using h

theorem normalized_union {X : Type} {δ : Cardinal.{0}} (D : Set (Set X))
    {α : Ordinal.{0}} (hα : 0 < α) {I : Type} (hI : Cardinal.mk I ≤ δ)
    (f : I → Set X) (a : I → Ordinal.{0})
    (ha : ∀ i, a i < α) (hr : ∀ i, RankedSet δ D (a i) (f i)) :
    ∃ F : Initial δ → Set X, (∀ k, ∃ b < α, RankedSet δ D b (F k)) ∧
      (⋃ k, F k) = ⋃ i, f i := by
  obtain ⟨e⟩ := (Cardinal.le_def I (Initial δ)).mp (by rw [Initial,Cardinal.mk_ord_toType]; exact hI)
  let F (k : Initial δ) := if h : ∃ i, e i=k then f h.choose else ∅
  refine ⟨F,fun k => ?_,?_⟩
  · by_cases h : ∃ i, e i=k
    · change ∃ b < α, RankedSet δ D b (if h : ∃ i, e i=k then f h.choose else ∅)
      rw [dite_eq_left h]
      exact ⟨a h.choose,ha _,hr _⟩
    · change ∃ b < α, RankedSet δ D b (if h : ∃ i, e i=k then f h.choose else ∅)
      rw [dite_eq_right h]
      exact ⟨0,hα,.empty⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩
      by_cases h : ∃ i, e i=k
      · exact ⟨h.choose,by simpa only [F,dite_eq_left h] using hk⟩
      · simp [F,dite_eq_right h] at hk
    · rintro ⟨i,hi⟩
      let h : ∃ j, e j=e i := ⟨i,rfl⟩
      refine ⟨e i,?_⟩
      change x ∈ (if h : ∃ j, e j=e i then f h.choose else ∅)
      rw [dite_eq_left h,e.injective h.choose_spec]
      exact hi

theorem ranked_top_cases {X : Type} {δ : Cardinal.{0}} {D : Set (Set X)} {f : Set X}
    {r α : Ordinal.{0}} (h : RankedSet δ D r f) (hr : r ≤ α) :
    f ∈ D ∨ f = ∅ ∨ (∃ b < α, RankedSet δ D b fᶜ) ∨
      (∃ F : Initial δ → Set X, (∀ k, ∃ b < α, RankedSet δ D b (F k)) ∧ (⋃ k, F k) = f) := by
  cases h with
  | basic h => exact Or.inl h
  | empty => exact Or.inr (Or.inl rfl)
  | compl h =>
    refine Or.inr (Or.inr (Or.inl ⟨_,(Order.lt_succ _).trans_le hr,?_⟩))
    simpa only [compl_compl] using h
  | @iUnion I ranks f hI h =>
    by_cases hN : Nonempty I
    · have hb (i : I) : ranks i < α :=
        (Order.lt_succ _).trans_le ((Ordinal.le_iSup (fun j => Order.succ (ranks j)) i).trans hr)
      exact Or.inr (Or.inr (Or.inr (normalized_union D ((show 0 ≤ ranks hN.some from bot_le).trans_lt (hb hN.some)) hI f ranks hb h)))
    · refine Or.inr (Or.inl ?_)
      let : IsEmpty I := not_nonempty_iff.mp hN
      simp

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.ranked_top_cases
