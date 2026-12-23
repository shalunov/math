module
public import WideRankTransportExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

theorem bit_word_card (δ : Cardinal.{0}) : Cardinal.mk (Initial δ → Bool) = 2^δ := by
  rw [Cardinal.mk_arrow,Cardinal.mk_bool,Initial,Cardinal.mk_ord_toType]
  simp only [Cardinal.lift_id]

theorem binary_rect_equality {X Y : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (p : X → Initial δ → Bool) (q : Y → Initial δ → Bool) (U : Set X) :
    RectGenerated δ X Y {z | z.1 ∈ U ∧ p z.1=q z.2} := by
  let B (i : Initial δ) : Set (X×Y) := {z | p z.1 i ≠ q z.2 i}
  have hb (i : Initial δ) : RectGenerated δ X Y (B i) := by
    have e : B i =
        ({x | p x i = true} ×ˢ {y | q y i = false}) ∪ ({x | p x i = false} ×ˢ {y | q y i = true}) := by
      ext z
      cases hp : p z.1 i <;> cases hq : q z.2 i <;> simp [B,Set.mem_prod,hp,hq]
    rw [e]
    exact generated_double_union δ hδ _ (rect_basic δ _ _) (rect_basic δ _ _)
  let C := RectFamily X Y
  have hc := (generated_is_closed δ C).2.2.2 (Initial δ) (Cardinal.mk_ord_toType δ).le B hb
  have hd := (generated_is_closed δ C).2.2.1 _ hc
  have e : (U ×ˢ (Set.univ : Set Y)) ∩ (⋃ i, B i)ᶜ = {z | z.1 ∈ U ∧ p z.1=q z.2} := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_prod,Set.mem_univ,and_true,Set.mem_compl_iff,Set.mem_iUnion,
      B,Set.mem_ofPred_eq,not_exists,not_not]
    exact and_congr_right (fun _ => ⟨fun h => funext h,fun h i => congrFun h i⟩)
  exact e ▸ generated_inter δ hδ C (rect_basic δ _ _) hd

theorem functional_relation_rect {X Y : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (hy : Cardinal.mk Y ≤ 2^δ) (S : Set (X×Y))
    (hF : ∀ x y z, (x,y)∈S → (x,z)∈S → y=z) : RectGenerated δ X Y S := by
  obtain ⟨e⟩ := (Cardinal.le_def Y (Initial δ → Bool)).mp (by rwa [bit_word_card])
  let U : Set X := {x | ∃ y, (x,y)∈S}
  let p (x : X) : Initial δ → Bool := if h : x∈U then e h.choose else fun _ => false
  have he : {z : X×Y | z.1∈U ∧ p z.1=e z.2} = S := by
    ext z
    constructor
    · rintro ⟨h,he⟩
      have h' : e h.choose = e z.2 := by simpa only [p,dite_eq_left h] using he
      have hg : (z.1,h.choose) ∈ S := h.choose_spec
      rw [e.injective h'] at hg
      have zz : (z.1,z.2)=z := Prod.eta z
      rwa [zz] at hg
    · intro hz
      have h : z.1 ∈ U := ⟨z.2,hz⟩
      refine ⟨h,?_⟩
      simp only [p,dite_eq_left h]
      exact congrArg e (hF _ _ _ h.choose_spec hz)
  exact he ▸ binary_rect_equality hδ p e U

theorem thin_rows_rect {X Y : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (hy : Cardinal.mk Y ≤ 2^δ) (S : Set (X×Y))
    (hS : ∀ x, Cardinal.mk (sectionAt S x) ≤ δ) : RectGenerated δ X Y S := by
  have he (x : X) : Nonempty (sectionAt S x ↪ Initial δ) := (Cardinal.le_def _ _).mp
    ((hS x).trans_eq (Cardinal.mk_ord_toType δ).symm)
  let loc (x : X) := (he x).some
  let R (i : Initial δ) : Set (X×Y) :=
    {z | ∃ h : z∈S, loc z.1 ⟨z.2,h⟩=i}
  have hR (i : Initial δ) : RectGenerated δ X Y (R i) := by
    apply functional_relation_rect hδ hy
    intro x y z hy hz
    obtain ⟨hy,hi⟩ := hy
    obtain ⟨hz,hj⟩ := hz
    exact congrArg Subtype.val ((loc x).injective (hi.trans hj.symm))
  have e : (⋃ i, R i) = S := by
    ext z
    simp only [R,Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨fun ⟨_,hz,_⟩ => hz,fun h => ⟨loc z.1 ⟨z.2,h⟩,h,rfl⟩⟩
  exact e ▸ (generated_is_closed δ _).2.2.2 (Initial δ) (Cardinal.mk_ord_toType δ).le R hR

theorem tiny_square_rank {Y : Type} {δ : Cardinal.{0}} (h : Cardinal.mk Y ≤ δ) (S : Set (Y×Y)) :
    RankedSet δ (RectFamily Y Y) (⨆ _ : Y, Order.succ (0:Ordinal.{0})) S := by
  have he : (⋃ y : Y, ({y} : Set Y) ×ˢ sectionAt S y) = S := by
    ext z
    simp only [Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff,sectionAt,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y,e,h⟩
      rw [← e] at h
      exact h
    · exact fun h => ⟨z.1,rfl,h⟩
  rw [← he]
  exact RankedSet.iUnion h (fun y => .basic ⟨{y},Set.mem_univ _,sectionAt S y,Set.mem_univ _,rfl⟩)

def strictLower {Y : Type} [LT Y] (S : Set (Y×Y)) : Set (Y×Y) :=
  {z | z.2 < z.1 ∧ z∈S}

theorem square_from_lower {Y : Type} [LinearOrder Y] {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (hy : Cardinal.mk Y ≤ 2^δ) (h : ∀ S : Set (Y×Y), RectGenerated δ Y Y (strictLower S))
    (S : Set (Y×Y)) : RectGenerated δ Y Y S := by
  let D : Set (Y×Y) := {z | z.1=z.2 ∧ z∈S}
  have hd : RectGenerated δ Y Y D :=
    functional_relation_rect hδ hy D (fun _ _ _ hy hz => hy.1.symm.trans hz.1)
  have hu0 := h (Prod.swap ⁻¹' S)
  have hu : RectGenerated δ Y Y (Prod.swap ⁻¹' strictLower (Prod.swap ⁻¹' S)) :=
    ⟨hu0.choose,hu0.choose_spec.rect_swap⟩
  have e : strictLower S ∪ (Prod.swap ⁻¹' strictLower (Prod.swap ⁻¹' S) ∪ D) = S := by
    ext z
    constructor
    · rintro (h|h|h)
      · exact h.2
      · exact h.2
      · exact h.2
    · intro hs
      rcases lt_trichotomy z.2 z.1 with h|h|h
      · exact Or.inl ⟨h,hs⟩
      · exact Or.inr (Or.inr ⟨h.symm,hs⟩)
      · exact Or.inr (Or.inl ⟨h,hs⟩)
  exact e ▸ generated_double_union δ hδ _ (h S) (generated_double_union δ hδ _ hu hd)

theorem small_square_rect {δ τ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (hτ : τ ≤ Order.succ δ) (hpow : τ ≤ 2^δ) (S : Set (Initial τ×Initial τ)) :
    RectGenerated δ (Initial τ) (Initial τ) S := by
  have hy : Cardinal.mk (Initial τ) ≤ 2^δ := (Cardinal.mk_ord_toType τ).trans_le hpow
  apply square_from_lower hδ hy _ S
  intro R
  apply thin_rows_rect hδ hy
  intro x
  apply Order.lt_succ_iff.mp
  apply lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (t := Set.Iio x) (fun _ hy => hy.1))
  have hk := Cardinal.mk_Iio_lt x (by simp only [Initial,Cardinal.mk_ord_toType,Ordinal.type_toType])
  exact ((show Cardinal.mk (Set.Iio x) < τ by simpa only [Initial,Cardinal.mk_ord_toType] using hk)).trans_le hτ

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.small_square_rect
