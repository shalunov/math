module
public import WideRankRowSetupExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

/-- Bounded ranks over one small dictionary can be assembled into the rectangular field. -/
theorem bounded_rows_generate {X Y : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (D : Set (Set Y)) (hD : Cardinal.mk D ≤ δ) (α : Ordinal.{0})
    (hα : α < (Order.succ δ).ord) (U : Set X) (f : X → Set Y)
    (hf : ∀ x ∈ U, ∃ r ≤ α, RankedSet δ D r (f x)) :
    RectGenerated δ X Y (rowsOn U f) := by
  induction α using Ordinal.lt_wf.induction generalizing U f with
  | ind α ih =>
    let C := RectFamily X Y
    let dg := (generated_is_closed δ C).2.2.2
    let dc := (generated_is_closed δ C).2.2.1
    let bIndex (o : α.ToType) : Ordinal.{0} := (Ordinal.ToType.mk.symm o).val
    have bLt (o : α.ToType) : bIndex o < α := (Ordinal.ToType.mk.symm o).property
    have bCard : Cardinal.mk α.ToType ≤ δ := by rw [Cardinal.mk_toType,Cardinal.card_le_iff]; exact hα
    have bGet {b : Ordinal.{0}} (hb : b < α) :
        bIndex (Ordinal.ToType.mk ⟨b,hb⟩) = b := by simp [bIndex]
    let T0 (V : D) : Set (X×Y) := {x | x ∈ U ∧ f x = V.val} ×ˢ V.val
    have H0 : RectGenerated δ X Y (⋃ V, T0 V) := dg D hD T0 (fun V => rect_basic δ _ _)
    let U1 (o : α.ToType) : Set X := {x | x ∈ U ∧ RankedSet δ D (bIndex o) (f x)ᶜ}
    let T1 (o : α.ToType) : Set (X×Y) := rowsOn (U1 o) f
    have H1' (o : α.ToType) : RectGenerated δ X Y (T1 o) := by
      have he : T1 o = ((U1 o) ×ˢ (Set.univ : Set Y)) ∩ (rowsOn (U1 o) (fun x => (f x)ᶜ))ᶜ := by
        ext z
        simp [T1,rowsOn,Set.mem_prod]
        tauto
      rw [he]
      apply generated_inter δ hδ C (rect_basic δ _ _)
      exact dc _ (ih (bIndex o) (bLt o) ((bLt o).trans hα) _ _ (fun x hx => ⟨_,le_rfl,hx.2⟩))
    have H1 : RectGenerated δ X Y (⋃ o, T1 o) := dg α.ToType bCard T1 H1'
    let ok (x : X) (F : Initial δ → Set Y) :=
      (∀ k, ∃ b < α, RankedSet δ D b (F k)) ∧ (⋃ k, F k) = f x
    let U2 : Set X := {x | x ∈ U ∧ ∃ F, ok x F}
    let word (x : X) (k : Initial δ) : Set Y :=
      if h : ∃ F, ok x F then h.choose k else ∅
    have word_ok (x : X) (hx : x ∈ U2) : ok x (word x) := by
      have h : ∃ F, ok x F := hx.2
      have e : word x = h.choose := by funext k; simp only [word,dite_eq_left h]
      rw [e]
      exact h.choose_spec
    let U20 (k : Initial δ) (o : α.ToType) : Set X :=
      {x | x ∈ U2 ∧ RankedSet δ D (bIndex o) (word x k)}
    let T2 (k : Initial δ) (o : α.ToType) : Set (X×Y) := rowsOn (U20 k o) (fun x => word x k)
    have H2' (k : Initial δ) (o : α.ToType) : RectGenerated δ X Y (T2 k o) :=
      ih (bIndex o) (bLt o) ((bLt o).trans hα) _ _ (fun x hx => ⟨_,le_rfl,hx.2⟩)
    have H2 : RectGenerated δ X Y (⋃ k, ⋃ o, T2 k o) :=
      dg (Initial δ) (Cardinal.mk_ord_toType δ).le _ (fun k => dg α.ToType bCard _ (H2' k))
    have HG := generated_double_union δ hδ C H0 (generated_double_union δ hδ C H1 H2)
    have hEq : (⋃ V, T0 V) ∪ ((⋃ o, T1 o) ∪ (⋃ k, ⋃ o, T2 k o)) = rowsOn U f := by
      ext z
      simp only [Set.mem_union,Set.mem_iUnion]
      constructor
      · rintro (⟨V,hV⟩ | ⟨o,ho⟩ | ⟨k,o,ho⟩)
        · have hV' : (z.1 ∈ U ∧ f z.1 = V.val) ∧ z.2 ∈ V.val := hV
          exact ⟨hV'.1.1,hV'.1.2.symm ▸ hV'.2⟩
        · have ho' : z.1 ∈ U1 o ∧ z.2 ∈ f z.1 := ho
          exact ⟨ho'.1.1,ho'.2⟩
        · have ho' : z.1 ∈ U20 k o ∧ z.2 ∈ word z.1 k := ho
          have hu : z.1 ∈ U2 := ho'.1.1
          have hw := Set.mem_iUnion.mpr ⟨k,ho'.2⟩
          rw [(word_ok z.1 hu).2] at hw
          exact ⟨hu.1,hw⟩
      · rintro ⟨hu,hz⟩
        obtain ⟨r,hr,hh⟩ := hf z.1 hu
        rcases ranked_top_cases hh hr with hb|he|⟨β,hβ,hR⟩|⟨F,hF,eF⟩
        · exact Or.inl ⟨⟨f z.1,hb⟩,⟨⟨hu,rfl⟩,hz⟩⟩
        · rw [he] at hz
          exact (Set.notMem_empty _ hz).elim
        · let o : α.ToType := Ordinal.ToType.mk ⟨β,hβ⟩
          have hb' : RankedSet δ D (bIndex o) (f z.1)ᶜ := by rw [bGet hβ]; exact hR
          exact Or.inr (Or.inl ⟨o,⟨⟨hu,hb'⟩,hz⟩⟩)
        · have hU2 : z.1 ∈ U2 := ⟨hu,F,hF,eF⟩
          have hw : z.2 ∈ ⋃ k, word z.1 k := ((word_ok z.1 hU2).2).symm ▸ hz
          obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
          obtain ⟨β,hβ,hb⟩ := (word_ok z.1 hU2).1 k
          let o : α.ToType := Ordinal.ToType.mk ⟨β,hβ⟩
          have hb' : RankedSet δ D (bIndex o) (word z.1 k) := by rw [bGet hβ]; exact hb
          exact Or.inr (Or.inr ⟨k,o,⟨⟨hU2,hb'⟩,hk⟩⟩)
    exact hEq ▸ HG

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.bounded_rows_generate
