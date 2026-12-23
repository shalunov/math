module
public import WideRankTriangleExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal Order
noncomputable section

theorem initial_segment_lt {τ : Cardinal.{0}} (i : Initial τ) :
    Cardinal.mk (Set.Iio i) < τ := by
  have hk := Cardinal.mk_Iio_lt i (by simp only [Initial,Cardinal.mk_ord_toType,Ordinal.type_toType])
  simpa only [Initial,Cardinal.mk_ord_toType] using hk

def squareCut {Y : Type} [LT Y] (i : Y) (S : Set (Y×Y)) : Set (Y×Y) :=
  {z | z.1 < i ∧ z.2 < i ∧ z∈S}

theorem cut_extends {Y : Type} [Preorder Y] {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (i : Y) (S : Set (Y×Y))
    (h : ∀ R : Set (Set.Iio i × Set.Iio i), RectGenerated δ (Set.Iio i) (Set.Iio i) R) :
    RectGenerated δ Y Y (squareCut i S) := by
  let E : Set.Iio i ↪ Y := ⟨Subtype.val,Subtype.val_injective⟩
  let R : Set (Set.Iio i × Set.Iio i) := {z | (z.1.val,z.2.val)∈S}
  have e : (fun z : Set.Iio i × Set.Iio i => (E z.1,E z.2)) '' R = squareCut i S := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,h,eq⟩
      have hz : (x.val,y.val) = z := eq
      rw [← hz]
      exact ⟨x.property,y.property,h⟩
    · intro h
      exact ⟨(⟨z.1,h.1⟩,⟨z.2,h.2.1⟩),h.2.2,rfl⟩
  exact e ▸ (h R).pushforward hδ E E

theorem cof_small_square {δ τ : Cardinal.{0}} (hτ : ℵ₀ ≤ τ)
    (hc : τ.ord.cof ≤ δ) (S : Set (Initial τ×Initial τ))
    (hs : ∀ i, RectGenerated δ (Initial τ) (Initial τ) (squareCut i S)) :
    RectGenerated δ (Initial τ) (Initial τ) S := by
  let : NoMaxOrder (Initial τ) := Cardinal.noMaxOrder hτ
  obtain ⟨Q,hQ,hQc⟩ := Order.exists_cof_eq (α:=Initial τ)
  have hCard : Cardinal.mk Q ≤ δ := (hQc.trans (Ordinal.cof_toType τ.ord)).trans_le hc
  have hh : (⋃ i : Q, squareCut i.val S) = S := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · exact fun ⟨i,hi⟩ => hi.2.2
    · intro hz
      obtain ⟨j,hj⟩ := exists_gt (max z.1 z.2)
      obtain ⟨i,hi,hji⟩ := hQ j
      exact ⟨⟨i,hi⟩,(le_max_left _ _).trans_lt (hj.trans_le hji),
        (le_max_right _ _).trans_lt (hj.trans_le hji),hz⟩
  exact hh ▸ (generated_is_closed δ _).2.2.2 Q hCard _ (fun i => hs i.val)

theorem const_rank_cofinal {δ τ : Cardinal.{0}} (hτ : ℵ₀ ≤ τ)
    (hc : Order.succ δ < τ.ord.cof) (r : Initial τ → Ordinal.{0})
    (hr : ∀ i, r i < (Order.succ δ).ord) :
    ∃ b < (Order.succ δ).ord, ∃ H : Set (Initial τ), IsCofinal H ∧ ∀ i∈H, r i=b := by
  let enc : Set.Iio (Order.succ δ).ord ≃o Initial (Order.succ δ) := Ordinal.ToType.mk
  let f (i : Initial τ) := enc ⟨r i,hr i⟩
  obtain ⟨b,hb⟩ := Cardinal.infinite_pigeonhole f ((Cardinal.mk_ord_toType τ).symm ▸ hτ)
    (by simpa only [Initial,Cardinal.mk_ord_toType] using hc)
  let H := f ⁻¹' {b}
  have hs : IsCofinal H := by
    by_contra h
    obtain ⟨k,hk⟩ := not_isCofinal_iff.mp h
    have hsub : H ⊆ Set.Iio k := fun _ hi => hk _ hi
    have hlt := (Cardinal.mk_le_mk_of_subset hsub).trans_lt (initial_segment_lt k)
    exact hlt.ne (hb.trans (Cardinal.mk_ord_toType τ))
  refine ⟨(enc.symm b).val,(enc.symm b).property,H,hs,fun i hi => ?_⟩
  have hi' : f i=b := hi
  have e := congrArg (fun x => (enc.symm x).val) hi'
  change (enc.symm (enc ⟨r i,hr i⟩)).val = _ at e
  rwa [OrderIso.symm_apply_apply] at e

theorem pooled_cut_ranks {δ τ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) (hδτ : δ ≤ τ)
    (hQ : SmallPresentation δ (Initial τ)) (S : Set (Initial τ×Initial τ))
    (hC : ∀ i, RectGenerated δ (Initial τ) (Initial τ) (squareCut i S)) :
    ∃ D : Set (Set (Initial τ)), Cardinal.mk D ≤ δ ∧
      ∃ r : Initial τ → Ordinal.{0}, (∀ i, r i < (Order.succ δ).ord) ∧
        ∀ i x, ∃ a ≤ r i, RankedSet δ D a (sectionAt (squareCut i S) x) := by
  choose a ha D hD hE using fun i => rectangular_rows hδ (hC i)
  let U := ⋃ i, D i
  have hcap : δ ≤ Cardinal.mk (Initial τ) := hδτ.trans_eq (Cardinal.mk_ord_toType τ).symm
  have hU : Cardinal.mk U ≤ Cardinal.mk (Initial τ) := small_union_card (hδ.trans hcap) le_rfl D
    (fun i => (hD i).trans hcap)
  obtain ⟨D',hD',hF⟩ := hQ U hU
  have hh (i : Initial τ) := uniform_over_small_dictionary hδ (hD i)
    (fun x hx => hF _ (Set.mem_iUnion.mpr ⟨i,hx⟩))
  choose b hb hB using hh
  refine ⟨D',hD',fun i => b i+a i,fun i => below_succ_add hδ (hb i) (ha i),fun i x => ?_⟩
  exact (hE i x).substitute (b i) (hB i)

theorem cof_large_square {δ τ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) (hδτ : δ ≤ τ)
    (hpow : τ ≤ 2^δ) (hc : Order.succ δ < τ.ord.cof)
    (hQ : SmallPresentation δ (Initial τ))
    (hC : ∀ (S : Set (Initial τ×Initial τ)) i, RectGenerated δ (Initial τ) (Initial τ) (squareCut i S))
    (S : Set (Initial τ×Initial τ)) : RectGenerated δ (Initial τ) (Initial τ) S := by
  let : NoMaxOrder (Initial τ) := Cardinal.noMaxOrder (hδ.trans hδτ)
  have hy : Cardinal.mk (Initial τ) ≤ 2^δ := (Cardinal.mk_ord_toType τ).trans_le hpow
  apply square_from_lower hδ hy _ S
  intro R
  let T := strictLower R
  obtain ⟨D,hD,r,hr,hs⟩ := pooled_cut_ranks hδ hδτ hQ T (hC T)
  obtain ⟨a,ha,H,hH,hE⟩ := const_rank_cofinal (hδ.trans hδτ) hc r hr
  have hrow (x : Initial τ) : ∃ b ≤ a, RankedSet δ D b (sectionAt T x) := by
    obtain ⟨j,hj⟩ := exists_gt x
    obtain ⟨i,hi,hji⟩ := hH j
    have hx : x < i := hj.trans_le hji
    have he : sectionAt (squareCut i T) x = sectionAt T x := by
      ext y
      constructor
      · exact fun h => h.2.2
      · exact fun h => ⟨hx,h.1.trans hx,h⟩
    have hh := hs i x
    rwa [he,hE i hi] at hh
  have H := bounded_rows_generate hδ D hD a ha Set.univ (sectionAt T) (fun i _ => hrow i)
  have e : rowsOn Set.univ (sectionAt T) = T := by ext z; simp [rowsOn,sectionAt]
  change RectGenerated δ (Initial τ) (Initial τ) T
  exact e ▸ H

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.cof_small_square
#print axioms InvariantsUniversality.RankPacking.cof_large_square
