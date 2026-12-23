module
public import WideRankInteriorExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal Order
noncomputable section

def PositiveScope (δ τ k : Cardinal.{0}) : Prop :=
  τ < k ∨ τ.ord.cof ≠ Order.succ δ ∨ τ = Order.succ δ

theorem normalized_positive (X : Type) (δ : Cardinal.{0}) (hδ : ℵ₀ ≤ δ)
    (hpow : Cardinal.mk X ≤ 2^δ) (hQ : SmallPresentation δ X)
    (τ : Cardinal.{0}) (hτ : τ ≤ Cardinal.mk X) (hsc : PositiveScope δ τ (Cardinal.mk X))
    (S : Set (Initial τ × Initial τ)) : RectGenerated δ (Initial τ) (Initial τ) S := by
  induction τ using (wellFounded_lt : WellFounded ((· < ·) : Cardinal.{0} → Cardinal.{0} → Prop)).induction
      with
  | h τ ih =>
    by_cases hs : τ ≤ Order.succ δ
    · exact small_square_rect hδ hs (hτ.trans hpow) S
    have he : Order.succ δ < τ := lt_of_not_ge hs
    have hδτ : δ ≤ τ := (Order.le_succ δ).trans he.le
    by_cases hc : τ.ord.cof = Order.succ δ
    · have hx : τ < Cardinal.mk X := by
        rcases hsc with hlt|hn|e
        · exact hlt
        · exact (hn hc).elim
        · exact (he.ne e.symm).elim
      exact equal_cof_interior hδ he hc X hx hQ S
    · have cut (R : Set (Initial τ × Initial τ)) (i : Initial τ) :
          RectGenerated δ (Initial τ) (Initial τ) (squareCut i R) := by
        apply cut_extends hδ
        intro T
        let c := Cardinal.mk (Set.Iio i)
        have hct : c < τ := initial_segment_lt i
        obtain ⟨e⟩ := (Cardinal.eq).mp (show Cardinal.mk (Set.Iio i) = Cardinal.mk (Initial c) from
          (Cardinal.mk_ord_toType c).symm)
        let T' : Set (Initial c×Initial c) := (fun q => (e.symm q.1,e.symm q.2)) ⁻¹' T
        have hT' := ih c hct (hct.le.trans hτ) (Or.inl (hct.trans_le hτ)) T'
        have hh := hT'.pullback e e
        have ee : (fun z : Set.Iio i × Set.Iio i => (e z.1,e z.2)) ⁻¹' T' = T := by
          ext z
          simp [T',Equiv.symm_apply_apply]
        rwa [ee] at hh
      by_cases hlo : τ.ord.cof ≤ δ
      · exact cof_small_square (hδ.trans hδτ) hlo S (cut S)
      · have hhi := (Order.succ_le_of_lt (lt_of_not_ge hlo)).lt_of_ne (Ne.symm hc)
        obtain ⟨e⟩ := (Cardinal.le_def (Initial τ) X).mp ((Cardinal.mk_ord_toType τ).trans_le hτ)
        exact cof_large_square hδ hδτ (hτ.trans hpow) hhi (hQ.inherit e) cut S

theorem positive_square (X Y : Type) (δ : Cardinal.{0}) (hδ : ℵ₀ ≤ δ)
    (hpow : Cardinal.mk X ≤ 2^δ) (hQ : SmallPresentation δ X)
    (hYX : Cardinal.mk Y ≤ Cardinal.mk X) (hsc : PositiveScope δ (Cardinal.mk Y) (Cardinal.mk X))
    (S : Set (Y×Y)) : RectGenerated δ Y Y S := by
  let τ := Cardinal.mk Y
  obtain ⟨e⟩ := (Cardinal.eq).mp (show Cardinal.mk Y = Cardinal.mk (Initial τ) from
    (Cardinal.mk_ord_toType τ).symm)
  let S' : Set (Initial τ×Initial τ) := (fun z => (e.symm z.1,e.symm z.2)) ⁻¹' S
  have h := (normalized_positive X δ hδ hpow hQ τ hYX hsc S').pullback e e
  have he : (fun z : Y×Y => (e z.1,e z.2)) ⁻¹' S' = S := by
    ext z
    simp [S',Equiv.symm_apply_apply]
  rwa [he] at h

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.positive_square
