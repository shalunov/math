module
public import WideRankPositiveExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal Order
noncomputable section

theorem uniform_for_full_square (Y : Type) (δ : Cardinal.{0}) (hδ : ℵ₀ ≤ δ)
    (h : ∀ S : Set (Y×Y), RectGenerated δ Y Y S) :
    ∃ a < (Order.succ δ).ord,
      ∀ S : Set (Y×Y), ∃ r ≤ a, RankedSet δ (RectFamily Y Y) r S := by
  by_cases hs : Cardinal.mk Y ≤ δ
  · let a : Ordinal.{0} := ⨆ _ : Y, Order.succ (0:Ordinal.{0})
    exact ⟨a,(tiny_square_rank hs (∅ : Set (Y×Y))).lt_succ hδ,
      fun S => ⟨a,le_rfl,tiny_square_rank hs S⟩⟩
  · by_contra hn
    let I := Initial (Order.succ δ)
    let dec (i : I) : Set.Iio (Order.succ δ).ord := Ordinal.ToType.mk.symm i
    have bad (i : I) : ∃ S : Set (Y×Y), ¬∃ r ≤ (dec i).val, RankedSet δ (RectFamily Y Y) r S :=
      not_forall.mp (fun hU => hn ⟨(dec i).val,(dec i).property,hU⟩)
    choose R hR using bad
    have hb : Cardinal.mk I ≤ Cardinal.mk Y :=
      (Cardinal.mk_ord_toType (Order.succ δ)).trans_le (Order.succ_le_of_lt (lt_of_not_ge hs))
    have hY : ℵ₀ ≤ Cardinal.mk Y := hδ.trans (lt_of_not_ge hs).le
    have hProd : Cardinal.mk (I×Y) ≤ Cardinal.mk Y := by
      rw [Cardinal.mk_prod]
      simp only [Cardinal.lift_id]
      exact (mul_le_mul' hb le_rfl).trans_eq (Cardinal.mul_eq_self hY)
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hProd
    let S : Set (Y×Y) := {z | ∃ (i : I) (x : Y), (x,z.2)∈R i ∧ e (i,x)=z.1}
    obtain ⟨r,hr⟩ := h S
    let i : I := Ordinal.ToType.mk ⟨r,hr.lt_succ hδ⟩
    have hEq : (fun z : Y×Y => (e (i,z.1),z.2)) ⁻¹' S = R i := by
      ext z
      constructor
      · rintro ⟨j,x,hx,he⟩
        have ej : j=i := congrArg Prod.fst (e.injective he)
        have ex : x=z.1 := congrArg Prod.snd (e.injective he)
        rw [ej,ex] at hx
        exact hx
      · exact fun h => ⟨i,z.1,h,rfl⟩
    have hPre := hr.rect_pullback (fun x => e (i,x)) id
    change RankedSet δ (RectFamily Y Y) r ((fun z : Y×Y => (e (i,z.1),z.2)) ⁻¹' S) at hPre
    rw [hEq] at hPre
    have hi : (dec i).val = r := by simp [i,dec]
    exact hR i ⟨r,hi.ge,hPre⟩

/-- Printed Theorem 16.1.1 (uni:mbb:uniform), local rank uniformization.
    The only excluded top-cardinal combination follows the actual text. -/
theorem local_rank_uniformization (X : Type) (δ : Cardinal.{0}) (hδ : ℵ₀ ≤ δ)
    (hpow : Cardinal.mk X ≤ 2^δ) (hQ : SmallPresentation δ X)
    (Y : Set X) (_hY : ℵ₀ ≤ Cardinal.mk Y)
    (hScope : Cardinal.mk Y < Cardinal.mk X ∨
      (Cardinal.mk Y).ord.cof ≠ Order.succ δ ∨ Cardinal.mk Y = Order.succ δ) :
    ∃ a < (Order.succ δ).ord,
      ∀ S : Set (Y×Y), ∃ r ≤ a, RankedSet δ (RectFamily Y Y) r S := by
  exact uniform_for_full_square Y δ hδ
    (positive_square X Y δ hδ hpow hQ (Cardinal.mk_set_le Y) hScope)

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.local_rank_uniformization
