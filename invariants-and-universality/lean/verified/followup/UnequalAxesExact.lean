module
public import UnequalAxesSmallUpperExact
public import UnequalAxesTruncatedUpperExact
public import UnequalAxesObstructionExact

@[expose] public section
universe u

namespace InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal

def FavorableAxes (mu a b : Cardinal.{u}) : Prop :=
  a < mu ∨ a = mu ∧ b < boundingNumber mu

noncomputable def axisCoverNumber (k a b : Cardinal.{u}) : Cardinal.{u} := by
  classical
  exact if FavorableAxes k.ord.cof a b then 1 else 2 ^ k

/-- The same result with the final and penultimate axes distinguished
in an arbitrary finite index type. -/
theorem unequal_axes_marked {k : Cardinal.{u}} (hk : k.IsSingular) (hS : k.IsStrongLimit)
    {I : Type u} [Finite I] {X : I → Type u} (last a : I) (hna : a ≠ last)
    (hInf : ∀ i, ℵ₀ ≤ #(X i)) (hLast : ∀ i, #(X i) ≤ #(X last))
    (hRows : ∀ i : Other last, #(X i.val) ≤ #(X a)) (hTop : #(X last) ≤ k) :
    ExactDecoderNumber (k := k) (projections X) (axisCoverNumber k (#(X a)) (#(X last))) := by
  classical
  let _ : Nonempty I := ⟨last⟩
  let _ : Nonempty (Other last) := ⟨⟨a, hna⟩⟩
  have hN (i : I) : Nonempty (X i) :=
    Cardinal.mk_ne_zero_iff.mp ((aleph0_pos.trans_le (hInf i)).ne')
  have hSize (i : I) : #(X i) ≤ k := (hLast i).trans hTop
  have rowCard := row_tuple_exact_card last a hna hN (hInf a) hRows
  by_cases h : FavorableAxes k.ord.cof (#(X a)) (#(X last))
  · simp only [axisCoverNumber, h, ite_true]
    rcases h with h | ⟨ha, hb⟩
    · exact universal_if_small_rows hk hS last hN hSize (rowCard.trans_lt h)
    · have hX' (i : Other last) : #(X i.val) ≤ k.ord.cof := (hRows i).trans (le_of_eq ha)
      have hSmallLast : #(X last) < k :=
        (hb.trans_le (boundingNumber_le_two_power (cof_infinite hk))).trans
          (hS.isStrongPrelimit hk.cof_ord_lt)
      have hSmall := (finite_product_bound (hInf last) hLast).trans_lt hSmallLast
      exact universal_from_small_input_projection_bounds hk hS hN hSize hSmall
        (middle_axes_all_projection_bounded hk last (rowCard.trans ha) hX' hb)
  · simp only [axisCoverNumber, h, ite_false]
    have ha : k.ord.cof ≤ #(X a) := le_of_not_gt (fun ha => h (Or.inl ha))
    have w : ∃ w₂ : X a → X last → Rank k, TwoAxesUnbounded (k := k) w₂ := by
      rcases ha.eq_or_lt with he | hg
      · exact two_axes_mu_and_large_unbounded hk he.symm
          (le_of_not_gt (fun hlast => h (Or.inr ⟨he.symm, hlast⟩)))
      · exact two_axes_both_above_mu_unbounded hk hg (hg.trans_le (hLast a))
    obtain ⟨w₂, hw₂⟩ := w
    exact missing_colors_exact_at_strong_limit hk hS (coordinate_projections_separate X)
      (coordinate_used_values_bound hSize) (lift_two_axes_obstruction hk hna hN hw₂)
      (finite_product_bound hk.aleph0_le hSize)

/-- The literal finite ordered-axis theorem with arity n+2.
ULift puts the standard finite index type into the cardinal universe. -/
theorem unequal_axes {k : Cardinal.{u}} (hk : k.IsSingular) (hS : k.IsStrongLimit)
    (n : ℕ) (lambda : Fin (n + 2) → Cardinal.{u}) (hmono : Monotone lambda)
    (hInf : ∀ i, ℵ₀ ≤ lambda i) (hTop : lambda (Fin.last (n + 1)) ≤ k) :
    ExactDecoderNumber (k := k)
      (projections (fun i : ULift.{u} (Fin (n + 2)) => Label (lambda i.down)))
      (axisCoverNumber k (lambda (Fin.last n).castSucc) (lambda (Fin.last (n + 1)))) := by
  let I := ULift.{u} (Fin (n + 2))
  let X (i : I) := Label (lambda i.down)
  let b : I := ⟨Fin.last (n + 1)⟩
  let a : I := ⟨(Fin.last n).castSucc⟩
  have ne : a ≠ b := fun h =>
    (Fin.castSucc_lt_last (Fin.last n)).ne (congrArg ULift.down h)
  have hI (i : I) : ℵ₀ ≤ #(X i) := by
    change ℵ₀ ≤ #(Label (lambda i.down))
    rw [label_card]
    exact hInf i.down
  have hL (i : I) : #(X i) ≤ #(X b) := by
    change #(Label (lambda i.down)) ≤ #(Label (lambda (Fin.last (n + 1))))
    rw [label_card, label_card]
    exact hmono (Fin.le_last _)
  have hR (i : Other b) : #(X i.val) ≤ #(X a) := by
    change #(Label (lambda i.val.down)) ≤ #(Label (lambda (Fin.last n).castSucc))
    rw [label_card, label_card]
    apply hmono
    have hi : i.val.down ≠ Fin.last (n + 1) := fun h =>
      i.property (ULift.ext h)
    have hh := Fin.lt_last_iff_ne_last.mpr hi
    apply Fin.le_iff_val_le_val.mpr
    change i.val.down.val ≤ n
    have hv : i.val.down.val < n + 1 := hh
    omega
  have hB : #(X b) ≤ k := by
    change #(Label (lambda (Fin.last (n + 1)))) ≤ k
    rw [label_card]
    exact hTop
  have H := unequal_axes_marked hk hS b a ne hI hL hR hB
  have ha : #(X a) = lambda (Fin.last n).castSucc := label_card _
  have hb : #(X b) = lambda (Fin.last (n + 1)) := label_card _
  rwa [ha, hb] at H

end InvariantsUniversality.UnequalAxes

#print axioms InvariantsUniversality.UnequalAxes.unequal_axes
