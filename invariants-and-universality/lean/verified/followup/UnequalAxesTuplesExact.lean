module
public import UnequalAxesFoundationsExact

@[expose] public section
universe u

namespace InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal
noncomputable section

abbrev Tuple {I : Type u} (X : I → Type u) := (i : I) → X i

def projections {I : Type u} (X : I → Type u) (i : I) (x : Tuple X) : X i := x i

theorem coordinate_projections_separate {I : Type u} (X : I → Type u) :
    JointlySeparate (projections X) := by
  intro x y h
  exact h

theorem coordinate_used_values_bound {I : Type u} {X : I → Type u} {k : Cardinal.{u}}
    (h : ∀ i, #(X i) ≤ k) : UsedProjectionsAtMost (projections X) k :=
  fun i => (Cardinal.mk_subtype_le _).trans (h i)

abbrev Other {I : Type u} (last : I) := {i : I // i ≠ last}
abbrev RowTuple {I : Type u} (X : I → Type u) (last : I) :=
  (i : Other last) → X i.val

def rowPart {I : Type u} {X : I → Type u} (last : I) (x : Tuple X) : RowTuple X last :=
  fun i => x i.val

def joinTuple {I : Type u} {X : I → Type u} (last : I) (r : RowTuple X last)
    (y : X last) : Tuple X := by
  classical
  exact fun i => if h : i = last then h.symm ▸ y else r ⟨i, h⟩

@[simp] theorem joinTuple_at_last {I : Type u} {X : I → Type u} (last : I)
    (r : RowTuple X last) (y : X last) : joinTuple last r y last = y := by
  simp [joinTuple]

@[simp] theorem joinTuple_at_other {I : Type u} {X : I → Type u} (last : I)
    (r : RowTuple X last) (y : X last) (i : Other last) :
    joinTuple last r y i.val = r i := by
  simp [joinTuple, i.property]

@[simp] theorem joinTuple_rowPart {I : Type u} {X : I → Type u} (last : I) (x : Tuple X) :
    joinTuple last (rowPart last x) (x last) = x := by
  funext i
  by_cases h : i = last
  · subst i
    simp
  · exact joinTuple_at_other last (rowPart last x) (x last) ⟨i, h⟩

@[simp] theorem rowPart_joinTuple {I : Type u} {X : I → Type u} (last : I)
    (r : RowTuple X last) (y : X last) : rowPart last (joinTuple last r y) = r := by
  funext i
  exact joinTuple_at_other last r y i

def tupleWithOther {I : Type u} {X : I → Type u} (a : I) (x : X a)
    (other : ∀ i, X i) : Tuple X := by
  classical
  exact Function.update other a x

theorem tupleWithOther_inj {I : Type u} {X : I → Type u} (a : I) (other : ∀ i, X i) :
    Function.Injective (fun x => tupleWithOther a x other) := by
  classical
  exact Function.update_injective other a

theorem row_tuple_exact_card {I : Type u} [Finite I] {X : I → Type u}
    (last a : I) (hna : a ≠ last) (hX : ∀ i, Nonempty (X i))
    (ha : ℵ₀ ≤ #(X a)) (hbig : ∀ i : Other last, #(X i.val) ≤ #(X a)) :
    #(RowTuple X last) = #(X a) := by
  apply le_antisymm (finite_product_bound ha hbig)
  let other (i : Other last) : X i.val := (hX i.val).some
  let f (x : X a) : RowTuple X last := tupleWithOther (⟨a, hna⟩ : Other last) x other
  exact Cardinal.mk_le_of_injective (f := f) (tupleWithOther_inj (⟨a, hna⟩ : Other last) other)

theorem small_sections_card_le {k : Cardinal.{u}} (hk : k.IsSingular) (hS : k.IsStrongLimit)
    {A : Type u} (hA : #A < k.ord.cof) : #(A → Label k) ≤ k := by
  obtain ⟨s⟩ := exists_labelScale k
  have hCover (f : A → Label k) : ∃ j : Rank k, ∀ x, f x ≤ s.bound j := by
    obtain ⟨b, hb⟩ := small_family_bounded_in_ordinal hA f
    obtain ⟨j, hj⟩ := s.covering b
    exact ⟨j, fun x => (hb x).trans hj⟩
  let e (f : A → Label k) : Σ j : Rank k, A → Stage s j :=
    ⟨(hCover f).choose, fun x => ⟨f x, (hCover f).choose_spec x⟩⟩
  have he : Function.Injective e := fun f g h => by
    apply congrArg (fun p : Σ j : Rank k, A → Stage s j => fun x => (p.2 x).val) h
  have hsize (j : Rank k) : #(A → Stage s j) ≤ k := by
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id]
    exact (small_power_of_strongLimit hS (stage_card_lt hk.aleph0_le s j)
      (hA.trans hk.cof_ord_lt)).le
  apply (Cardinal.mk_le_of_injective he).trans
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
  exact (mul_le_mul' ((rank_card k).trans_le hk.cof_ord_lt.le) (ciSup_le' hsize)).trans_eq
    (Cardinal.mul_eq_self hk.aleph0_le)

theorem code_family_card_le {I : Type u} [Finite I] {X : I → Type u} {k : Cardinal.{u}}
    (hk : ℵ₀ ≤ k) (hx : ∀ i, #(X i) ≤ k) : #(Σ i, X i) ≤ k := by
  have hI := (Cardinal.lt_aleph0_iff_finite.mpr (inferInstance : Finite I)).le.trans hk
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' hI (ciSup_le' hx)).trans_eq (Cardinal.mul_eq_self hk))

theorem exact_one_of_universal {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    {I E : Type u} {X : I → Type u} {pi : (i : I) → E → X i}
    (F : (I → Label k) → Label k) (h : ∀ A, Reads pi F A) :
    ExactDecoderNumber (k := k) pi 1 := by
  let _ : Nonempty (Label k) := Cardinal.mk_ne_zero_iff.mp
    (by rw [label_card]; exact (aleph0_pos.trans_le hk).ne')
  refine ⟨⟨ULift.{u} Unit, fun _ => F, by simp, fun A => ⟨ULift.up (), h A⟩⟩, ?_⟩
  intro J F' hF
  have hJ : Nonempty J := ⟨(hF (fun _ => Classical.choice ‹Nonempty (Label k)›)).choose⟩
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hJ)

end
end InvariantsUniversality.UnequalAxes

#print axioms InvariantsUniversality.UnequalAxes.small_sections_card_le
#print axioms InvariantsUniversality.UnequalAxes.row_tuple_exact_card
