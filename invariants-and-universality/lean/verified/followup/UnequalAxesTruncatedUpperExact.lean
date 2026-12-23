module
public import UnequalAxesMiddleBoundExact

@[expose] public section
universe u

namespace InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal
noncomputable section

def sliceReport {k : Cardinal.{u}} (s : LabelScale k) {E : Type u}
    (A : E → Label k) (r : Rank k) (x : E) : Option (Stage s r) := by
  classical
  exact if h : A x ≤ s.bound r then some ⟨A x, h⟩ else none

theorem read_sliceReport_of_member {k : Cardinal.{u}} {s : LabelScale k} {E : Type u}
    {A : E → Label k} {r : Rank k} {x : E} (hx : A x ≤ s.bound r) :
    (sliceReport s A r x).map Subtype.val = some (A x) := by
  classical
  unfold sliceReport
  rw [dite_eq_left hx]
  rfl

theorem read_sliceReport_unique {k : Cardinal.{u}} {s : LabelScale k} {E : Type u}
    {A : E → Label k} {r : Rank k} {x : E} {a : Label k}
    (h : (sliceReport s A r x).map Subtype.val = some a) : a = A x := by
  classical
  by_cases hx : A x ≤ s.bound r
  · exact (Option.some.inj ((read_sliceReport_of_member hx).symm.trans h)).symm
  · unfold sliceReport at h
    rw [dite_eq_right hx] at h
    contradiction

theorem universal_from_small_input_projection_bounds {k : Cardinal.{u}} (hk : k.IsSingular)
    (hS : k.IsStrongLimit) {I : Type u} [Finite I] {X : I → Type u}
    (hNonempty : ∀ i, Nonempty (X i)) (hX : ∀ i, #(X i) ≤ k) (hInput : #(Tuple X) < k)
    (hBound : ∀ w : Tuple X → Rank k, ProjectionBounded (projections X) w) :
    ExactDecoderNumber (k := k) (projections X) 1 := by
  classical
  obtain ⟨s⟩ := exists_labelScale k
  let B := Label k
  let _ : Nonempty B := Cardinal.mk_ne_zero_iff.mp
    (by change #(Label k) ≠ 0; rw [label_card]; exact (aleph0_pos.trans_le hk.aleph0_le).ne')
  let a₀ := Classical.choice ‹Nonempty B›
  let S := Σ j : Rank k, Tuple X → Option (Stage s j)
  let C := (Σ i, X i) × S
  have hRank : #(Rank k) ≤ k := (rank_card k).trans_le hk.cof_ord_lt.le
  have hCell (j : Rank k) : #(Tuple X → Option (Stage s j)) ≤ k := by
    have hOption : #(Option (Stage s j)) < k := by
      rw [Cardinal.mk_option]
      exact Cardinal.add_lt_of_lt hk.aleph0_le (stage_card_lt hk.aleph0_le s j)
        (Cardinal.one_lt_aleph0.trans (aleph0_lt_of_singular hk))
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id]
    exact (small_power_of_strongLimit hS hOption hInput).le
  have hS' : #S ≤ k := by
    rw [show #S = #(Σ j : Rank k, Tuple X → Option (Stage s j)) from rfl, Cardinal.mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans
      ((mul_le_mul' hRank (ciSup_le' hCell)).trans_eq (Cardinal.mul_eq_self hk.aleph0_le))
  have hC : #C ≤ #B := by
    change #((Σ i, X i) × S) ≤ #(Label k)
    rw [Cardinal.mk_prod, label_card]
    simp only [Cardinal.lift_id]
    exact (mul_le_mul' (code_family_card_le hk.aleph0_le hX) hS').trans_eq
      (Cardinal.mul_eq_self hk.aleph0_le)
  let e := ((Cardinal.le_def _ _).mp hC).some
  let F (l : I → B) : B :=
    let d (i : I) : Option C := if hi : ∃ x : C, e x = l i then some hi.choose else none
    let x (i : I) : X i := match d i with
      | none => (hNonempty i).some
      | some c => if hi : c.1.1 = i then hi ▸ c.1.2 else (hNonempty i).some
    if hg : ∃ a : B, ∃ i c, d i = some c ∧ (c.2.2 x).map Subtype.val = some a
    then hg.choose else a₀
  apply exact_one_of_universal hk.aleph0_le F
  intro A
  obtain ⟨h, hh⟩ := hBound (fun x => rankAt s (A x))
  let code (i : I) (x : X i) : C := ⟨⟨i, x⟩, ⟨h i x, sliceReport s A (h i x)⟩⟩
  refine ⟨fun i x => e (code i x), fun x => ?_⟩
  let D (i : I) : Option C :=
    if hi : ∃ c : C, e c = e (code i (x i)) then some hi.choose else none
  have hD (i : I) : D i = some (code i (x i)) := by
    have hi : ∃ c : C, e c = e (code i (x i)) := ⟨_, rfl⟩
    change (if h : ∃ c : C, e c = e (code i (x i)) then some h.choose else none) = _
    rw [dite_eq_left hi]
    exact congrArg some (e.injective hi.choose_spec)
  let y (i : I) : X i := match D i with
    | none => (hNonempty i).some
    | some c => if hi : c.1.1 = i then hi ▸ c.1.2 else (hNonempty i).some
  have hy : y = x := by
    funext i
    unfold y
    rw [hD i]
    simp [code]
  have hValid : ∃ a : B, ∃ (i : I) (c : C), D i = some c ∧
      (c.2.2 y).map Subtype.val = some a := by
    obtain ⟨i, hi⟩ := hh x
    have hbound : A x ≤ s.bound (h i (x i)) :=
      (le_rankAt_bound s _).trans (s.monotone hi)
    refine ⟨A x, i, code i (x i), hD i, ?_⟩
    rw [hy]
    exact read_sliceReport_of_member hbound
  change (if hg : ∃ a : B, ∃ (i : I) (c : C), D i = some c ∧
    (c.2.2 y).map Subtype.val = some a then hg.choose else a₀) = A x
  rw [dite_eq_left hValid]
  obtain ⟨i, c, hdc, hval⟩ := hValid.choose_spec
  have ec : c = code i (x i) := Option.some.inj (hdc.symm.trans (hD i))
  have he : (sliceReport s A (h i (x i)) x).map Subtype.val = some hValid.choose := calc
    _ = ((code i (x i)).2.2 y).map Subtype.val :=
      congrArg (fun z => ((code i (x i)).2.2 z).map Subtype.val) hy.symm
    _ = (c.2.2 y).map Subtype.val :=
      congrArg (fun q : C => (q.2.2 y).map Subtype.val) ec.symm
    _ = _ := hval
  exact read_sliceReport_unique he

end
end InvariantsUniversality.UnequalAxes

#print axioms InvariantsUniversality.UnequalAxes.universal_from_small_input_projection_bounds
