module
public import UnequalAxesTuplesExact

@[expose] public section
universe u

namespace InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal

theorem universal_if_small_rows {k : Cardinal.{u}} (hk : k.IsSingular) (hS : k.IsStrongLimit)
    {I : Type u} [Finite I] {X : I → Type u} (last : I)
    (hNonempty : ∀ i, Nonempty (X i)) (hSize : ∀ i, #(X i) ≤ k)
    (hr : #(RowTuple X last) < k.ord.cof) :
    ExactDecoderNumber (k := k) (projections X) 1 := by
  classical
  let _ : Nonempty (Label k) := Cardinal.mk_ne_zero_iff.mp
    (by rw [label_card]; exact (aleph0_pos.trans_le hk.aleph0_le).ne')
  let B := Label k
  let defaultColor := Classical.choice ‹Nonempty (Label k)›
  let S := (Σ i : Other last, X i.val) ⊕ (RowTuple X last → B)
  let _ : Nonempty S := ⟨Sum.inr (fun _ => defaultColor)⟩
  have hSle : #S ≤ #B := by
    rw [show #S = #((Σ i : Other last, X i.val) ⊕ (RowTuple X last → B)) from rfl, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    change _ ≤ #(Label k)
    rw [label_card]
    exact (add_le_add (code_family_card_le hk.aleph0_le (fun i : Other last => hSize i.val))
      (small_sections_card_le hk hS hr)).trans_eq
      ((Cardinal.add_eq_max hk.aleph0_le).trans (max_self k))
  let e := ((Cardinal.le_def _ _).mp hSle).some
  let d := Function.invFun e
  have hd : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
  let rowDec (i : Other last) (z : S) : X i.val :=
    match z with
    | .inl ⟨j, v⟩ => if h : j = i then h ▸ v else (hNonempty i.val).some
    | .inr _ => (hNonempty i.val).some
  let colDec (z : S) : (RowTuple X last → B) :=
    match z with
    | .inl _ => fun _ => defaultColor
    | .inr f => f
  let F (labels : I → B) : B :=
    colDec (d (labels last)) (fun i => rowDec i (d (labels i.val)))
  apply exact_one_of_universal hk.aleph0_le F
  intro A
  let code (i : I) (v : X i) : S :=
    if hi : i = last then Sum.inr (fun r => A (joinTuple last r (hi ▸ v))) else Sum.inl ⟨⟨i, hi⟩, v⟩
  refine ⟨fun i v => e (code i v), fun x => ?_⟩
  have hh (i : Other last) : rowDec i (code i.val (x i.val)) = x i.val := by
    simp [code, rowDec, i.property]
  have hc : colDec (code last (x last)) = fun r => A (joinTuple last r (x last)) := by
    simp [code, colDec]
  have hr' : (fun i => rowDec i (d (e (code i.val (x i.val))))) = rowPart last x :=
    funext (fun i => (congrArg (rowDec i) (hd (code i.val (x i.val)))).trans (hh i))
  change colDec (d (e (code last (x last))))
    (fun i => rowDec i (d (e (code i.val (x i.val))))) = A x
  rw [hr', hd (code last (x last)), hc]
  exact congrArg A (joinTuple_rowPart last x)

end InvariantsUniversality.UnequalAxes

#print axioms InvariantsUniversality.UnequalAxes.universal_if_small_rows
