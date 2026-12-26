import Faces1634
import ExactTransfer1631

/-!
§16.3.4(a). The fixed decoder acts on four labels in the application.
For finite arity, complete Boolean distributivity over one finite meet
suffices to convert partition calculations into the named semantics.
-/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634
open Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}} {n : ℕ}

/-- Refine a Boolean inequality by a finite family of choices. The
codomain of every choice may be uncountable. -/
theorem finitePieces {K : Type u} (w : Fin n → Index B K) {p q : B}
    (h : ∀ z : Fin n → K, ∀ r : B, r ≤ p → (∀ i, r ≤ (w i).piece (z i)) → r ≤ q) :
    p ≤ q := by
  induction n generalizing p with
  | zero => exact h Fin.elim0 p le_rfl (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [← inf_top_eq p, ← (w 0).total, inf_iSup_eq]
    refine iSup_le fun c => ih (fun i => w i.succ) ?_
    intro z r hr hz
    refine h (Fin.cons c z) r (hr.trans inf_le_left) ?_
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact hr.trans inf_le_right
    | succ j => rw [Fin.cons_succ]; exact hz j

private theorem denote_le_of_cells (x y : Index B (C κ)) {p : B}
    (h : ∀ c, p ⊓ x.piece c ≤ y.piece c) :
    p ≤ beq (denote x) (denote y) := by
  rw [denote_agree, ← inf_top_eq p, ← x.total, inf_iSup_eq]
  exact iSup_mono fun c => le_inf inf_le_right (h c)

/-- The underlying rule is fixed before the target. For a target
typed only on a Boolean piece, complete its entries off that piece.
The single graph of labels then works simultaneously at all sites. -/
theorem namedFaces (hκ : ℵ₀ ≤ κ)
    (F : (Fin (n+1) → C κ) → Index B (C κ))
    (hF : ∀ A : (Fin (n+1) → C κ) → Index B (C κ),
      ∃ L : Fin (n+1) → (Fin n → C κ) → Index B (C κ),
        ∀ (x z : Fin (n+1) → C κ) (p : B),
          (∀ i, p ≤ (L i (i.removeNth x)).piece (z i)) →
          ∀ c, p ⊓ (F z).piece c ≤ (A x).piece c) :
    ∃ D : Name B, (faces n κ).coversTruth κ (1 : Cardinal.{u}).ord D = ⊤ := by
  let S := faces n κ
  let d := zeroColor hκ
  let I := ULift.{u} (Fin (n+1))
  let R (v : I → C κ) := F (fun i => v ⟨i⟩)
  let list (j : C (1 : Cardinal.{u}) × S.decoder) := interpolate d R
  refine ⟨graph list, top_unique (le_inf ?_ (le_iInf fun A => le_himp_iff.mpr ?_))⟩
  · exact le_inf (Raw.family_graph list).1.ge (le_iInf fun j => le_iInf fun k =>
      (interpolate_typed d R _ (graph_read list (j,k))).ge)
  rw [top_inf_eq]
  let p := typed S.Entry κ A
  let a (x : Fin (n+1) → C κ) := array d (le_refl p) ⟨PUnit.unit,x⟩
  obtain ⟨L,hL⟩ := hF a
  let g (k : S.Key) := denote (L k.1.down k.2)
  let j : C (1 : Cardinal.{u}) := Classical.choice (Cardinal.nonempty_ord_toType one_ne_zero)
  refine le_iSup_of_le j (le_iSup_of_le (graph g) (le_inf
    (le_top.trans (graph_typed g (fun _ => denote_mem _)).ge) (le_iInf fun t => ?_)))
  rcases t with ⟨⟨⟩, x⟩
  let t : S.Entry := ⟨PUnit.unit,x⟩
  let w (i : Fin (n+1)) := L i (i.removeNth x)
  refine finitePieces w (fun z r hr hz => ?_)
  let v (i : I) := z i.down
  have hout : r ≤ beq (denote (R v)) (Raw.read A t) :=
    (le_inf (denote_le_of_cells (F z) (a x) (hL x z r hz))
      (hr.trans ((array_at d (le_refl p) t).trans_eq (beq_symm _ _)))).trans
        (beq_trans _ _ _)
  have hin (i : I) : r ≤ beq (checked B (v i)) (Raw.read (graph g) (S.key t i)) := by
    have hv : r ≤ beq (g (S.key t i)) (checked B (v i)) :=
      (hz i.down).trans_eq (denote_at (w i.down) (v i)).symm
    rw [beq_symm]
    exact (le_inf (le_top.trans (graph_read g _).ge) hv).trans (beq_trans _ _ _)
  exact transport (le_top.trans ((graph_read list (j,PUnit.unit)).ge.trans_eq (beq_symm _ _)))
    hin hout (le_top.trans (interpolate_ground d R v).ge)

end IU1634
end

#print axioms IU1634.namedFaces
