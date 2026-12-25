import RawLists

/-! §16.3.2. The tagged graph really supplies the fields, and the
singleton extension has unmodified Boolean equality on all mixed indices. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p : B}

/-- Nested pairs separate the coordinates of each fixed arity. -/
theorem tuple_exact {n : ℕ} (x y : Fin n → Name B) :
    beq (tuple x) (tuple y) = ⨅ i, beq (x i) (y i) := by
  refine le_antisymm ?_ (tuple_congr x y (fun i => iInf_le _ i))
  induction n with
  | zero => exact le_iInf fun i => Fin.elim0 i
  | succ n ih =>
    rw [tuple, tuple, canonicalPair_beq_eq]
    apply le_iInf
    intro i
    cases i using Fin.cases with
    | zero => exact inf_le_left
    | succ i =>
      exact inf_le_right.trans ((ih (fun j => x j.succ) (fun j => y j.succ)).trans (iInf_le _ i))

def Components.field (S : Components L B) : Keys L → Name B
  | none => S.A
  | some (.inl ⟨_,f⟩) => S.functions f
  | some (.inr ⟨_,r⟩) => S.relations r

theorem decoded_fields {s : Name B} {κ : Cardinal.{u}} (hs : p ≤ hostValue L κ s)
    (k : Keys L) :
    p ≤ atKey s k ((decode L s).field k) ∧
    ∀ x, p ⊓ atKey s k x ≤ beq x ((decode L s).field k) := by
  have h : p ≤ reads (Keys L) s := hs.trans (inf_le_left.trans inf_le_left)
  have hk : (decode L s).field k = read s k := by
    rcases k with _ | (⟨n,f⟩ | ⟨n,r⟩) <;> rfl
  rw [hk]
  exact ⟨read_at h _, fun x => read_unique (inf_le_left.trans h) _ x inf_le_right⟩

theorem Roster.realize_off {A : Name B} (D : Roster A p K) (x : Index B K) :
    pᶜ ≤ beq (D.realize x) empty := by
  calc
    pᶜ = ⨆ i, pᶜ ⊓ x.piece i := by rw [← inf_iSup_eq, x.total, inf_top_eq]
    _ ≤ _ := iSup_le fun i =>
      chain (inf_le_right.trans (D.realize_at x i)) (inf_le_left.trans (D.off i))

namespace Attachment
variable {S : Components L B} (T : Attachment S p K) [Nonempty K]

theorem equality (x y : Index B K) :
    T.presentation.eqV x y = beq (T.D.realize x) (T.D.realize y) := by
  change (p ⇨ beq (T.D.realize x) (T.D.realize y)) = _
  rw [himp_eq]
  exact sup_eq_left.mpr (chain (T.D.realize_off x) (flip (T.D.realize_off y)))

theorem relation_extension {n} (r : L.Relations n) (x : Fin n → Index B K) :
    T.presentation.relV r x = p ⊓ S.rel r (T.D.realize ∘ x) := rfl

theorem graph_extension {n} (f : L.Functions n) (x : Fin n → Index B K) (y : Index B K) :
    T.presentation.eqV (T.presentation.op f x) y =
      (p ⇨ S.graph f (T.D.realize ∘ x) (T.D.realize y)) := by
  change (p ⇨ beq (T.D.realize (T.presentation.op f x)) (T.D.realize y)) = _
  apply le_antisymm
  · apply le_himp_iff.mpr
    exact S.graph_congr f (x := T.D.realize ∘ x) (fun _ => same) (le_himp_iff.mp le_rfl)
      (inf_le_right.trans (T.output_graph f x))
  · apply le_himp_iff.mpr
    exact S.unique (inf_le_right.trans T.valid) f (T.D.realize ∘ x)
      (fun _ => inf_le_right.trans (T.D.member _))
      (le_inf (inf_le_right.trans (T.D.member _)) (inf_le_right.trans (T.output_graph f x)))
      (le_inf (inf_le_right.trans (T.D.member _)) (le_himp_iff.mp le_rfl))

end Attachment
end IU1632.Raw

#print axioms IU1632.Raw.tuple_exact
#print axioms IU1632.Raw.decoded_fields
#print axioms IU1632.Raw.Roster.realize_off
#print axioms IU1632.Raw.Attachment.equality
#print axioms IU1632.Raw.Attachment.relation_extension
#print axioms IU1632.Raw.Attachment.graph_extension
