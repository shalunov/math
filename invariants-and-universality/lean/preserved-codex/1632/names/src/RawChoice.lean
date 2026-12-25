import IUPrintedSmallForcing1771
import ReflectionMix

/-! §16.3.2, lines 3206 and 3212–14. The mix uses one name per
distinct Boolean value. This keeps the indexing type small even in
an existential quantifier over all well-founded names. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name
universe u v
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem choosePieces {Y : Type v} [Nonempty Y] (f : Y → B) {p : B}
    (h : p ≤ ⨆ y, f y) :
    ∃ (I : Type u) (a : Index B I) (x : I → Y), ∀ i, p ⊓ a.piece i ≤ f (x i) := by
  let I := Set.range f
  have : Nonempty I := ⟨⟨_, Classical.arbitrary Y, rfl⟩⟩
  have hs : p ≤ ⨆ i : I, i.val :=
    h.trans (iSup_le fun y => le_iSup_of_le (⟨f y, y, rfl⟩ : I) le_rfl)
  obtain ⟨a,ha⟩ := Index.select _ hs
  exact ⟨I, a, fun i => i.property.choose, fun i => (ha i).trans_eq i.property.choose_spec.symm⟩

/-- The Boolean maximum principle on the public W-name type. -/
theorem maximum (f : Name B → B) (h : ∀ x y, beq x y ⊓ f x ≤ f y) :
    ∃ y, f y = ⨆ x, f x := by
  have : Nonempty (Name B) := ⟨empty⟩
  obtain ⟨I,a,x,hx⟩ := choosePieces f le_rfl
  let y := mix a.piece x
  have eq (i : I) : a.piece i ≤ beq (x i) y :=
    (mix_at a.piece x (fun _ _ hij => a.apart hij) i).trans_eq (beq_symm _ _)
  refine ⟨y, le_antisymm (le_iSup _ y) ?_⟩
  calc
    (⨆ z, f z) = ⨆ i, (⨆ z, f z) ⊓ a.piece i := by
      rw [← inf_iSup_eq, a.total, inf_top_eq]
    _ ≤ f y := iSup_le fun i => (le_inf (inf_le_right.trans (eq i)) (hx i)).trans (h _ _)

end IU1632.Raw

#print axioms IU1632.Raw.maximum
