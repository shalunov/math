import RawChoice

/-! §16.3.2. Reading a ground-indexed family from a single Boolean name.
Only the fibres over the specified ground keys are used. -/

noncomputable section
namespace IU1632.Raw
open Cardinal EastonBV EastonBV.Name
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] {I : Type u}

private def numbering (I : Type u) : I ≃ (Cardinal.ord #I).ToType :=
  (Classical.choice (Cardinal.eq.mp (mk_ord_toType #I))).symm

/-- Ground keys are von Neumann ordinals in an enumeration of the index type. -/
def label (i : I) : PSet.{u} := ordLabel (Cardinal.ord #I) (numbering I i)

theorem label_inj (i j : I) (h : PSet.Equiv (label i) (label j)) : i = j :=
  (numbering I).injective (ordLabel_inj _ _ _ h)

def atKey (S : Name B) (i : I) (y : Name B) : B :=
  mem (pair (check (label i)) y) S

/-- Totality and single-valuedness on the checked keys. -/
def reads (I : Type u) (S : Name B) : B :=
  (⨅ i : I, ⨆ y, atKey S i y) ⊓
  (⨅ i : I, ⨅ x, ⨅ y, ((atKey S i x ⊓ atKey S i y) ⇨ beq x y))

theorem atKey_congr (S : Name B) (i : I) (x y : Name B) :
    beq x y ⊓ atKey S i x ≤ atKey S i y := by
  have h : beq x y ≤ beq (check (label i)) (check (label i)) := by
    rw [beq_refl]
    exact le_top
  exact (inf_le_inf_right _ (pair_congr h le_rfl)).trans (mem_congr_item _ _ _)

/-- A mixed witness attaining the Boolean supremum of the fibre. -/
def read (S : Name B) (i : I) : Name B :=
  (maximum (atKey S i) (atKey_congr S i)).choose

theorem read_at {S : Name B} {p : B} (h : p ≤ reads I S) (i : I) :
    p ≤ atKey S i (read S i) :=
  ((h.trans inf_le_left).trans (iInf_le _ i)).trans_eq
    (maximum (atKey S i) (atKey_congr S i)).choose_spec.symm

theorem read_unique {S : Name B} {p : B} (h : p ≤ reads I S) (i : I)
    (x : Name B) (hx : p ≤ atKey S i x) : p ≤ beq x (read S i) := by
  have hu := (((h.trans inf_le_right).trans (iInf_le _ i)).trans (iInf_le _ x)).trans
    (iInf_le _ (read S i))
  exact (le_inf le_rfl (le_inf hx (read_at h i))).trans (le_himp_iff.mp hu)

/-- The canonical graph of any ground-indexed family reads every component,
including for an empty index set. -/
theorem family_graph (A : I → Name B) :
    reads I (namedFamilyGraph label A) = ⊤ ∧
    ∀ i, beq (read (namedFamilyGraph label A) i) (A i) = ⊤ := by
  let S := namedFamilyGraph label A
  have h (i : I) (x : Name B) : atKey S i x = beq x (A i) :=
    namedFamilyGraph_read label A label_inj i x
  have hS : ⊤ ≤ reads I S := by
    refine le_inf (le_iInf fun i => le_iSup_of_le (A i) ?_) ?_
    · rw [h, beq_refl]
    · refine le_iInf fun i => le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_
      rw [top_inf_eq, h, h, beq_symm y]
      exact beq_trans _ _ _
  refine ⟨top_unique hS, fun i => top_unique ?_⟩
  exact (read_at hS i).trans_eq (h i _)

end IU1632.Raw

#print axioms IU1632.Raw.label_inj
#print axioms IU1632.Raw.atKey_congr
#print axioms IU1632.Raw.read_at
#print axioms IU1632.Raw.read_unique
#print axioms IU1632.Raw.family_graph
