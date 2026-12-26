import Colors1631
import RawFamily

/-! §16.3.1. Arrays of ordinal colors on an arbitrary fixed set of keys. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1631
open Cardinal IU1632 EastonBV EastonBV.Name
universe u

variable {B I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- The graph on the checked keys of a family of arbitrary names. -/
def graph (f : I → Name B) : Name B := namedFamilyGraph Raw.label f

/-- Equality of the two functions has the meet over *all* coordinates
as its Boolean value, also for infinite (or empty) domains. -/
theorem graph_eq (f g : I → Name B) :
    beq (graph f) (graph g) = ⨅ i, beq (f i) (g i) := by
  have sub_eq (a b : I → Name B) : sub (graph a) (graph b) = ⨅ i, beq (a i) (b i) := by
    change (⨅ i : I, (⊤ : B) ⇨ mem (pair (check (Raw.label i)) (a i)) (graph b)) = _
    refine iInf_congr fun i => ?_
    rw [top_himp]
    exact namedFamilyGraph_read Raw.label b Raw.label_inj i (a i)
  have e : (⨅ i, beq (g i) (f i)) = ⨅ i, beq (f i) (g i) :=
    iInf_congr fun _ => beq_symm _ _
  rw [beq_iff, sub_eq, sub_eq, e, inf_idem]

theorem graph_read (f : I → Name B) (i : I) :
    beq (Raw.read (graph f) i) (f i) = ⊤ :=
  (Raw.family_graph f).2 i

/-- Only the restriction to the ground keys is used. The first factor
requires existence and uniqueness in each fibre. -/
def typed (I : Type u) (κ : Cardinal.{u}) (A : Name B) : B :=
  Raw.reads I A ⊓ ⨅ i : I, mem (Raw.read A i) (check (ordPreset κ.ord))

theorem graph_typed (f : I → Name B) (hf : ∀ i, mem (f i) (check (ordPreset κ.ord)) = ⊤) :
    typed I κ (graph f) = ⊤ := by
  refine top_unique (le_inf (Raw.family_graph f).1.ge (le_iInf fun i => ?_))
  exact (le_inf ((graph_read f i).ge.trans_eq (beq_symm _ _)) (hf i).ge).trans
    (mem_congr_item _ _ _)

variable {p : B} {A : Name B}

/-- Complete every fibre below the same condition. No choice of
a single ground value of any fibre on this condition is required. -/
def array (d : κ.ord.ToType) (h : p ≤ typed I κ A) (i : I) : Index B κ.ord.ToType :=
  complete d p (Raw.read A i) ((h.trans inf_le_right).trans (iInf_le _ i))

theorem array_at (d : κ.ord.ToType) (h : p ≤ typed I κ A) (i : I) :
    p ≤ beq (Raw.read A i) (denote (array d h i)) :=
  complete_at d p (Raw.read A i) ((h.trans inf_le_right).trans (iInf_le _ i))

theorem array_off (d : κ.ord.ToType) (h : p ≤ typed I κ A) (i : I) :
    pᶜ ≤ (array d h i).piece d :=
  complete_off d p (Raw.read A i) ((h.trans inf_le_right).trans (iInf_le _ i))

theorem array_graph (d : κ.ord.ToType) (h : p ≤ typed I κ A) :
    p ≤ beq (graph (fun i : I => Raw.read A i)) (graph (fun i => denote (array d h i))) := by
  rw [graph_eq]
  exact le_iInf (array_at d h)

end IU1631
end

#print axioms IU1631.graph_eq
#print axioms IU1631.graph_typed
#print axioms IU1631.array_graph
#print axioms IU1631.array_off
