module
public import DiagonalGroupForTopologicalWeightExact
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Bases

@[expose] public section
universe u v
namespace InvariantsUniversality.TopologicalBoundary
open scoped Classical Cardinal commutatorElement
open TopologicalSpace
open IU.Root.Ch17.JointGroups IU.Root.Packing
noncomputable section

def topologicalWeight (H : Type v) [TopologicalSpace H] : Cardinal.{v} :=
    sInf {c | ∃ b : Set (Set H), IsTopologicalBasis b ∧ Cardinal.mk b = c}

theorem topologicalWeight_realized (H : Type v) [TopologicalSpace H] :
    ∃ b : Set (Set H), IsTopologicalBasis b ∧ Cardinal.mk b = topologicalWeight H := by
  let C : Set Cardinal.{v} := {c | ∃ b : Set (Set H), IsTopologicalBasis b ∧ Cardinal.mk b=c}
  have h : C.Nonempty := ⟨Cardinal.mk {U : Set H | IsOpen U},
    {U | IsOpen U},isTopologicalBasis_opens,rfl⟩
  exact csInf_mem h

theorem topologicalWeight_countable (H : Type v) [TopologicalSpace H] [SecondCountableTopology H] :
    topologicalWeight H ≤ ℵ₀ := by
  obtain ⟨b,hb,_,hB⟩ := exists_countable_basis H
  let : Countable ↥b := hb.to_subtype
  exact (csInf_le (OrderBot.bddBelow _) (show Cardinal.mk b ∈
    {c | ∃ b : Set (Set H), IsTopologicalBasis b ∧ Cardinal.mk b = c} from ⟨b,hB,rfl⟩)).trans
    Cardinal.mk_le_aleph0

theorem diagonal_host_basis {a : Cardinal.{u}} {H : Type v} [Group H] [TopologicalSpace H]
    [T2Space H] [IsTopologicalGroup H] (f : DiagonalGroup a →* H) (hf : Function.Injective f)
    {B : Set (Set H)} (hB : IsTopologicalBasis B) : Nonempty (Slot a ↪ B) := by
  let l (i : Slot a) := f (diagonalLeft i)
  let r (i : Slot a) := f (diagonalRight i)
  let U (i : Slot a) := {x : H | x * r i ≠ r i * x}
  have ho (i : Slot a) : IsOpen (U i) :=
    isOpen_ne_fun (continuous_mul_const (r i)) (continuous_const_mul (r i))
  have hx (i j : Slot a) : l i ∈ U j ↔ i=j := by
    change f (diagonalLeft i) * f (diagonalRight j) ≠
      f (diagonalRight j) * f (diagonalLeft i) ↔ i=j
    refine (not_congr commutatorElement_eq_one_iff_mul_comm).symm.trans ?_
    rw [← map_commutatorElement,← f.map_one]
    exact (not_congr hf.eq_iff).trans (diagonal_commutator_ne_one i j)
  have shows (j : Slot a) : ∃ b ∈ B, l j∈ b ∧ b ⊆ U j :=
    hB.exists_subset_of_mem_open ((hx j j).mpr rfl) (ho j)
  choose b hb hbl hsub using shows
  refine ⟨⟨fun i => ⟨b i,hb i⟩, fun i j e => ?_⟩⟩
  have eq : b i = b j := congrArg (fun w : B => w.val) e
  exact (hx i j).mp (hsub j (eq ▸ hbl i))

theorem diagonal_host_weight {a : Cardinal.{u}} {H : Type v} [Group H] [TopologicalSpace H]
    [T2Space H] [IsTopologicalGroup H] (f : DiagonalGroup a →* H) (hf : Function.Injective f) :
    Cardinal.lift.{v,u} a ≤ Cardinal.lift.{u,v} (topologicalWeight H) := by
  obtain ⟨B,hB,hE⟩ := topologicalWeight_realized H
  rw [← hE,← Cardinal.mk_ord_toType a]
  exact Cardinal.lift_mk_le'.mpr (diagonal_host_basis f hf hB)

theorem diagonal_no_second_countable {a : Cardinal.{u}} (ha : ℵ₀ < a) (H : Type v)
    [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H] [SecondCountableTopology H] :
    ¬∃ f : DiagonalGroup a →* H, Function.Injective f := by
  rintro ⟨f,hf⟩
  have h := (diagonal_host_weight f hf).trans (Cardinal.lift_le.mpr (topologicalWeight_countable H))
  have h' : Cardinal.lift.{v,u} a ≤ Cardinal.lift.{v,u} (ℵ₀ : Cardinal.{u}) := by
    simpa only [Cardinal.lift_aleph0] using h
  exact (not_le_of_gt ha) (Cardinal.lift_le.mp h')

/-- Corollary 16.2.7 (uni:diag), actual one-guest obstruction, not a family bound. -/
theorem topological_boundary (a : Cardinal.{u}) (ha : ℵ₀ ≤ a) :
    Cardinal.mk (DiagonalGroup a) = a ∧ ClassTwo (DiagonalGroup a) ∧
    ExponentDivides 4 (DiagonalGroup a) ∧ (∃ x : DiagonalGroup a, x^2 ≠ 1) ∧
    (∀ (H : Type v) [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H],
      ∀ f : DiagonalGroup a →* H, Function.Injective f →
        Cardinal.lift.{v,u} a ≤ Cardinal.lift.{u,v} (topologicalWeight H)) ∧
    (ℵ₀ < a → ∀ (H : Type v) [Group H] [TopologicalSpace H] [T2Space H]
      [IsTopologicalGroup H] [SecondCountableTopology H],
      ¬∃ f : DiagonalGroup a →* H, Function.Injective f) := by
  obtain ⟨hExp,hExact⟩ := diagonal_exact_exponent_four a ha
  exact ⟨diagonal_exact_size a ha,PairingGroup.classTwo,hExp,hExact,
    fun _ _ _ _ _ f hf => diagonal_host_weight f hf,
    fun h H _ _ _ _ _ => diagonal_no_second_countable h H⟩

end
end InvariantsUniversality.TopologicalBoundary
#print axioms InvariantsUniversality.TopologicalBoundary.topological_boundary
