module
public import SKColdCurrentClosedMesh
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

variable {E V : Type} [Fintype E]

def sameGraphSectors (src dst : E → V) (cap : E → ℕ) (A B : V → Parity) :=
  Sectors (src ∘ Sigma.fst : Copies cap → V) (dst ∘ Sigma.fst) id A B

/-- Exact same-graph Griffiths sector comparison at every combined current.
If a split with the designated pair of sources exists, the two counts are
equal by switching along a positive-capacity path selected on this very
multigraph; if no split exists, its count is zero. -/
theorem sameGraph_pair_card_le (src dst : E → V) (cap : E → ℕ)
    (A : V → Parity) (a b : V) :
    Nat.card (sameGraphSectors src dst cap A (endpointParity a b)) ≤
    Nat.card (sameGraphSectors src dst cap (A+endpointParity a b) 0) := by
  let P := sameGraphSectors src dst cap A (endpointParity a b)
  let Q := sameGraphSectors src dst cap (A+endpointParity a b) 0
  change Nat.card P ≤ Nat.card Q
  by_cases h : Nonempty P
  · obtain ⟨c⟩ := h
    have hc := c.property.2
    change parity (src ∘ Sigma.fst : Copies cap → V) (dst ∘ Sigma.fst)
      (complement c.val) = endpointParity a b at hc
    obtain ⟨p⟩ := copy_path_of_parity src dst cap (complement c.val) hc
    have h0 : endpointParity a b+endpointParity a b=0 := funext fun _ => addSelf _
    have he := source_card_eq id p A (endpointParity a b)
    exact le_of_eq (by simpa only [id_eq,h0,P,Q,sameGraphSectors] using he)
  · let f : P → Q := fun p => False.elim (h ⟨p⟩)
    have hfin : Finite Q := Finite.of_injective
      (fun q : Q => (q.val : Copies cap → Parity)) Subtype.val_injective
    exact Nat.card_le_card_of_injective f (fun p _ _ => False.elim (h ⟨p⟩))

/-- One fixed combined-current factor, before the count of red/blue allocations. -/
def commonCurrentWeight (J : E → ℝ≥0∞) (cap : E → ℕ) : ℝ≥0∞ :=
  ∏ e : E, J e ^ cap e / (Nat.factorial (cap e) : ℝ≥0∞)

/-- Exact nonnegative current sum over every combined multiplicity, with no
truncation and no exchange of finite-temperature or volume limits. -/
def jointSectorWeight (J : E → ℝ≥0∞) (src dst : E → V) (A B : V → Parity) : ℝ≥0∞ :=
  ∑' cap : E → ℕ, (Nat.card (sameGraphSectors src dst cap A B) : ℝ≥0∞) *
    commonCurrentWeight J cap

/-- Same-label, no-cutoff random-current inequality for the boundary-deletion
GKS step. Identifying the joint current weight with original spin partition
functions is a separate expansion and is not assumed here. -/
theorem jointSectorWeight_pair_le (J : E → ℝ≥0∞) (src dst : E → V)
    (A : V → Parity) (a b : V) :
    jointSectorWeight J src dst A (endpointParity a b) ≤
      jointSectorWeight J src dst (A+endpointParity a b) 0 := by
  unfold jointSectorWeight
  apply ENNReal.tsum_le_tsum
  intro cap
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast sameGraph_pair_card_le src dst cap A a b) zero_le

end SKCold.Current
end

#print axioms SKCold.Current.sameGraph_pair_card_le
#print axioms SKCold.Current.jointSectorWeight_pair_le
