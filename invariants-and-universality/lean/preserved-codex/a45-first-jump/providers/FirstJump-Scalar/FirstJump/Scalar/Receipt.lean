import FirstJump.Scalar

/-! Receiving client. The public API is checked against the formulas written
using the monograph's own tape, probability, and oracle types. -/
open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (ActualTuringLe tapeOracle)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.JPCube (fairHaar)

namespace FirstJump.Scalar.Receipt
noncomputable section

def v (w : Tape) : ℝ := (RR.Binary.number w).val
def f (r : Tape) (b : ℝ) := b + 1/8 * (b*(1-b)) *
  (v (fun i => r (2*i)) + b * v (fun i => r (2*i+1)))

theorem check_derivative (r : Tape) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) :
    3/4 ≤ deriv (f r) b ∧ deriv (f r) b ≤ 5/4 := ψ_deriv_bounds r hb

theorem check_bijection (r : Tape) :
    StrictMonoOn (f r) (Icc 0 1) ∧ BijOn (f r) (Icc 0 1) (Icc 0 1) :=
  ⟨ψ_strictMonoOn r,ψ_bijOn r⟩

theorem check_choice (r w : Tape) : v (T r w) = f r (v w) := T_rel r w

theorem check_marginal (l : ℕ) (w : Tape) (hl : 3 ≤ l)
    (hw : 1 / (l:ℝ) ≤ v w ∧ v w ≤ 1 - 1 / (l:ℝ)) :
    fairHaar.map (fun r => T r w) ≤
      ENNReal.ofReal ((1/8 * (1/(l:ℝ) * (1-1/l)))⁻¹) • fairHaar :=
  marginal (w:=w) hl hw

theorem check_joint (w z : Tape) (hw : 0 < v w ∧ v w < 1)
    (hz : 0 < v z ∧ v z < 1) (hne : v w ≠ v z) :
    fairHaar.map (fun r => (T r w,T r z)) ≤
      ENNReal.ofReal (((1/8)^2 * (v w*(1-v w)) * (v z*(1-v z)) * |v w-v z|)⁻¹) •
        (fairHaar.prod fairHaar) := joint (w:=w) (z:=z) hw hz hne

theorem check_null (w : Tape) (hw : 0 < v w ∧ v w < 1) :
    ∀ᵐ r ∂fairHaar, Irrational (v (T r w)) := ae_irrational_T (w:=w) hw

theorem check_graph :
    ∃ e : ℕ →. ℕ, Nat.RecursiveIn ∅ e ∧ ∀ r w m,
      join (r,join (w,m)) ∈ oracleEnumeratedLevel e 0 ↔ v m ≠ f r (v w) := by
  obtain ⟨e,he,q⟩ := graph_effectively_closed
  exact ⟨e,he,fun r w m => by rw [q,mem_compl_iff,graph_iff]; rfl⟩

theorem check_mass (r : Tape) (U : Set Tape) :
    fairHaar {m | ∀ w, v m = f r (v w) → w ∈ U} ≤ ENNReal.ofReal (5/4) * fairHaar U :=
  allIn_mass r U

theorem check_projection (r x : Tape) (hr : ActualTuringLe r x)
    (e : ℕ →. ℕ) (he : Nat.RecursiveIn (tapeOracle x) e) :
    ∃ d : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) d ∧ ∀ n,
      oracleEnumeratedLevel d n = {m | ∀ w, v m = f r (v w) → w ∈ oracleEnumeratedLevel e n} :=
  allIn_enumerates hr (U:=oracleEnumeratedLevel e) ⟨e,he,fun _ => rfl⟩

theorem check_random (r x m : Tape) (hr : ActualTuringLe r x) (hm : MartinLofRelative x m) :
    ∃ w, v m = f r (v w) ∧ MartinLofRelative x w ∧
      ∀ u, v m = f r (v u) → u = w := random_preimage_unique hr hm

theorem check_minimum (r x m : Tape) (K : Set Tape) (hr : ActualTuringLe r x)
    (hm : MartinLofRelative x m) (hK : IsClosed K)
    (hk : m ∈ K) (hle : ∀ u ∈ K, toLex m ≤ toLex u) :
    ∃ z, MartinLofRelative x z ∧ v m = f r (v z) ∧ T r z = m ∧
      ∀ w u, u ∈ K → v u = f r (v w) → toLex z ≤ toLex w := by
  obtain ⟨_,z,_,l,h,ml,_,e,_⟩ := compact_random_minimum hr hm hK hk hle
  exact ⟨z,ml,h,e,fun w u hU rel => l w ⟨u,hU,rel⟩⟩

end
end FirstJump.Scalar.Receipt

#check FirstJump.Scalar.Receipt.check_derivative
#print axioms FirstJump.Scalar.Receipt.check_derivative
#check FirstJump.Scalar.Receipt.check_bijection
#print axioms FirstJump.Scalar.Receipt.check_bijection
#check FirstJump.Scalar.Receipt.check_choice
#print axioms FirstJump.Scalar.Receipt.check_choice
#check FirstJump.Scalar.Receipt.check_marginal
#print axioms FirstJump.Scalar.Receipt.check_marginal
#check FirstJump.Scalar.Receipt.check_joint
#print axioms FirstJump.Scalar.Receipt.check_joint
#check FirstJump.Scalar.Receipt.check_null
#print axioms FirstJump.Scalar.Receipt.check_null
#check FirstJump.Scalar.Receipt.check_graph
#print axioms FirstJump.Scalar.Receipt.check_graph
#check FirstJump.Scalar.Receipt.check_mass
#print axioms FirstJump.Scalar.Receipt.check_mass
#check FirstJump.Scalar.Receipt.check_projection
#print axioms FirstJump.Scalar.Receipt.check_projection
#check FirstJump.Scalar.Receipt.check_random
#print axioms FirstJump.Scalar.Receipt.check_random
#check FirstJump.Scalar.Receipt.check_minimum
#print axioms FirstJump.Scalar.Receipt.check_minimum
#check FirstJump.Scalar.ψ_formula
#print axioms FirstJump.Scalar.ψ_formula
#check FirstJump.Scalar.ψ_deriv_bounds
#print axioms FirstJump.Scalar.ψ_deriv_bounds
#check FirstJump.Scalar.ψ_strictMonoOn
#print axioms FirstJump.Scalar.ψ_strictMonoOn
#check FirstJump.Scalar.ψ_bijOn
#print axioms FirstJump.Scalar.ψ_bijOn
#check FirstJump.Scalar.ψ_lipschitz
#print axioms FirstJump.Scalar.ψ_lipschitz
#check FirstJump.Scalar.det_rows
#print axioms FirstJump.Scalar.det_rows
#check FirstJump.Scalar.val_preserving
#print axioms FirstJump.Scalar.val_preserving
#check FirstJump.Scalar.expand_preserving
#print axioms FirstJump.Scalar.expand_preserving
#check FirstJump.Scalar.coeff_law
#print axioms FirstJump.Scalar.coeff_law
#check FirstJump.Scalar.measurable_T
#print axioms FirstJump.Scalar.measurable_T
#check FirstJump.Scalar.closed_Rel
#print axioms FirstJump.Scalar.closed_Rel
#check FirstJump.Scalar.marginal
#print axioms FirstJump.Scalar.marginal
#check FirstJump.Scalar.joint
#print axioms FirstJump.Scalar.joint
#check FirstJump.Scalar.ae_unique_T
#print axioms FirstJump.Scalar.ae_unique_T
#check FirstJump.Scalar.ae_joint_unique
#print axioms FirstJump.Scalar.ae_joint_unique
#check FirstJump.Scalar.ae_continuousAt_T
#print axioms FirstJump.Scalar.ae_continuousAt_T
#check FirstJump.Scalar.graph_effectively_closed
#print axioms FirstJump.Scalar.graph_effectively_closed
#check FirstJump.Scalar.strip_effectively_closed
#print axioms FirstJump.Scalar.strip_effectively_closed
#check FirstJump.Scalar.closed_pullback_family
#print axioms FirstJump.Scalar.closed_pullback_family
#check FirstJump.Scalar.allIn_enumerates
#print axioms FirstJump.Scalar.allIn_enumerates
#check FirstJump.Scalar.allIn_mass
#print axioms FirstJump.Scalar.allIn_mass
#check FirstJump.Scalar.pullback_enumerates
#print axioms FirstJump.Scalar.pullback_enumerates
#check FirstJump.Scalar.random_irrational
#print axioms FirstJump.Scalar.random_irrational
#check FirstJump.Scalar.random_preimage_unique
#print axioms FirstJump.Scalar.random_preimage_unique
#check FirstJump.Scalar.earlier_images
#print axioms FirstJump.Scalar.earlier_images
#check FirstJump.Scalar.random_minimum
#print axioms FirstJump.Scalar.random_minimum
#check FirstJump.Scalar.compact_random_minimum
#print axioms FirstJump.Scalar.compact_random_minimum
