module
public import SKCavityRows

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def jointValue (Γ β : ℝ) (X : Kern) (V : History n → ℝ) :=
  wickValue (freePair n 1 Γ β) (fun z => tiltedBase β X V z.1 + insertMark β X z)
    (fun i z => together β z i)

def baseValue (Γ β : ℝ) (X : Kern) (V : History n → ℝ) :=
  wickValue (freeLoops n Γ β) (tiltedBase β X V) (siteLoad β)

theorem base_split (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern) (v : Tame V) :
    baseValue Γ β X V =
    wickValue (freePair n 1 Γ β) (fun z => tiltedBase β X V z.1) (livePart β) +
      sameLog Γ β X V (fun _ => 0) (missingPart β) := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  have := pair_prob hg hb n 1
  rw [← same_field_gain hg hb hn X v (tame_const 0) (restore_tame β),baseValue,
    ← lift_first_wick (freeLoops n Γ β) (freeLoops 1 Γ β)]
  simp only [add_zero]
  have a : Tame (fun z : Duo n 1 => tiltedBase β X V z.1) :=
    pair_tame (tiltedBase_tame v β X) measurable_fst
  have b (i : Bond n) : Tame (fun z : Duo n 1 => siteLoad β i z.1) :=
    pair_tame (site_tame β i) measurable_fst
  have c (i : Bond n ⊕ Bond n) : Tame (Sum.elim (livePart β) (missingPart β) i) := by
    cases i;exact live_tame ..;exact restore_tame ..
  exact le_antisymm (wick_compare a b c (fun p q => (smaller_cov hn β p q).le))
    (wick_compare a c b (fun p q => (smaller_cov hn β p q).ge))

theorem joint_split (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern) (v : Tame V) :
    jointValue Γ β X V =
    wickValue (freePair n 1 Γ β) (fun z => tiltedBase β X V z.1) (livePart β) +
      sameLog Γ β X V (insertMark β X) (rowLoad β) - β^2/(4*((n:ℝ)+1)) := by
  have := pair_prob hg hb n 1
  have c (i : Bond n ⊕ Fin n) : Tame (Sum.elim (livePart β) (rowLoad β) i) := by
    cases i;exact live_tame ..;exact row_tame ..
  have a : Tame (fun z : Duo n 1 => tiltedBase β X V z.1) :=
    pair_tame (tiltedBase_tame v β X) measurable_fst
  rw [jointValue,diagonal_split (tame_add a (insert_tame n β X)) c (together_tame β)
    (scalarLoad β n) (enlarged_cov hb.le hn),same_field_gain hg hb hn X v
    (insert_tame n β X) (row_tame β),scalar_load_sq]
  congr 1
  field_simp
  ring

theorem common_split (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern) (v : Tame V) :
    jointValue Γ β X V - baseValue Γ β X V = fixedGain Γ β X V - β^2/(4*((n:ℝ)+1)) := by
  rw [joint_split hg hb hn X v,base_split hg hb hn X v,fixedGain]
  ring

-- REPORTS
end SK
end
end
#check SK.base_split
#print axioms SK.base_split
#check SK.joint_split
#print axioms SK.joint_split
#check SK.common_split
#print axioms SK.common_split
