import IUHaydonRecursion
import IUHaydonSingular
import IUHaydonSupport
import IUHaydonTopology

/-! Haydon's null-set condition and its consequences on the terminal
space of the recursion. Compare Koszmider–Silber, Definition 19,
Lemma 20 and Proposition 23. -/

open MeasureTheory Set TopologicalSpace
open scoped Cardinal
namespace Haydon
noncomputable section

variable (V : Index → Node)
abbrev terminal := Limit (bond id V)
def atStage (i : Index) : C(terminal V, (V i).out.X) := proj (bond id V) i
def digit (i : Index) : C(terminal V, Bool) := (V i).bit.comp (atStage V i)

theorem earlier (i j : Index) (h : i < j) (x : terminal V) :
    (V j).read i (V i).out ((V j).forget (atStage V j x)) = atStage V i x := by
  have hx := x.property i j h.le
  rw [bond_lt id V h] at hx
  exact hx

variable {c : Calendar} {b : Branch}
    (st : ∀ i, Step c b i (fun a => V a.val) (V i))

include st

/-- A null Borel set from an earlier output has no split above it
after the single scheduled countable bound. -/
theorem stops (i : Index) (E : Set (V i).out.X) (he : MeasurableSet E)
    (hz : (V i).out.μ E = 0) :
    ∃ j, i ≤ j ∧ ∀ x : terminal V, atStage V i x ∈ E →
      ∀ k, j < k → (V k).forget (atStage V k x) ∉ (V k).F := by
  let d := c (i,(V i).out.code ⟨E,he⟩)
  refine ⟨max i d, le_max_left _ _, ?_⟩
  intro x hx k hk hF
  have hik := lt_of_le_of_lt (le_max_left i d) hk
  have hd := (st k).avoid ⟨i,hik⟩ E he hz ((le_max_right i d).trans hk.le)
  apply disjoint_left.mp hd hF
  change (V k).read i (V i).out ((V k).forget (atStage V k x)) ∈ E
  rw [earlier V i k hik]
  exact hx

/-- For two threads agreeing through j, the only possible first
difference is a choice of face over the splitting set. -/
theorem tail_ext (j : Index) (x y : terminal V) (h : atStage V j x = atStage V j y)
    (hd : ∀ k, j < k → (V k).forget (atStage V k x) ∈ (V k).F →
      digit V k x = digit V k y) : x = y := by
  have eq (k : Index) : atStage V k x = atStage V k y := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      rcases le_or_gt k j with e | e
      · exact (x.property k j e).symm.trans
          ((congrArg (bond id V k j e) h).trans (y.property k j e))
      have hg : (V k).forget (atStage V k x) = (V k).forget (atStage V k y) := by
        apply (st k).base.sep ⟨⟨j,e⟩⟩
        intro a
        exact (earlier V a.val k a.property x).trans
          ((ih a.val a.property).trans (earlier V a.val k a.property y).symm)
      apply (V k).point_ext _ _ hg
      by_cases hf : (V k).forget (atStage V k x) ∈ (V k).F
      · exact hd k e hf
      have hf' : (V k).forget (atStage V k y) ∉ (V k).F := hg ▸ hf
      rw [(V k).bit_off _ hf, (V k).bit_off _ hf',hg]
  exact Subtype.ext (funext eq)

theorem point_stage (x : terminal V) : ∃ i, ∀ y, atStage V i x = atStage V i y → x = y := by
  obtain ⟨j,_,hj⟩ := stops V st ⊥ {atStage V ⊥ x}
    (measurableSet_singleton _) (measure_singleton _)
  exact ⟨j, fun y h => tail_ext V st j x y h
    (fun k e hf => (hj x rfl k e hf).elim)⟩

theorem terminal_basis :
    FirstCountableTopology (terminal V) ∧
    ∃ B : Set (Set (terminal V)), IsTopologicalBasis B ∧ #B ≤ 𝔠 :=
  terminal_topology (fun i => (V i).out.X) (atStage V) (point_stage V st)

#print axioms stops
#print axioms tail_ext
#print axioms point_stage
#print axioms terminal_basis
end
end Haydon
