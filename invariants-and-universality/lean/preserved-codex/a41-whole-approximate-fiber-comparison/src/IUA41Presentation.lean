import IUA41Range
import IUA41List

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


variable {Z : Type} [MeasurableSpace Z]
variable {F G : Cantor → Cantor} {c : Cantor}

/-- A target family in the range cone. The conditions only concern
the original maps, the parameter c, and the chosen coding Y. -/
structure Search (Z : Type) [MeasurableSpace Z] (F G : Cantor → Cantor) (c : Cantor) where
  fm : Measurable F
  gm : Measurable G
  aboveF : AboveAt F c
  aboveG : AboveAt G c
  Y : Z → Cantor
  measurable : Measurable Y
  injective : Function.Injective Y
  found : ∀ z, Y z ∈ reached F c

namespace Search
variable (B : Search Z F G c)

def attempt (z : Z) (i : ℕ) := candidate i (B.Y z)
def good (z : Z) (i : ℕ) := Over F c (B.Y z) (B.attempt z i)
def rep (z : Z) (i : ℕ) := G (B.attempt z i)
def key (z : Z) (i : ℕ) := actualDegree (B.rep z i)

theorem attempt_measurable (i : ℕ) : Measurable (fun z => B.attempt z i) :=
  (candidate_measurable i).comp B.measurable

theorem test_good (i : ℕ) : MeasurableSet {z | B.good z i} :=
  over_borel B.fm B.measurable (B.attempt_measurable i)

theorem rep_measurable (i : ℕ) : Measurable (fun z => B.rep z i) :=
  B.gm.comp (B.attempt_measurable i)

def fresh (z : Z) (i : ℕ) : Prop :=
  B.good z i ∧ ∀ j : Fin i, B.good z j → B.key z j ≠ B.key z i

theorem test_fresh (i : ℕ) : MeasurableSet {z | B.fresh z i} := by
  refine (B.test_good i).inter (show MeasurableSet {z | ∀ j : Fin i,
    B.good z j → B.key z j ≠ B.key z i} from ?_)
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => (B.test_good j).imp
    (degree_borel (B.rep_measurable j) (B.rep_measurable i)).compl

theorem unique (z : Z) (i j : ℕ) (hi : B.fresh z i) (hj : B.fresh z j)
    (e : B.key z i = B.key z j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hj.2 ⟨i,h⟩ hi.1 e).elim
  · exact h
  · exact (hi.2 ⟨j,h⟩ hj.1 e.symm).elim

/-- Keep only the first successful program for each G-degree. -/
def grid : Grid Z Degree where
  valid := B.fresh
  name := B.key
  test := B.test_fresh
  compare i j := degree_borel ((B.rep_measurable i).comp measurable_fst)
    ((B.rep_measurable j).comp measurable_snd)
  unique := B.unique

theorem over {z : Z} {i : ℕ} (h : B.grid.valid z i) :
    Over F c (B.Y z) (B.attempt z i) := h.1

theorem range_eq (z : Z) : range (B.grid.label z) = fiber F G c (B.Y z) := by
  ext d
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,B.over i.property,rfl⟩
  rintro ⟨t,ht,he⟩
  have witness : ∃ i, B.good z i ∧ B.key z i = d := by
    obtain ⟨i,hi⟩ := candidate_covers ((B.aboveF t ht.1).trans (eq_le ht.2))
    have eq : B.attempt z i = t := hi
    refine ⟨i,?_,?_⟩
    · unfold good; rw [eq]; exact ht
    unfold key rep; rw [eq]; exact he
  have hi := Nat.find_spec witness
  have fresh : B.fresh z (Nat.find witness) := by
    refine ⟨hi.1,fun j hj eq => ?_⟩
    exact Nat.find_min witness j.isLt ⟨hj,eq.trans hi.2⟩
  exact ⟨⟨_,fresh⟩,hi.2⟩

def names : B.grid.Names where
  rep := B.rep
  degree _ _ _ := rfl
  measurable := B.rep_measurable
  thin d := by
    simp_rw [B.range_eq]
    exact (count_inverse B.aboveG F d).preimage B.injective

theorem stable (v w : Z) (e : actualDegree (B.Y v) = actualDegree (B.Y w)) :
    range (B.grid.label v) = range (B.grid.label w) := by
  rw [B.range_eq,B.range_eq,fiber_same e]

end Search
end IUA41
