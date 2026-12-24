module
public import ClippedCyclicBorelExact
public import BorelLeastOrderExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

theorem reduceModular_natural {B : Type*} [AddCommGroup B] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) (x : ModularCompletion B) :
    moduloReduction B h (reduceModular n hn x) = reduceModular m hm x := by
  unfold reduceModular
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,moduloReduction_chain]
  exact (reduceModular_late m hm (Nat.le_of_dvd hn h) x).symm

theorem clippedCyclicTruncation_refines {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) (x : ModularCompletion (CyclicSum o)) :
    ∃ d, clippedCyclicTruncation o ho m hm x - clippedCyclicTruncation o ho n hn x = m • d := by
  suffices e : quotientMod _ m (clippedCyclicTruncation o ho m hm x) =
      quotientMod _ m (clippedCyclicTruncation o ho n hn x) by
    obtain ⟨d,hd⟩ := quotientMod_eq_iff.mp e
    exact ⟨d,hd.symm⟩
  rw [clippedCyclicTruncation_rep,← moduloReduction_quotient h,clippedCyclicTruncation_rep,
    reduceModular_natural hm hn h]

theorem clippedCyclicTruncation_add {X : Type*} (o : X → ℕ) (ho : ∀ i, 0 < o i)
    (m : ℕ) (hm : 0 < m) (x y : ModularCompletion (CyclicSum o)) :
    ∃ d, clippedCyclicTruncation o ho m hm (x+y) -
      (clippedCyclicTruncation o ho m hm x + clippedCyclicTruncation o ho m hm y) = m • d := by
  suffices e : quotientMod _ m (clippedCyclicTruncation o ho m hm (x+y)) =
      quotientMod _ m (clippedCyclicTruncation o ho m hm x + clippedCyclicTruncation o ho m hm y) by
    obtain ⟨d,hd⟩ := quotientMod_eq_iff.mp e
    exact ⟨d,hd.symm⟩
  rw [map_add,clippedCyclicTruncation_rep,clippedCyclicTruncation_rep,clippedCyclicTruncation_rep,map_add]

def freeTruncation {X : Type*} (m : ℕ) (hm : 0 < m) (x : FactorialCompletion X) : X →₀ ℤ :=
  (reduce X m hm x).mapRange (fun a => (a.val : ℤ)) (by simp)

theorem freeTruncation_residue {X : Type*} (m : ℕ) (hm : 0 < m) (x : FactorialCompletion X) :
    integerResidues X m (freeTruncation m hm x) = reduce X m hm x := by
  let : NeZero m := ⟨hm.ne'⟩
  ext i
  rw [integerResidues_apply]
  change (((ZMod.val (reduce X m hm x i) : ℤ) : ZMod m)) = _
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem freeTruncation_refines {X : Type*} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n)
    (x : FactorialCompletion X) : ∃ d, freeTruncation m hm x - freeTruncation n hn x = m • d := by
  have e : integerResidues X m (freeTruncation m hm x - freeTruncation n hn x) = 0 := by
    rw [map_sub,freeTruncation_residue,← integerResidues_reduce h,freeTruncation_residue,
      reduce_mod_of_dvd hm hn h,sub_self]
  have he := (integerResidues_ker X m) ▸ (AddMonoidHom.mem_ker.mpr e)
  obtain ⟨d,hd⟩ := he
  exact ⟨d,hd.symm⟩

theorem freeTruncation_add {X : Type*} (m : ℕ) (hm : 0 < m) (x y : FactorialCompletion X) :
    ∃ d, freeTruncation m hm (x+y) - (freeTruncation m hm x+freeTruncation m hm y) = m • d := by
  have e : integerResidues X m (freeTruncation m hm (x+y) -
      (freeTruncation m hm x+freeTruncation m hm y)) = 0 := by
    rw [map_sub,map_add,freeTruncation_residue,freeTruncation_residue,freeTruncation_residue,map_add,sub_self]
  have he := (integerResidues_ker X m) ▸ (AddMonoidHom.mem_ker.mpr e)
  obtain ⟨d,hd⟩ := he
  exact ⟨d,hd.symm⟩

theorem freeTruncation_measurable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X]
    [StandardBorelSpace X] (hX : MeasurableSet {p : X×X | p.1<p.2}) (m : ℕ) (hm : 0 < m) :
    Measurable (freeTruncation m hm : FactorialCompletion X → X →₀ ℤ) :=
  (finsupp_mapRange_measurable hX (fun a : ZMod m => (a.val : ℤ)) (by simp)
    (measurable_of_countable _)).comp (reduce_measurable hX m hm)

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.clippedCyclicTruncation_refines
#print axioms InvariantsUniversality.BorelTensors.freeTruncation_measurable
