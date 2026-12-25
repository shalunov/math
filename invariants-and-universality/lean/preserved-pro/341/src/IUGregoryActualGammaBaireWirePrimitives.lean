import IUGregoryCanonicalRawTarskiTables
import IUGregoryOriginalBaireStock
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe gammaWireX gammaWireY

/-- Each public wire field is one Nat.pair-tagged column of the
same Baire witness. The coordinate of the column never depends
on an external model or on its well-founded part. -/
def gammaWireLane (w : Baire) (lane i : ℕ) : ℕ := w (Nat.pair lane i)

def gammaWirePack (digits : ℕ→ℕ→ℕ) : Baire :=
  fun i=>digits (Nat.unpair i).1 (Nat.unpair i).2

@[simp] theorem gammaWireLane_pack (d : ℕ→ℕ→ℕ) (lane i : ℕ) :
    gammaWireLane (gammaWirePack d) lane i=d lane i := by
  simp only [gammaWireLane,gammaWirePack,Nat.unpair_pair]

theorem gammaWireLane_measurable (lane i : ℕ) :
    Measurable (fun w : Baire=>gammaWireLane w lane i) :=
  measurable_pi_apply (Nat.pair lane i)

/-- A fixed postprocessing operation on the digit of a Baire
coordinate is measurable, without a Borel choice operation. -/
theorem gammaWire_measurable_discrete {Y : Type gammaWireY} [MeasurableSpace Y]
    (f : ℕ→Y) : Measurable f := by
  intro S hS
  have eq : f ⁻¹' S = ⋃ k : ℕ,if f k ∈ S then {k} else ∅ := by
    ext n
    simp only [Set.mem_preimage,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨n,by simp [h]⟩
    · rintro ⟨k,h⟩
      by_cases yes : f k∈S
      · have e : n=k := by simpa only [ite_eq_left yes,Set.mem_singleton_iff] using h
        exact e.symm ▸ yes
      · simp only [ite_eq_right yes,Set.mem_empty_iff_false] at h
  rw [eq]
  exact MeasurableSet.iUnion fun k=>by
    by_cases yes : f k∈S
    · simpa only [ite_eq_left yes] using measurableSet_singleton k
    · simpa only [ite_eq_right yes] using (MeasurableSet.empty : MeasurableSet (∅ : Set ℕ))

def gammaWireBit (n : ℕ) : Bool := decide (n=1)
def gammaWireBitDigit (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem gammaWireBit_bitDigit (b : Bool) : gammaWireBit (gammaWireBitDigit b)=b := by
  cases b <;> rfl

theorem gammaWireBit_measurable (lane i : ℕ) :
    Measurable (fun w : Baire=>gammaWireBit (gammaWireLane w lane i)) :=
  (gammaWire_measurable_discrete gammaWireBit).comp (gammaWireLane_measurable lane i)

noncomputable def gammaWireInstruction (n : ℕ) : ℕ→Instruction n :=
  letI : Nonempty (Instruction n) := ⟨.conjunction⟩
  Classical.choose (exists_surjective_nat (Instruction n))

theorem gammaWireInstruction_surj (n : ℕ) : Surjective (gammaWireInstruction n) := by
  let : Nonempty (Instruction n) := ⟨.conjunction⟩
  exact Classical.choose_spec (exists_surjective_nat (Instruction n))

noncomputable def gammaWireInstructionDigit {n : ℕ} (i : Instruction n) : ℕ :=
  Classical.choose (gammaWireInstruction_surj n i)

@[simp] theorem gammaWireInstruction_read {n : ℕ} (i : Instruction n) :
    gammaWireInstruction n (gammaWireInstructionDigit i)=i :=
  Classical.choose_spec (gammaWireInstruction_surj n i)

def gammaWireTupleDigit {n : ℕ} (t : Fin n→ℕ) : ℕ := Encodable.encode (List.ofFn t)

theorem gammaWireTupleDigit_injective (n : ℕ) : Injective (@gammaWireTupleDigit n) := by
  intro s t eq
  have d := congrArg (Encodable.decode (α:=List ℕ)) eq
  have ds : some (List.ofFn s)=some (List.ofFn t) := by
    simpa only [gammaWireTupleDigit,Encodable.encodek] using d
  exact List.ofFn_injective (Option.some.inj ds)

noncomputable def gammaWireTuple (n k : ℕ) : Fin n→ℕ :=
  if h : ∃ t : Fin n→ℕ,gammaWireTupleDigit t=k then h.choose else fun _=>0

@[simp] theorem gammaWireTuple_read {n : ℕ} (t : Fin n→ℕ) :
    gammaWireTuple n (gammaWireTupleDigit t)=t := by
  have h : ∃ s : Fin n→ℕ,gammaWireTupleDigit s=gammaWireTupleDigit t := ⟨t,rfl⟩
  simp only [gammaWireTuple,dite_eq_left h]
  exact gammaWireTupleDigit_injective n h.choose_spec

def gammaWireTriple (n j t : ℕ) : ℕ := Nat.pair n (Nat.pair j t)

noncomputable def gammaWireTruthDigit (T : RawTruth) (r : ℕ) : ℕ :=
  let ni := Nat.unpair r
  let jt := Nat.unpair ni.2
  gammaWireBitDigit (T ni.1 jt.1 (gammaWireTuple ni.1 jt.2))

noncomputable def gammaWireTapeDigit (T : RelationTape ℕ) (r : ℕ) : ℕ :=
  let ni := Nat.unpair r
  let jt := Nat.unpair ni.2
  if T ni.1 jt.1 (gammaWireTuple ni.1 jt.2) then 1 else 0

@[simp] theorem gammaWireTruthDigit_exact (T : RawTruth) (n j : ℕ) (t : Fin n→ℕ) :
    gammaWireBit (gammaWireTruthDigit T (gammaWireTriple n j (gammaWireTupleDigit t)))=T n j t := by
  unfold gammaWireTruthDigit gammaWireTriple
  rw [Nat.unpair_pair]
  simp only [Nat.unpair_pair,gammaWireTuple_read,gammaWireBit_bitDigit]

@[simp] theorem gammaWireTapeDigit_exact (T : RelationTape ℕ) (n j : ℕ) (t : Fin n→ℕ) :
    (gammaWireTapeDigit T (gammaWireTriple n j (gammaWireTupleDigit t))=1)↔T n j t := by
  unfold gammaWireTapeDigit gammaWireTriple
  rw [Nat.unpair_pair]
  simp only [Nat.unpair_pair,gammaWireTuple_read]
  by_cases h : T n j t <;> simp [h]

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.gammaWireLane_pack
#print axioms InvariantsUniversality.GregoryFragment.gammaWireTapeDigit_exact
