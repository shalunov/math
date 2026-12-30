import RR.Pullback
import RR.Binary
import RR.Jump

/-! Relative tests and finite encodings in the ordinary tape model of A.4.3. -/
open Set MeasureTheory Encodable
open Filter hiding join
open scoped ENNReal Classical Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_split split_measurePreserving)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum RR.Transport RR.Binary
namespace FirstJump.Minima
noncomputable section
local notation "R" => ActualTotalRecursiveIn
variable {x y z m : Tape} {K : Set Tape}

/-- One oracle program for the whole family, starting at level zero. -/
def UniformOpen (y : Tape) (U : ℕ → Set Tape) : Prop :=
  ∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle y) f ∧ ∀ n, U n = oracleEnumeratedLevel f n

def EffectivelyClosed (y : Tape) (K : Set Tape) : Prop :=
  ∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle y) f ∧ Kᶜ = oracleEnumeratedLevel f 0

def LexLE (x y : Tape) : Prop :=
  ∀ n, (∀ i < n, x i = y i) → x n ≤ y n

def RandomMinimum (y m : Tape) : Prop :=
  MartinLofRelative y m ∧ ∃ K, EffectivelyClosed y K ∧ m ∈ K ∧ ∀ z ∈ K, LexLE m z

theorem UniformOpen.mono {U : ℕ → Set Tape} (h : UniformOpen x U) (le : ActualTuringLe x y) :
    UniformOpen y U := by
  obtain ⟨f,r,e⟩ := h
  exact ⟨f,recursive_oracle_mono le r,e⟩

theorem UniformOpen.open_level {U : ℕ → Set Tape} (h : UniformOpen y U) (n : ℕ) :
    IsOpen (U n) := by
  obtain ⟨f,_,e⟩ := h
  rw [e]
  exact oracleEnumeratedLevel_open _ _

theorem UniformOpen.misses {U : ℕ → Set Tape} (h : UniformOpen y U)
    (mass : ∀ n, fairHaar (U n) ≤ fairTestBudget n) (rnd : MartinLofRelative y m) :
    ∃ n, m ∉ U n := by
  obtain ⟨f,r,e⟩ := h
  simp only [e] at mass ⊢
  exact rnd f r mass

theorem EffectivelyClosed.isClosed (h : EffectivelyClosed y K) : IsClosed K := by
  obtain ⟨f,_,e⟩ := h
  rw [← isOpen_compl_iff,e]
  exact oracleEnumeratedLevel_open _ _

theorem EffectivelyClosed.mono (h : EffectivelyClosed x K) (le : ActualTuringLe x y) :
    EffectivelyClosed y K := by
  obtain ⟨f,r,e⟩ := h
  exact ⟨f,recursive_oracle_mono le r,e⟩

theorem EffectivelyClosed.stages (h : EffectivelyClosed y K) :
    ∃ e : ℕ, Kᶜ = ⋃ s, (stage y e 0 s).carrier := by
  obtain ⟨f,hf,hK⟩ := h
  obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat y) hf
  exact ⟨tag c,hK.trans (stages_exact _ _ _).symm⟩

theorem least_output {O : Set (ℕ →. ℕ)} {F : ℕ → ℕ → Prop} {f : ℕ → ℕ}
    (d : Check O (fun p => F p.unpair.1 p.unpair.2))
    (sat : ∀ i, F i (f i)) (low : ∀ i v, F i v → f i ≤ v) : R O f := by
  have ex (i : ℕ) : ∃ v, F i v := ⟨_,sat i⟩
  have e : f = fun i => Nat.find (ex i) := funext fun i =>
    le_antisymm (low i _ (Nat.find_spec (ex i))) (Nat.find_min' (ex i) (sat i))
  rw [e]
  exact least_checked (F:=F) d ex

theorem finite_clopen {n : ℕ} {P : Tape → Prop} (h : Reads n P) : IsClopen {r | P r} := by
  have e : (tiles n P).carrier = {r | P r} := Set.ext (tiles_mem h)
  rw [← e]
  exact (tiles n P).carrier_clopen

/-- Enumeration operators on a parameter and a tape compile to the book's
partial oracle enumerators. The parameter need only be c.e. in the oracle. -/
theorem enumerate_event {P : Record → ℕ → Prop} {A : Record} {O : Set (ℕ →. ℕ)}
    (h : Test P) (a : CE O (fun _ => A)) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn O f ∧ ∀ n, RR.Mass.event P A n = oracleEnumeratedLevel f n := by
  let C (i : ℕ) := columns A (RR.Mass.partialGraph i.unpair.2.testBit i.unpair.1)
  have c : CE O C := by
    unfold CE C columns RR.Mass.partialGraph graph
    simp only [Set.mem_ofPred_eq]
    apply Semi.or
    · exact (semi_check (Check.eq (projL .right) (.const 0))).and
        (a.read .left (projR .right))
    exact semi_check ((Check.eq (projL .right) (.const 1)).and
      ((Check.lt (projL (projR .right)) (projL .left)).and
        (Check.eq (projR (projR .right)) (digit_r (projR .left) (projL (projR .right))))))
  have d : Semi O (fun i => P (C i.unpair.2) i.unpair.1) :=
    (h.2 _ _ c).read .right .left
  obtain ⟨f,r,t⟩ := RR.Prediction.guard d (prefix_r (projR .right) (projL .right))
  refine ⟨f,r,fun n => ?_⟩
  rw [← RR.Mass.cells_union h]
  ext w
  simp only [mem_iUnion,oracleEnumeratedLevel,Set.mem_ofPred_eq,t,Nat.unpair_pair,
    encode_injective.eq_iff]
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨b,_,u⟩ := bit_cover w k
    have v := RR.Mass.cells_read (P:=P) A n k w b.testBit (fun i hi => (u i hi).symm) g
    refine ⟨Nat.pair k b,tapePrefix b.testBit k,⟨?_,?_⟩,?_⟩
    · simpa only [C,Nat.unpair_pair] using (show P (columns A (RR.Mass.partialGraph b.testBit k)) n from v)
    · simp
    rw [rawCylinder_at]
    exact PiNat.mem_cylinder_iff.mpr (fun i hi => (u i hi).symm)
  rintro ⟨i,_,⟨g,rfl⟩,e⟩
  rw [rawCylinder_at] at e
  exact ⟨i.unpair.1,RR.Mass.cells_read (P:=P) A n _ i.unpair.2.testBit w
    (fun j hj => (PiNat.mem_cylinder_iff.mp e j hj).symm) g⟩

theorem event_uniform {P : Record → ℕ → Prop} {A : Record}
    (h : Test P) (a : CE (tapeOracle y) (fun _ => A)) :
    UniformOpen y (RR.Mass.event P A) :=
  enumerate_event h a

theorem universal_uniform (y : Tape) : UniformOpen y (RR.Universal.level y) := by
  have e : RR.Universal.level y = RR.Mass.event RR.Universal.raw (graph y) :=
    funext fun n => Set.ext fun w => (RR.Universal.raw_exact y w n).symm
  rw [e]
  exact event_uniform RR.Universal.raw_test (graph_ce y)

theorem universal_iff : MartinLofRelative y m ↔ ∃ n, m ∉ RR.Universal.level y n :=
  ⟨(universal_uniform y).misses (RR.Universal.level_mass y),
   fun ⟨_,h⟩ => RR.Universal.avoid h⟩

theorem universal_closed (y : Tape) : EffectivelyClosed y (RR.Universal.level y 0)ᶜ := by
  obtain ⟨f,h,e⟩ := universal_uniform y
  exact ⟨f,h,(compl_compl _).trans (e 0)⟩

theorem universal_nonempty (y : Tape) : (RR.Universal.level y 0)ᶜ.Nonempty := by
  by_contra h
  have u : RR.Universal.level y 0 = univ := Set.eq_univ_of_forall fun w =>
    Classical.byContradiction fun a => h ⟨w,a⟩
  have t := RR.Universal.level_mass y 0
  rw [u,measure_univ,fairTestBudget,pow_one] at t
  exact (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2)).not_ge t

end
end FirstJump.Minima
