import FirstJump.Minima.Basic

/-! Compactness for the ordinary oracle-open presentation of a closed class. -/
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

theorem bit_le_one (x : Tape) (n : ℕ) : tapeNat x n ≤ 1 := by
  unfold tapeNat
  cases x n <;> decide

theorem prefix_back {n : ℕ} (h : num x (n+1) ≤ num z (n+1)) :
    num x n ≤ num z n := by
  rw [num,num] at h
  have := bit_le_one z n
  omega

theorem prefix_mono {n k : ℕ} (l : n ≤ k) (h : num x k ≤ num z k) :
    num x n ≤ num z n := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih (prefix_back h)

theorem prefix_agree {n : ℕ} (h : num x n = num z n) :
    ∀ i < n, x i = z i := by
  intro i hi
  have p : num x (i+1) = num z (i+1) :=
    le_antisymm (prefix_mono hi h.le) (prefix_mono hi h.ge)
  have q := le_antisymm (prefix_back p.le) (prefix_back p.ge)
  rw [num,num,q,Nat.add_left_cancel_iff] at p
  exact RR.Prediction.same_bit p

theorem lex_iff : LexLE x z ↔ ∀ n, num x n ≤ num z n := by
  constructor
  · intro h n
    induction n with
    | zero => exact le_rfl
    | succ i ih =>
      rw [num,num]
      rcases ih.eq_or_lt with e|l
      · have u := h i (prefix_agree e)
        have v : tapeNat x i ≤ tapeNat z i := by
          unfold tapeNat
          cases a : x i <;> cases b : z i <;> simp_all
          exact (by decide : ¬ true ≤ false) u
        omega
      have := bit_le_one x i
      omega
  intro h i u
  have v := h (i+1)
  rw [num,num,num_eq u,Nat.add_le_add_iff_left] at v
  unfold tapeNat at v
  cases a : x i <;> cases b : z i <;> simp_all

/-- The lexicographic minimum of any nonempty closed tape class. -/
theorem least_of_closed (hc : IsClosed K) (hne : K.Nonempty) :
    ∃ m ∈ K, ∀ z ∈ K, LexLE m z := by
  let A (n : ℕ) := K ∩ {x | ∀ z ∈ K, num x n ≤ num z n}
  have dec (n : ℕ) : A (n+1) ⊆ A n :=
    fun _ h => ⟨h.1,fun z hz => prefix_back (h.2 z hz)⟩
  have ne (n : ℕ) : (A n).Nonempty := by
    obtain ⟨w,hw⟩ := hne
    have e : ∃ i : ℕ, ∃ z ∈ K, num z n = i := ⟨_,w,hw,rfl⟩
    obtain ⟨v,hv,h⟩ := Nat.find_spec e
    exact ⟨v,hv,fun z hz => h.le.trans (Nat.find_min' e ⟨z,hz,rfl⟩)⟩
  have cl (n : ℕ) : IsClosed (A n) := by
    apply hc.inter
    apply (finite_clopen (n:=n) (P:=fun x => ∀ z ∈ K, num x n ≤ num z n) ?_).1
    intro x z h u w hw
    rw [← num_eq h]
    exact u w hw
  obtain ⟨m,hm⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A dec ne (cl 0).isCompact cl
  exact ⟨m,(mem_iInter.mp hm 0).1,fun z hz =>
    lex_iff.mpr fun i => (mem_iInter.mp hm i).2 z hz⟩

theorem exists_randomMinimum (y : Tape) : ∃ m, RandomMinimum y m := by
  have k := universal_closed y
  obtain ⟨m,hm,l⟩ := least_of_closed k.isClosed (universal_nonempty y)
  exact ⟨m,RR.Universal.avoid hm,_,k,hm,l⟩

/-- A finite query about disjointness from a closed class can be
semidecided by inspecting all words at one sufficiently large stage. -/
theorem EffectivelyClosed.semi_disjoint (h : EffectivelyClosed y K)
    {P : ℕ → Tape → Prop} {b : ℕ → ℕ}
    (bound : R (tapeOracle y) b) (reads : ∀ i, Reads (b i) (P i))
    (dec : Check (tapeOracle y) (fun p => P p.unpair.1 p.unpair.2.testBit)) :
    Semi (tapeOracle y) (fun i => ∀ w ∈ K, ¬ P i w) := by
  obtain ⟨e,he⟩ := h.stages
  let T (i s : ℕ) := ∀ d < 2^(b i + s), P i d.testBit → seen y e 0 s d.testBit
  have t : Check (tapeOracle y) (fun p => T p.unpair.1 p.unpair.2) := by
    unfold T
    apply Check.all (twoPow (.sum (bound.comp .left) .right))
    have d := dec.reindex (.pair (projL .left) .right)
    simp only [Nat.unpair_pair] at d
    exact d.imp (seen_r (.const e) (.const 0) (projR .left) .right)
  refine ⟨T,t,fun i => ?_⟩
  constructor
  · intro g
    have sub : {w | P i w} ⊆ ⋃ s, (stage y e 0 s).carrier := by
      rw [← he]
      exact fun w p hw => g w hw p
    obtain ⟨s,hs⟩ := (finite_clopen (reads i)).1.isCompact.elim_directed_cover _
      (fun s => (stage y e 0 s).carrier_clopen.2) sub (stage_mono y e 0).directed_le
    exact ⟨s,fun _ _ p => stage_mem.mp (hs p)⟩
  rintro ⟨s,hs⟩ w hw p
  obtain ⟨d,hd,u⟩ := bit_cover w (b i + s)
  have r := hs d hd (reads i w d.testBit (fun j hj => (u j (by omega)).symm) p)
  have q : w ∈ Kᶜ := by
    rw [he]
    exact mem_iUnion.mpr ⟨s,stage_mem.mpr
      (seen_reads (j:=s) (k:=b i + s) (by omega) _ _ u r)⟩
  exact q hw

theorem EffectivelyClosed.semi_nonextendible (h : EffectivelyClosed y K) :
    Semi (tapeOracle y) (fun i => ∀ w ∈ K,
      ¬ num w i.unpair.1 = num i.unpair.2.testBit i.unpair.1) :=
  h.semi_disjoint (P:=fun i w => num w i.unpair.1 = num i.unpair.2.testBit i.unpair.1)
    .left (fun _ _ _ u a => (num_eq u).symm.trans a)
    (Check.eq (num_num (fun _ => .right) (fun _ => projL .left) _)
      (num_num (fun _ => projR .left) (fun _ => projL .left) _))

theorem EffectivelyClosed.jump_nonextendible (h : EffectivelyClosed y K) :
    Check (tapeOracle (jumpTape y)) (fun i => ∀ w ∈ K,
      ¬ num w i.unpair.1 = num i.unpair.2.testBit i.unpair.1) := by
  obtain ⟨T,d,e⟩ := h.semi_nonextendible
  exact (jump_ex (F:=T) d).congr fun i => (e i).symm

end
end FirstJump.Minima
