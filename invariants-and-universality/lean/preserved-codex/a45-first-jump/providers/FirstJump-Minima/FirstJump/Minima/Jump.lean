import FirstJump.Minima.Compact

/-! The lower tape of a least path and the relative c.e. completeness theorem. -/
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

/-- The strict lower cuts of the finite prefix integers. This coding
distinguishes both binary representations of a dyadic scalar. -/
def lowerTape (m : Tape) : Tape := fun p => decide (p.unpair.2 < num m p.unpair.1)

theorem lowerTape_semi (c : EffectivelyClosed y K) (u : m ∈ K)
    (l : ∀ z ∈ K, LexLE m z) :
    Semi (tapeOracle y) (fun p => lowerTape m p = true) := by
  have d := c.semi_disjoint (P:=fun i w => num w i.unpair.1 ≤ i.unpair.2)
    .left (fun _ _ _ v a => (num_eq v).symm.le.trans a)
    (Check.le (num_num (fun _ => .right) (fun _ => projL .left) _) (projR .left))
  apply d.congr
  intro i
  rw [lowerTape,decide_eq_true_eq]
  exact ⟨fun h => lt_of_not_ge (h m u),
    fun h z hz => (lt_of_lt_of_le h (lex_iff.mp (l z hz) _)).not_ge⟩

theorem reads_num (m : Tape) : R (tapeOracle m) (num m) :=
  loop (fun _ => num m) (fun _ n v => 2*v + tapeNat m n) .zero
    (.sum (product (.const 2) (projR .right)) (lookup (projL .right)))
    (fun _ _ => rfl) .id .id

theorem lower_le (m : Tape) : ActualTuringLe (lowerTape m) m := by
  have d := Check.lt .right ((reads_num m).comp .left)
  change R (tapeOracle m) (tapeNat (lowerTape m))
  unfold Check at d
  convert d using 1
  funext p
  by_cases h : p.unpair.2 < num m p.unpair.1 <;> simp [lowerTape,tapeNat,h,flag]

theorem le_lower (m : Tape) : ActualTuringLe m (lowerTape m) := by
  let F (i j : ℕ) := tapeNat (lowerTape m) (Nat.pair i j) = 0
  have h (i j : ℕ) : F i j ↔ num m i ≤ j := by
    simp [F,lowerTape,tapeNat]
  have d : Check (tapeOracle (lowerTape m)) (fun p => F p.unpair.1 p.unpair.2) :=
    Check.eq (lookup (.pair .left .right)) (.const 0)
  have r : R (tapeOracle (lowerTape m)) (num m) :=
    least_output (F:=F) d (fun i => (h i _).mpr le_rfl) (fun i j => (h i j).mp)
  have g : R (tapeOracle (lowerTape m)) (fun i => num m (i+1) % 2) :=
    .comp (.modConst (by decide)) (r.comp (.sum .id (.const 1)))
  have q : (fun i => num m (i+1) % 2) = tapeNat m := by
    funext i
    rw [num]
    have := bit_le_one m i
    omega
  rw [q] at g
  exact g

theorem semi_join (h : Semi (tapeOracle y) (fun i => x i = true)) :
    Semi (tapeOracle y) (fun i => join (y,x) i = true) := by
  have d : R (tapeOracle y) (fun i => i / 2) := .divideConst (by decide)
  have t : Check (tapeOracle y) (fun i => i % 2 = 0) := Check.eq (.modConst (by decide)) (.const 0)
  apply ((semi_check (t.and (Check.eq (lookup d) (.const 1)))).or
    ((semi_check t.not).and (h.sub d))).congr
  intro i
  by_cases u : i % 2 = 0 <;> simp [join,u,tapeNat]

theorem least_degreeCE (c : EffectivelyClosed y K) (u : m ∈ K)
    (l : ∀ z ∈ K, LexLE m z) : RR.DegreeCE y (join (y,m)) := by
  obtain ⟨e,he⟩ := (RR.Prediction.semi_iff y _).mp (semi_join (lowerTape_semi c u l))
  refine ⟨e,?_⟩
  rw [he]
  exact (actualDegree_eq_iff _ _).mpr
    ⟨join_mono (ActualTuringLe.refl _) (lower_le m),
     join_mono (ActualTuringLe.refl _) (le_lower m)⟩

/-- The completeness proof in RR.Jump already implements the missed-level
argument with actual diagonal programs. Its c.e. representative here is the
join of the base with the finite cuts, computed above. -/
theorem RandomMinimum.jump (h : RandomMinimum y m) :
    actualDegree (join (y,m)) = actualDegree (jumpTape y) := by
  obtain ⟨r,K,c,u,l⟩ := h
  exact RR.relative_complete (join_projects y m).1 (least_degreeCE c u l)
    ⟨m,(join_projects y m).2,r⟩

theorem RandomMinimum.le_jump (h : RandomMinimum y m) :
    ActualTuringLe m (jumpTape y) :=
  ActualTuringLe.trans (join_projects y m).2 ((actualDegree_eq_iff _ _).mp h.jump).1

theorem RandomMinimum.jump_le (h : RandomMinimum y m) :
    ActualTuringLe (jumpTape y) (join (y,m)) :=
  ((actualDegree_eq_iff _ _).mp h.jump).2

end
end FirstJump.Minima
