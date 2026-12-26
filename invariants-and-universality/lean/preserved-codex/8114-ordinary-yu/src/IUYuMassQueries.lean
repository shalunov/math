import IUYuStageNames

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

local notation "R" => ActualTotalRecursiveIn
variable {x : Tape} {F : ℕ → ℕ → Prop}

/-- One domain query decides the existence of a successful numerical stage. -/
theorem jump_ex (h : Check (tapeOracle x) (fun k => F k.unpair.1 k.unpair.2)) :
    Check (tapeOracle (jumpTape x)) (fun i => ∃ j, F i j) := by
  let f := fun k : ℕ => Part.some (flag (¬ F k.unpair.1 k.unpair.2))
  let g : ℕ →. ℕ := fun i => Nat.rfind fun j => (fun m => decide (m = 0)) <$> f (Nat.pair i j)
  have hg : Nat.RecursiveIn (tapeOracle x) g := .rfind h.not
  obtain ⟨e,he⟩ := jumpTape_universal x hg
  have hd (i : ℕ) : (g i).Dom ↔ ∃ j, F i j := by
    refine Iff.trans (Nat.rfind_dom (p:=fun j => (fun m => decide (m = 0)) <$> f (Nat.pair i j))) ?_
    simp [f,flag,Functor.map]
  have hr : R (tapeOracle (jumpTape x)) (tapeNat (jumpTape x)) := ActualTuringLe.refl _
  have hq := hr.comp ((stackQuery_recursive _).comp (ActualTotalRecursiveIn.pair (.const e) .id))
  apply (Check.eq hq (.const 1)).congr
  intro i
  rw [← hd, ← he]
  simp [tapeNat]

theorem least_checked {O : Set (ℕ →. ℕ)}
    (h : Check O (fun k => F k.unpair.1 k.unpair.2)) (ex : ∀ i, ∃ j, F i j) :
    R O (fun i => Nat.find (ex i)) := by
  let T := fun i j => flag (¬ F i j)
  have ht (i j) : T i j = 0 ↔ F i j := by simp [T,flag]
  have hT (i) : ∃ j, T i j = 0 := by simpa only [ht] using ex i
  have e (i) : Nat.find (ex i) = Nat.find (hT i) :=
    le_antisymm (Nat.find_min' (ex i) ((ht _ _).mp (Nat.find_spec (hT i))))
      (Nat.find_min' (hT i) ((ht _ _).mpr (Nat.find_spec (ex i))))
  simp_rw [e]
  exact least_witness_recursive T h.not hT

def units (n : ℕ) : ℕ := 8 * 4^(n+1)
theorem units_eq (n : ℕ) : (units n : ℝ) = splitScale n := by
  unfold units splitScale
  push_cast
  rfl

theorem positive_scale (n : ℕ) : 0 < splitScale n := by unfold splitScale; positivity

/-- Upper cuts of the mass are universal numerical comparisons of the
    finite cell counts, with no test-legality or total-program assumption. -/
theorem mass_cut (x : Tape) (e l i k : ℕ) :
    fairHaar.real (⋃ n, (stage x e l n).carrier) ≤ (k : ℝ) / splitScale i ↔
      ¬ ∃ j, k * units j < stageDigit x e l j * units i := by
  have ht (j : ℕ) : fairHaar.real (stage x e l j).carrier ≤ (k : ℝ) / splitScale i ↔
      ¬ k * units j < stageDigit x e l j * units i := by
    rw [← stageDigit_exact,div_le_div_iff₀ (positive_scale j) (positive_scale i),not_lt,
      ← units_eq, ← units_eq]
    norm_cast
  constructor
  · intro h
    rintro ⟨j,hj⟩
    exact (ht j).mp ((measureReal_mono (subset_iUnion (fun n => (stage x e l n).carrier) j)).trans h) hj
  · intro h
    have hm := tendsto_measure_iUnion_atTop (μ:=fairHaar) (stage_mono x e l)
    exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hm)
      (Filter.Eventually.of_forall fun j => (ht j).mpr (fun hj => h ⟨j,hj⟩))

theorem upper_from_cells (x : Tape) (e l : ℕ) :
    UpperName (jumpTape x) (⋃ n, (stage x e l n).carrier) := by
  let V := ⋃ n, (stage x e l n).carrier
  let F := fun p j : ℕ => p.unpair.2 * units j < stageDigit x e l j * units p.unpair.1
  have ht : Check (tapeOracle x) (fun k => F k.unpair.1 k.unpair.2) :=
    .lt (product (projR .left) (scaleNat .right))
      (product ((stageDigit_r x e l).comp .right) (scaleNat (projL .left)))
  let G := fun i k : ℕ => fairHaar.real V ≤ (k : ℝ) / splitScale i
  have hg : Check (tapeOracle (jumpTape x)) (fun p => G p.unpair.1 p.unpair.2) :=
    (jump_ex (F:=F) ht).not.congr fun _ => (mass_cut _ _ _ _ _).symm
  have h (i : ℕ) : ∃ k, G i k := by
    refine ⟨units i, ?_⟩
    unfold G
    rw [units_eq,div_self (positive_scale i).ne']
    simp
  refine ⟨_,least_checked (F:=G) hg h,fun i => ⟨Nat.find_spec (h i),?_⟩⟩
  generalize hn : Nat.find (h i) = n
  cases n with
  | zero =>
    rw [Nat.cast_zero,zero_div]
    exact add_nonneg measureReal_nonneg (one_div_pos.mpr (positive_scale i)).le
  | succ n =>
    have hlt : n < Nat.find (h i) := by omega
    have hprev : (n : ℝ) / splitScale i < fairHaar.real V :=
      lt_of_not_ge (Nat.find_min (h i) hlt)
    rw [Nat.cast_succ,add_div]
    exact add_le_add_left hprev.le _

theorem oracle_jump_upper (x : Tape) (p : ℕ →. ℕ) (hp : Nat.RecursiveIn (tapeOracle x) p)
    (l : ℕ) : UpperName (jumpTape x) (oracleEnumeratedLevel p l) := by
  obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat x) hp
  rw [← stages_exact]
  exact upper_from_cells _ _ _

theorem real_jump_mass : JumpMassInput := fun x p hp => oracle_jump_upper x p hp 0

theorem oracle_effective_on_jump (x : Tape) (p : ℕ →. ℕ)
    (hp : Nat.RecursiveIn (tapeOracle x) p) (l : ℕ) :
    EffectiveOpen (jumpTape x) (oracleEnumeratedLevel p l) :=
  combine_names (le_jumpTape x) (ActualTuringLe.refl _) (oracle_stage_names x p hp l)
    (oracle_jump_upper x p hp l)

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
