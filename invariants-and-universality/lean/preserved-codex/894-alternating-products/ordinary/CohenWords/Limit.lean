import CohenWords.Threshold
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}

theorem vote_right (r k m : ℕ) (u : fairTestBudget m < fairHaar (forever r X Z)) (i : ℕ) :
    vote r k m X Z i (tapeNat Z i) := by
  apply u.trans_le
  apply measure_mono
  intro y v
  have g (b) := (atom_iff _ b X y Z).mp (mem_iInter.mp v b)
  simp only [Match,Nat.unpair_pair,mem_ofPred_eq]
  exact ⟨g k,g (i+1) i (Nat.lt_succ_self _)⟩

theorem vote_sound (r k m : ℕ) {i v : ℕ}
    (l : fairHaar (inBin r X Z k) < fairHaar (forever r X Z) + fairTestBudget m)
    (p : vote r k m X Z i v) : v = tapeNat Z i := by
  by_contra t
  let E := {y | Match r k Z (X ⊔ₜ y) (Nat.pair i v)}
  have u : MeasurableSet E :=
    (((match_open r k Z X).topology (Nat.pair i v)).preimage
      (join_continuous.comp (continuous_const.prodMk continuous_id))).measurableSet
  have d : Disjoint (forever r X Z) E := by
    apply Set.disjoint_left.mpr
    intro y q b
    have e := (atom_iff r (i+1) X y Z).mp (mem_iInter.mp q (i+1)) i (Nat.lt_succ_self _)
    have g : program X r y i v := by simpa only [program,Nat.unpair_pair] using b.2
    exact t (program_fn X r y _ _ _ g e)
  have b : (forever r X Z ∪ E) ⊆ inBin r X Z k :=
    union_subset (iInter_subset _ k) (fun y g => (atom_iff _ _ _ _ _).mpr g.1)
  have s := measure_mono (μ:=fairHaar) b
  rw [measure_union d u] at s
  exact l.not_ge ((add_le_add le_rfl (le_of_lt p)).trans s)

/-- Positive full output mass computes the output. Only a finite mask and
a dyadic threshold are built into this nonuniform oracle program. -/
theorem atom_computes (r : ℕ) (u : 0 < fairHaar (forever r X Z)) : Z ≤ₜ X := by
  have t := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2:ℝ≥0∞)⁻¹ < 1 from ENNReal.inv_lt_one.mpr (by norm_num))
  obtain ⟨m,h⟩ := ((t.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds u)).exists
  have f : fairTestBudget m ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))
  have q := ENNReal.lt_add_right (measure_ne_top fairHaar (forever r X Z)) f
  obtain ⟨k,a⟩ := ((inBin_limit r X Z).eventually (gt_mem_nhds q)).exists
  obtain ⟨b,d,e⟩ := Semi.choose (P:=vote r k m X Z) (votes _ _ _ _ _)
    (fun i => ⟨_,vote_right r k m h i⟩)
  have z : b = tapeNat Z := funext fun i => vote_sound r k m a (e i)
  rw [z] at d
  exact d

theorem atom_vanish (r : ℕ) (h : ¬ Z ≤ₜ X) :
    Tendsto (fun k => fairHaar.real (Atom r X (addr k Z))) atTop (nhds 0) := by
  have d : fairHaar (forever r X Z) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt fun u => h (atom_computes r u))
  have t := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (inBin_limit r X Z)
  rw [d,ENNReal.toReal_zero] at t
  exact t

/-- A pointwise loss bound valid eventually for every first-hit order,
uniformly in the earlier off-set and the threshold. -/
theorem eventual_loss (r : ℕ) (h : ¬ Z ≤ₜ X) {ε η : ℝ}
    (t : 0 < ε) (u : 0 ≤ η) (v : η ≤ 1) :
    ∀ᶠ k in atTop, ∀ (off : Finset (Bin k)), addr k Z ∉ off → ∀ b : ℝ,
      chance η (fun H => first off (addr k Z) H ∧ b ≤ cost r X H) * b ≤
        chance η (first off (addr k Z)) * (ε + η) := by
  filter_upwards [(atom_vanish r h).eventually (gt_mem_nhds t)] with k g off s b
  apply (first_loss s u v r X b).trans
  apply mul_le_mul_of_nonneg_left (add_le_add g.le le_rfl)
  rw [first_prob s]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr v) _) u

end CohenWords
