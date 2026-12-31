import CohenWords.CatSuffix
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

variable {q : Tape → Prop}
theorem win_pos (w : ℕ) : 0 < fairHaar.real (win w) := by rw [win_mass]; positivity

theorem heavy_subset (h : High L w q) {U : ℕ → Set Tape} (b : Monotone U)
    (s : ∀ n, U n ⊆ win w) (m : ∀ n, MeasurableSet (U n))
    (t : ∀ y, Fits y w → q y → ∃ n, y ∈ U n) :
    ∃ n, 5 * fairHaar.real (win w) < 6 * fairHaar.real (U n) := by
  let V := ⋃ n, U n
  have sub : V ⊆ win w := iUnion_subset s
  have d : win w \ V ⊆ {y | Fits y w ∧ ¬ q y} :=
    fun y a => ⟨a.1,fun e => a.2 (mem_iUnion.mpr (t y a.1 e))⟩
  have a : 100 * fairHaar (win w \ V) < fairHaar (win w) :=
    lt_of_le_of_lt (mul_le_mul_right (measure_mono d) _) h
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _),ENNReal.toReal_mul,
    ← measureReal_def,← measureReal_def,measureReal_sdiff sub (MeasurableSet.iUnion m)] at a
  norm_num at a
  have e : 5/6 * fairHaar.real (win w) < fairHaar.real V := by linarith [win_pos w]
  have v := (ENNReal.tendsto_toReal (measure_ne_top fairHaar V)).comp
    (tendsto_measure_iUnion_atTop (μ:=fairHaar) b)
  obtain ⟨n,u⟩ := (v.eventually (lt_mem_nhds e)).exists
  change 5/6 * fairHaar.real (win w) < fairHaar.real (U n) at u
  exact ⟨n,by linarith⟩

theorem usable (h : High L w q) (p : ℕ → Tape → Prop)
    (m : ∀ k, MeasurableSet {x | p k x}) (g : ∀ y, Fits y w → q y → ∀ᶠ k in atTop, p k y) :
    ∃ U, MeasurableSet U ∧ U ⊆ win w ∧
      5 * fairHaar.real (win w) < 6 * fairHaar.real U ∧
      ∀ᶠ k in atTop, ∀ y ∈ U, p k y := by
  let U (n : ℕ) := win w ∩ ⋂ k, ⋂ (_ : n ≤ k), {y | p k y}
  have b : Monotone U := fun _ _ e _ u => ⟨u.1,mem_iInter₂.mpr fun k l =>
    mem_iInter₂.mp u.2 k (e.trans l)⟩
  have s (n) : U n ⊆ win w := inter_subset_left
  have a (n) : MeasurableSet (U n) := (win_open _).measurableSet.inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => m k)
  have t (y) (f : Fits y w) (e : q y) : ∃ n, y ∈ U n := by
    obtain ⟨n,l⟩ := eventually_atTop.mp (g y f e)
    exact ⟨n,f,mem_iInter₂.mpr l⟩
  obtain ⟨n,z⟩ := heavy_subset h b s a t
  exact ⟨U n,a n,s n,z,(eventually_ge_atTop n).mono fun k l _ u => mem_iInter₂.mp u.2 k l⟩

theorem loss_gap {U : Set Tape} {p : Tape → Prop}
    (h : 5 * fairHaar.real (win w) < 6 * fairHaar.real U)
    (s : U ⊆ win w) (v : ¬ Accepted L w p) :
    fairHaar.real (win w) ≤ 3 * fairHaar.real (U ∩ {y | ¬ p y}) := by
  have z : 2 * fairHaar {y | Fits y w ∧ p y} ≤ fairHaar (win w) := le_of_not_gt v
  rw [← ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _),ENNReal.toReal_mul,
    ENNReal.toReal_ofNat,← measureReal_def,← measureReal_def] at z
  have a : U ⊆ (U ∩ {y | ¬ p y}) ∪ {y | Fits y w ∧ p y} := by
    intro y a
    by_cases g : p y
    · exact .inr ⟨s a,g⟩
    exact .inl ⟨a,g⟩
  have d := (measureReal_mono (μ:=fairHaar) a).trans (measureReal_union_le _ _)
  linarith

end CohenWords
