import CohenWords.Density
import CohenWords.Decode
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
set_option maxHeartbeats 320000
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

variable {p : List Tape → Prop}
theorem high_meas {S : Set Tape} (s : MeasurableSet S) (l : Letter) (w : ℕ) :
    MeasurableSet {x | High l w (fun y => x ⊔ₜ y ∈ S)} := by
  cases l with
  | C =>
    have u := (nonmeager_meas _ s.compl w).compl
    rw [show {x | High C w (fun y => x ⊔ₜ y ∈ S)} =
      {x | Nonmeager w {y | x ⊔ₜ y ∈ Sᶜ}}ᶜ by
        ext x; simp only [High,Nonmeager,mem_compl_iff,mem_ofPred_eq,not_not]]
    exact u
  | L =>
    have s' : MeasurableSet {p : Tape × Tape | Fits p.2 w ∧ p.1 ⊔ₜ p.2 ∉ S} :=
      ((win_open w).measurableSet.preimage measurable_snd).inter (s.compl.preimage join_continuous.measurable)
    have m : Measurable (fun x : Tape => fairHaar {y | Fits y w ∧ x ⊔ₜ y ∉ S}) := by
      have k := measurable_measure_prodMk_left (ν:=fairHaar) s'
      simp only [Set.preimage,mem_ofPred_eq] at k
      exact k
    simp only [High]
    exact measurableSet_lt ((measurable_const (a:=(100:ℝ≥0∞))).mul m)
      (measurable_const (a:=fairHaar (win w)))

theorem no_high {S : Set Tape} (s : MeasurableSet S) (l : Letter)
    (h : ∀ w, ¬ High l w (fun y => y ∈ S)) : ∀ᶠ y in Sample l, y ∉ S := by
  cases l with
  | C => exact category_local s h
  | L => exact measure_local s h

theorem Full.all {W : List Letter} {p : List Tape → ℕ → Prop}
    (h : ∀ i, Full W (fun xs => p xs i)) : Full W (fun xs => ∀ i, p xs i) := by
  induction W generalizing p with
  | nil => exact h
  | cons l W ih =>
    simp only [Full] at h ⊢
    have : CountableInterFilter (Sample l) := by
      cases l <;> simp only [Sample] <;> infer_instance
    exact (ih (p:=fun xs i => ∀ᶠ y in Sample l, p (y::xs) i) h).mono
      fun _ v => eventually_countable_forall.mpr v

def Regular (A : Tape) (W : List Letter) (p : List Tape → Prop) :=
  ∃ S : Set Tape, MeasurableSet S ∧
    ∀ xs, xs.length = W.length → (p xs ↔ bank A xs ∈ S)

theorem high_congr {l : Letter} {q h : Tape → Prop} (e : ∀ y, q y ↔ h y) :
    High l w q ↔ High l w h := by rw [show q = h from funext fun y => propext (e y)]

/-- Localization from the inside out. At a final variable the countably
many possible localizations are all Borel in the earlier tuple. -/
theorem localized {W : List Letter} (m : Regular A W p)
    (h : ∀ d, ¬ LocalHigh W d p) : Full W (fun xs => ¬ p xs) := by
  induction W generalizing p with
  | nil => exact h 0
  | cons l W ih =>
    obtain ⟨S,s,y⟩ := m
    let Q (xs : List Tape) (w : ℕ) := High l w (fun z => p (z::xs))
    have q (w) : Regular A W (fun xs => Q xs w) :=
      ⟨_,high_meas s l w,fun xs t => high_congr fun z => y _ (congrArg Nat.succ t)⟩
    have f (w) : Full W (fun xs => ¬ Q xs w) := by
      refine ih (q w) (fun d => ?_)
      have t := h (Nat.pair w d)
      simp only [LocalHigh,Nat.unpair_pair] at t
      exact t
    apply ((sized W).inter (Full.all (p:=fun xs i => ¬ Q xs i) f)).mono
    rintro xs ⟨t,v⟩
    have u : MeasurableSet {z | p (z::xs)} := by
      rw [show {z | p (z::xs)} = {z | bank A xs ⊔ₜ z ∈ S} from
        Set.ext fun _ => y _ (congrArg Nat.succ t)]
      exact s.preimage (join_continuous.comp (continuous_const.prodMk continuous_id)).measurable
    exact no_high u l v

end CohenWords
