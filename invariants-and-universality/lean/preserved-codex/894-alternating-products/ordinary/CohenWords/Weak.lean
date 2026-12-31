import CohenWords.Piece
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

/-- Numbering the actual cylinder enumerations shows these are countably
many tests, without invoking an ambient descriptive complexity convention. -/
def code (B : Tape) (e : ℕ) : Set Tape :=
  {r | ∀ i, ∃ j, ¬ ∃ w, Fits r w ∧
    Evaluates (tapeNat B) (exprAt e) (Nat.pair (Nat.pair i j) w) 0}

theorem code_exists {E : Set Tape} (h : PiThree B E) : ∃ e, E = code B e := by
  obtain ⟨H,⟨T,t,u⟩,q⟩ := h
  obtain ⟨p,hp,f⟩ := RR.Prediction.guard t .zero
  obtain ⟨e,v⟩ := (tape_evaluator_exact _ _).mp hp
  refine ⟨e,Set.ext fun r => ?_⟩
  simp only [q,u,code,mem_ofPred_eq,v,f,and_true]

theorem weak_conull (B : Tape) : ∀ᵐ r ∂fairHaar, WeakThree B r := by
  have h : ∀ᵐ r ∂fairHaar, ∀ e, fairHaar (code B e) = 0 → r ∉ code B e := by
    apply ae_all_iff.mpr
    intro i
    by_cases u : fairHaar (code B i) = 0
    · exact (ae_iff.mpr (show fairHaar {r | ¬ r ∉ code B i} = 0 from by simpa using u)).mono
        fun _ k _ => k
    exact Eventually.of_forall fun _ a => (u a).elim
  filter_upwards [h] with r t E q a
  obtain ⟨i,rfl⟩ := code_exists q
  exact t i a

theorem WeakThree.random {r : Tape} (h : WeakThree B r) : MartinLofRelative B r := by
  have a := hit_open (given_left (ActualTuringLe.refl B)) (given_right B)
  apply (passes_exact _ _).mp
  intro e
  apply or_iff_not_imp_left.mpr
  intro t
  let E := {s | ∀ l, Hit (data B) (data s) e l}
  have u : PiThree B E := by
    have p := a.sub (.pair (.const e) .id)
    simp only [Nat.unpair_pair] at p
    exact p.sigma.all
  have w : fairHaar E = 0 := by
    rw [over_iff,not_exists] at t
    have l (n : ℕ) : fairHaar E ≤ fairTestBudget n :=
      (measure_mono (fun s (p : ∀ l, Hit (data B) (data s) e l) =>
        (hit_iff _ _ _ n).mp (p n))).trans (le_of_not_gt (t n))
    have d := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (2:ℝ≥0∞)⁻¹ < 1 from ENNReal.inv_lt_one.mpr (by norm_num))
    exact le_antisymm (ge_of_tendsto' (d.comp (tendsto_add_atTop_nat 1)) l) bot_le
  exact not_forall.mp (h E u w)

/-- Fixed-target upgrade, with no genericity assumption on the earlier tuple. -/
theorem fixed_weak (a : A ≤ₜ B) (z : Z ≤ₜ B)
    (l : ∀ᵐ r ∂fairHaar, Recover A B Z r) {r : Tape} (h : WeakThree B r) :
    Recover A B Z r := by
  by_contra t
  have m : fairHaar {r | ¬ Recover A B Z r} = 0 := ae_iff.mp l
  rw [failure_eq] at m
  have g : r ∈ {r | ¬ Recover A B Z r} := t
  rw [failure_eq] at g
  obtain ⟨e,p⟩ := mem_iUnion.mp g
  obtain ⟨f,q⟩ := mem_iUnion.mp p
  obtain ⟨d,s⟩ := mem_iUnion.mp q
  exact h _ (piece_pi a z e f d) (measure_mono_null
    (fun _ k => mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨d,k⟩⟩⟩) m) s

theorem mix_weak_iff (a : A ≤ₜ B) :
    (∀ᵐ r ∂fairHaar, MixEnd A B G r) ↔
      ∀ r, WeakThree (B ⊔ₜ G) r → MixEnd A B G r := by
  constructor
  · intro k r h Z z b
    exact fixed_weak (a.trans (below_l _ _)) z (k.mono fun _ q => q Z z b) h
  intro k
  exact (weak_conull _).mono k

theorem mixed_word_weak (A : Tape) (w : List Letter) :
    MixFull A w ↔ Full w (fun xs => ∀ᶠ g in residual Tape,
      ∀ r, WeakThree (bank A xs ⊔ₜ g) r → MixEnd A (bank A xs) g r) := by
  unfold MixFull
  simp_rw [mix_weak_iff (bank_above A _)]

/-- The single-target implication under the ordinary least-predecessor input.
The input only has to supply the almost-everywhere implication for this G. -/
theorem generic_weak (a : ∀ᵐ r ∂fairHaar, Recover A (A ⊔ₜ G) G r)
    {r : Tape} (h : WeakThree (A ⊔ₜ G) r) :
    Recover A (A ⊔ₜ G) G r :=
  fixed_weak (below_l _ _) (below_r _ _) a h

end CohenWords
