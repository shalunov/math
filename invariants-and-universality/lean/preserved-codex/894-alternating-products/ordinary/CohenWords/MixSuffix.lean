import CohenWords.Selected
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

variable {η bnd : ℝ} {N : ℕ} {z g : Fin N → Tape}

theorem high_transfer {p q : Tape → Prop} (h : High L w p)
    (t : ∀ y, Fits y w → p y → q y) : High L w q := by
  have s : {y | Fits y w ∧ ¬ q y} ⊆ {y | Fits y w ∧ ¬ p y} :=
    fun y g => ⟨g.1,fun u => g.2 (t y g.1 u)⟩
  exact lt_of_le_of_lt (mul_le_mul_right (measure_mono s) _) h

def missBoth (A X : Tape) (r e f n d w m : ℕ) (k : ℕ) (H : Bin k → Bool) :=
  ¬ Accepted C w (fun g => Accepted L m (suffixTest A (X ⊔ₜ g) r e f n d k H))

theorem mix_bound (A X : Tape) (r e f n d w m : ℕ) (t : Function.Injective z)
    (a : ∀ i, Fits (g i) w ∧ High L m (Problem A (X ⊔ₜ g i) (z i) r e f))
    (u : 0 < η) (v : η ≤ 1) (c : 0 ≤ bnd) (b : η + η ≤ bnd * rate d n) :
    ∀ᶠ k in atTop,
      chance η (missBoth A X r e f n d w m k) ≤ (1-η)^N + 3*bnd := by
  have s := eventually_all.mpr
    (fun i => branch_average n d e f i (a i).2 t u v c b)
  filter_upwards [prior_bound t,s] with k l y
  have o (H : Bin k → Bool) (p : missBoth A X r e f n d w m k H) (i : Fin N) :
      ¬ Accepted L m (suffixTest A (X ⊔ₜ g i) r e f n d k H) :=
    fun h => p ⟨g i,(a i).1,h⟩
  exact (joint_bound u.le v l _ _ o).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => y i).trans (sum_rates N v c)))

theorem mix_suffix (A X : Tape) (r e f n d w m a : ℕ) (q : Tape → Tape → Prop)
    (t : High C w (fun g => High L m (q g)))
    (p : ∀ g y, Fits g w → Fits y m → q g y →
       ∃ z, program X a g = data z ∧ ¬ z ≤ₜ X ∧ Problem A (X ⊔ₜ g) z r e f y)
    (N : ℕ) (u : 0 < η) (v : η ≤ 1) (c : 0 ≤ bnd) (b : η + η ≤ bnd * rate d n) :
    ∀ᶠ k in atTop,
      chance η (missBoth A X r e f n d w m k) ≤ (1-η)^N + 3*bnd := by
  have h (g : Tape) (x : Fits g w) (y : High L m (q g)) :
      ∃ z, program X a g = data z ∧ ¬ z ≤ₜ X := by
    obtain ⟨z,f,_,k⟩ := hit_high (p:=fun _ => True) (l:=L) (w:=m)
      (by
        simp only [Accepted,and_true]
        change fairHaar (win m) < 2 * fairHaar (win m)
        rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness),ENNReal.toReal_mul,
          ENNReal.toReal_ofNat,← measureReal_def]
        linarith [win_pos m]) y (by simp)
    obtain ⟨v,q,r,_⟩ := p g z x f k
    exact ⟨v,q,r⟩
  obtain ⟨z,g,i,s⟩ := many_values (program_given X a) (program_fn X a) t h N
  apply mix_bound A X r e f n d w m (g:=g) i _ u v c b
  intro j
  obtain ⟨x,y,l,_⟩ := s j
  refine ⟨x,high_transfer y ?_⟩
  intro k d o
  obtain ⟨v,h,_,r⟩ := p _ _ x d o
  rwa [data_inj (l.symm.trans h)]

theorem rates_exist (d n : ℕ) (W : List Letter) :
    ∃ (η b : ℝ) (N : ℕ), 0 < η ∧ η ≤ 1 ∧ 0 ≤ b ∧ η+η ≤ b*rate d n ∧
      factor W * ((1-η)^N + 3*b) < 1 := by
  have t := factor_pos W
  let b := 1 / (8 * factor W)
  have c : 0 < b := by unfold b;positivity
  let η := min (1:ℝ) (b * rate d n / 2)
  have u : 0 < η := by unfold η rate; positivity
  have v : η ≤ 1 := min_le_left _ _
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr v) (sub_lt_self (1:ℝ) u)
  obtain ⟨N,s⟩ := (z.eventually (gt_mem_nhds c)).exists
  refine ⟨η,b,N,u,v,c.le,by linarith [show η ≤ b*rate d n/2 from min_le_right _ _],?_⟩
  calc
    _ < factor W * (4*b) := mul_lt_mul_of_pos_left (by linarith) t
    _ < 1 := by
      unfold b
      rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
      linarith

end CohenWords
