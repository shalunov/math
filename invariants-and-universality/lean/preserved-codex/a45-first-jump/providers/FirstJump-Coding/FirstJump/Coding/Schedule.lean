import FirstJump.Coding.Analytic
import JPCube
import Mathlib.MeasureTheory.Integral.Prod

/-! Global choice of the coding schedule before the input real. -/
open Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Topology Classical
noncomputable section
namespace FirstJump.Coding

abbrev ν := fairHaar.prod fairHaar
abbrev Field := ℕ → Cantor → Lp ℝ 2 ν
abbrev Schedule := ℕ → Block
abbrev State := Cantor × Bool

/-- The column and offset of a cell. -/
def cell (d l : ℕ) (e : Bool) := Nat.pair d (Nat.pair l e.toNat)

def child (d : ℕ) (E : State) (l : ℕ) : Cantor :=
  fun i => if i = cell d l E.2 then true else E.1 i

theorem child_lim (d : ℕ) (E : State) : Tendsto (child d E) atTop (𝓝 E.1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine (tendsto_const_nhds (x := E.1 i)).congr' ?_
  filter_upwards [eventually_gt_atTop i] with l hl
  have h : l ≤ cell d l E.2 :=
    (Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _)
  exact (ite_eq_right (ne_of_lt (hl.trans_le h))).symm

/-- A common read position at each depth permits simultaneous selection
over the parent and the coded bit. The finite set may contain unused states. -/
structure Layer where
  depth : ℕ
  pos : ℕ
  parents : Finset Cantor

def Layer.states (L : Layer) : Finset State := L.parents ×ˢ Finset.univ

def root : Layer := ⟨0, 1, {fun _ => false}⟩

def Layer.advance (L : Layer) (B : Block) : Layer :=
  ⟨L.depth + 1, L.pos + B.width,
   (L.states ×ˢ (Finset.univ : Finset (Word B.width))).image
     (fun p => child L.depth p.1 (B.pick p.2))⟩

def layer (S : Schedule) : ℕ → Layer
  | 0 => root
  | d + 1 => (layer S d).advance (S d)

@[simp] theorem layer_depth (S : Schedule) (d : ℕ) : (layer S d).depth = d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg Nat.succ ih

def pos (S : Schedule) (d : ℕ) := (layer S d).pos

@[simp] theorem pos_zero (S : Schedule) : pos S 0 = 1 := rfl
theorem pos_next (S : Schedule) (d : ℕ) : pos S (d+1) = pos S d + (S d).width := rfl

theorem pos_ge (S : Schedule) (d : ℕ) : d + 1 ≤ pos S d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact Nat.add_le_add ih (S d).positive

theorem pos_mono (S : Schedule) : Monotone (pos S) :=
  monotone_nat_of_le_succ fun d => by rw [pos_next]; exact Nat.le_add_right _ _

def delta (H : Field) (d : ℕ) (B : Block) (n : ℕ) (E : State) : Lp ℝ 2 ν :=
  avg (fun w => H n (child d E (B.pick w))) - H n E.1

theorem delta_ae (H : Field) (d : ℕ) (B : Block) (n : ℕ) (E : State) :
    ∀ᵐ p ∂ν, delta H d B n E p =
      avg (fun w => H n (child d E (B.pick w)) p - H n E.1 p) := by
  let f := fun w => H n (child d E (B.pick w))
  filter_upwards [Lp.coeFn_sub (avg f) (H n E.1), avg_ae f] with p hp ha
  rw [delta, avg_sub_const]
  exact hp.trans (congrArg (fun a => a - H n E.1 p) ha)

def Cost (H : Field) (L : Layer) (B : Block) : Prop :=
  ∀ n, 1 ≤ n → ∑ E ∈ L.states, ‖delta H L.depth B n E‖ ≤ (1/2:ℝ)^L.depth

theorem layer_choice {H : Field} (h : Bounds H) (L : Layer) : ∃ B, Cost H L B := by
  let m := (L.states.card : ℝ)
  let ε := (1/2:ℝ)^L.depth / (m+1)
  have hε : 0 < ε := by unfold ε m; positivity
  obtain ⟨B, hb⟩ := h.sample (fun e : ↥L.states => e.val.1)
    (fun e => child L.depth e.val) (fun _ => child_lim _ _) hε
  refine ⟨B, fun n hn => ?_⟩
  calc
    _ ≤ ∑ _E ∈ L.states, ε := Finset.sum_le_sum fun E he => hb ⟨E, he⟩ n hn
    _ = m * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m+1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    _ = _ := mul_div_cancel₀ _ (by unfold m; positivity)

def Good (H : Field) (S : Schedule) : Prop := ∀ d, Cost H (layer S d) (S d)

/-- The recursion is on finite layers. No tape or varying input occurs in
this choice. -/
theorem schedule_exists {H : Field} (h : Bounds H) : ∃ S, Good H S := by
  choose pick hp using layer_choice h
  let step : Layer → Layer := fun L => L.advance (pick L)
  let S : Schedule := fun d => pick ((step^[d]) root)
  have eq (d : ℕ) : layer S d = (step^[d]) root := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [layer, ih, Function.iterate_succ_apply']
  exact ⟨S, fun d => by rw [eq]; exact hp _⟩

def states (S : Schedule) (d : ℕ) := (layer S d).states

def drift (H : Field) (S : Schedule) (n d : ℕ) (E : State) : ℝ :=
  ∫ p, |delta H d (S d) n E p| ∂ν

theorem Good.drift_le {H : Field} {S : Schedule} (h : Good H S) (d n : ℕ) (hn : 1 ≤ n) :
    ∑ E ∈ states S d, drift H S n d E ≤ (1 / 2 : ℝ)^d := by
  have t := h d n hn
  rw [layer_depth] at t
  exact (Finset.sum_le_sum fun E _ => mean_abs_le (delta H d (S d) n E)).trans t

theorem Good.summable {H : Field} {S : Schedule} (h : Good H S) (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun d => ∑ E ∈ states S d, drift H S n d E) :=
  Summable.of_nonneg_of_le (fun _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
    (fun d => h.drift_le d n hn)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

end FirstJump.Coding
