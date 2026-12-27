import IUTorus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Late choices of the rational rotation parameter, simultaneously across a finite stage. -/
noncomputable section
open Filter Function Topology Set
open scoped ContDiff
namespace ToralAbC

structure Angle where
  p : ℕ
  q : ℕ
  pos : 0 < q
  reduced : Nat.Coprime p q

def Angle.val (a : Angle) := (a.p : ℝ) / a.q
abbrev Pos := {n : ℕ // 0 < n}

/-- Equations (4.2)–(4.4), with p' and q' kept reduced without cancellation. -/
def Angle.advance (a : Angle) (k l : Pos) : Angle where
  p := 1 + (k.val*l.val*a.q) * a.p
  q := k.val*l.val*a.q*a.q
  pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos k.property l.property) a.pos) a.pos
  reduced := by
    have hc := (Nat.coprime_add_mul_left_left 1 (k.val*l.val*a.q) a.p).mpr
      (Nat.coprime_one_left _)
    exact hc.mul_right (hc.of_dvd_right (dvd_mul_left _ _))

def perturbed (a : Angle) (k : Pos) (l : ℕ) : ℝ :=
  a.val + 1 / ((k.val : ℝ) * l * a.q ^ 2)

theorem Angle.advance_val (a : Angle) (k l : Pos) :
    (a.advance k l).val = perturbed a k l.val := by
  have hp := a.pos
  have hk := k.property
  have hl := l.property
  unfold perturbed Angle.val
  simp only [Angle.advance, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem perturbed_tendsto (a : Angle) (k : Pos) :
    Tendsto (perturbed a k) atTop (𝓝 a.val) := by
  have hk : (0 : ℝ) < k.val := Nat.cast_pos.mpr k.property
  have hq : (0 : ℝ) < a.q := Nat.cast_pos.mpr a.pos
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hk).atTop_mul_const
    (pow_pos hq 2)
  unfold perturbed
  simpa only [one_div,add_zero, Pi.inv_apply] using
    (tendsto_const_nhds (x := a.val)).add ht.inv_tendsto_atTop

def Respects (a : Angle) (h : Lift) := Function.Commute h.up (shift (1 / (a.q : ℝ)))

theorem shift_add (s t : ℝ) (x : V) : shift (s+t) x = shift s (shift t x) := by
  ext <;> simp [shift]; ring

theorem Respects.comm {a : Angle} {h : Lift} (hc : Respects a h) :
    Function.Commute h.up (shift a.val) := by
  have aux (p : ℕ) : Function.Commute h.up (shift ((p : ℝ)/a.q)) := by
    induction p with
    | zero => intro x; simp [shift, show ((0,0) : V) = 0 from rfl]
    | succ p ih =>
      intro x
      rw [Nat.cast_succ, add_div, add_comm,shift_add, hc _,ih _,shift_add]
  exact aux a.p

theorem Respects.neg {a : Angle} {h : Lift} (hc : Respects a h) :
    Function.Commute h.up (shift (-a.val)) := by
  intro x
  apply (rotation a.val).left.injective
  change shift a.val (h.up (shift (-a.val) x)) = shift a.val (shift (-a.val) (h.up x))
  rw [← hc.comm _, ← shift_add, ← shift_add, add_neg_cancel]
  simp [shift, show ((0,0) : V) = 0 from rfl]

theorem conjugate_eq (H h : Lift) (a : Angle) (hc : Respects a h) :
    (conjugate (H.comp h) a.val).up = (conjugate H a.val).up ∧
    (conjugate (H.comp h) a.val).rev = (conjugate H a.val).rev := by
  constructor
  · funext x
    change H.up (h.up (shift a.val (h.rev (H.rev x)))) = H.up (shift a.val (H.rev x))
    rw [hc.comm _,h.right]
  · funext x
    change H.up (h.up (shift (-a.val) (h.rev (H.rev x)))) = H.up (shift (-a.val) (H.rev x))
    rw [hc.neg _,h.right]

theorem conjugate_smooth (H : Lift) :
    ContDiff ℝ ∞ (uncurry (fun t => (conjugate H t).up)) ∧
    ContDiff ℝ ∞ (uncurry (fun t => (conjugate H t).rev)) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × V => H.rev p.2) := H.rsmooth.comp contDiff_snd
  exact ⟨H.smooth.comp (h.add (contDiff_fst.prodMk contDiff_const)),
    H.smooth.comp (h.add (contDiff_fst.neg.prodMk contDiff_const))⟩

theorem conjugate_near (H : Lift) (a : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝 a, Both k r (conjugate H t) (conjugate H a) :=
  (parametric k (w := vec) (conjugate_smooth H).1 (fun t => (conjugate H t).deck) hr).and
    (parametric k (w := vec) (conjugate_smooth H).2 (fun t => (conjugate H t).rdeck) hr)

/-- The threshold is chosen after every conjugator, and before choosing the code.
All sufficiently large l work. This includes both inverses and all derivatives up to K. -/
theorem finite_threshold {I : Type} [Finite I] (a : Angle) (H h : I → Lift)
    (hc : ∀ i, Respects a (h i)) (k : Pos) (K : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ l : Pos, N ≤ l.val → ∀ i, Both K r (conjugate (H i) a.val)
      (conjugate ((H i).comp (h i)) (a.advance k l).val) := by
  have hu : ∀ᶠ l in atTop, ∀ i, Both K r
      (conjugate ((H i).comp (h i)) (perturbed a k l))
      (conjugate ((H i).comp (h i)) a.val) :=
    eventually_all.mpr fun i => (perturbed_tendsto a k).eventually (conjugate_near _ _ _ hr)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  refine ⟨N,fun l hl i => ?_⟩
  have h₁ := conjugate_eq (H i) (h i) a (hc i)
  rw [Angle.advance_val, Both, ← h₁.1, ← h₁.2]
  exact ⟨(hN l.val hl i).1.symm, (hN l.val hl i).2.symm⟩

end ToralAbC
