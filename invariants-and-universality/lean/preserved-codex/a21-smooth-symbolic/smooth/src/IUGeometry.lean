import IURect

/-! Full geometric step for the even-row twisted construction on the standard torus.
The parameter program contains just natural numbers and finite permutations. -/
noncomputable section
open Function Filter Topology Equiv MeasureTheory
namespace ToralAbC

theorem shift_proj (t : ℝ) (x : V) : πT (shift t x) = πT x + ((t:C),0) := by
  ext <;> simp [shift,πT]

theorem Respects.cover_shift {h : Lift} {a : Angle} (hc : Respects a h) (j : ℕ)
    {x y : V} (he : h.torus (πT x) = πT y) :
    h.torus (πT (shift ((j:ℝ)/a.q) x)) = πT (shift ((j:ℝ)/a.q) y) := by
  have hh := hc.integer (j:ℤ) x
  rw [Int.cast_natCast] at hh
  change down h.up _ = _ at he ⊢
  rw [h.deck.covers] at he
  rw [h.deck.covers,hh,shift_proj,shift_proj,he]

variable {A : ℕ → Type} {n : ℕ} {a : Angle} {s : Pos}

/-- Finite one-step information. No maps, estimates, or distribution claims. -/
structure Instruction (A : ℕ → Type) (n : ℕ) (a : Angle) (s : Pos) where
  c : Pos
  mult : s.val ^ 2 ∣ c.val
  rows : Pos
  divides : s.val ∣ rows.val
  even : Even rows.val
  lower : ℕ
  divisor : Pos
  perm : Word A (n+1) → Perm (Fin (Twist.blocks n a.q * c.val) × Fin rows.val)

namespace Instruction
variable (D : Instruction A n a s) (e : Tolerances)

def grid : Grid where
  a := a
  k := ⟨Twist.blocks n a.q * D.c.val,
    Nat.mul_pos (Nat.mul_pos (by positivity) a.pos) D.c.property⟩
  s := D.rows
  ε := min (e.ε n) (1/4)
  pos := lt_min (e.pos n) (by norm_num)

theorem rows_two : 2 ≤ D.rows.val := by
  obtain ⟨j,hj⟩ := D.even
  have := D.rows.property
  omega

theorem cols_two : 2 ≤ Twist.blocks n a.q * D.c.val := by
  have hb : 2 ≤ 2^(n+2) := by
    rw [pow_add]
    have ht : 0 < (2:ℕ)^n := by positivity
    omega
  exact hb.trans ((Nat.le_mul_of_pos_right _ a.pos).trans
    (Nat.le_mul_of_pos_right _ D.c.property))

theorem point_kernel (z : (D.grid e).Box) (u v : ℝ)
    (hu : (D.grid e).inner u) (hv : (D.grid e).inner v) :
    Twist.kernel n a D.rows D.c (D.grid e).ε 0 (z.1.val / D.c.val)
      (z.1.val % D.c.val) z.2.val ((D.grid e).point z u v) := by
  have he : Twist.index n a.q D.c.val 0 (z.1.val / D.c.val) (z.1.val % D.c.val) = z.1.val := by
    unfold Twist.index
    rw [zero_mul,zero_add,mul_comm,Nat.div_add_mod]
  have hw : (D.grid e).width = (Twist.blocks n a.q : ℝ) * D.c.val * a.q := by
    simp only [Grid.width,grid,Nat.cast_mul]
  unfold Twist.kernel
  rw [he,← hw]
  exact (D.grid e).pt_in _ _ hu hv

/-- Physical coordinates on the sheet indexed by i₁ and the cell z of the first
fundamental domain. The complete map moves the sheet according to (4.17), applies
the specified permutation there, and retains the two within-cell coordinates. -/
def Implements (w : Word A (n+1)) (h : Lift) : Prop :=
  Respects a h ∧ ∀ (i₁ : ℕ) (z : (D.grid e).Box) (u v : ℝ),
    (D.grid e).inner u → (D.grid e).inner v →
    h.torus (πT (shift ((i₁:ℝ)/a.q) ((D.grid e).point z u v))) =
      πT (shift (((i₁:ℝ) + Twist.offset n a.q (z.1.val / D.c.val))/a.q)
        ((D.grid e).point (D.perm w z) u v))

theorem realize (w : Word A (n+1)) : ∃ h, D.Implements e w h := by
  obtain ⟨f,hf,F⟩ := Twist.horizontal_twist a D.rows D.c D.rows_two n (D.grid e).pos
  obtain ⟨g,hg,H⟩ := (D.grid e).all_permutations D.cols_two D.even (D.perm w)
  refine ⟨g.comp f,hg.comp hf,?_⟩
  intro i₁ z u v hu hv
  have hi : z.1.val / D.c.val < Twist.blocks n a.q :=
    (Nat.div_lt_iff_lt_mul D.c.property).mpr z.1.isLt
  have hx := F 0 _ _ _ _ hi (Nat.mod_lt _ D.c.property) (D.point_kernel e z u v hu hv)
  rw [add_div,shift_add]
  apply (hg.comp hf).cover_shift i₁
  change down (g.up ∘ f.up) _ = _
  rw [g.deck.down_comp f.deck,comp_apply]
  change g.torus (f.torus _) = _
  rw [hx]
  exact hg.cover_shift _ (H z u v hu hv)

def move (U : Phase A n) (D' : Instruction A n U.a U.s) (e' : Tolerances) : Move U where
  c := D'.c
  mult := D'.mult
  rows := D'.rows
  divides := D'.divides
  lower := D'.lower
  divisor := D'.divisor
  h w := (D'.realize e' w).choose
  commutes w := (D'.realize e' w).choose_spec.1

end Instruction

/-- Numerical choices may use the full list of earlier (k,l,s') parameters. -/
structure Program (A : ℕ → Type) where
  initial : Angle
  initialRows : Pos
  code : ∀ n a s, List (Pos × Pos × Pos) → Instruction A n a s

namespace Program

variable (P : Program A) (e : Tolerances)
def recipe : Recipe A where
  start := P.initial
  rows := P.initialRows
  move n U := Instruction.move U (P.code n U.a U.s U.past) e

variable [∀ i, Finite (A i)]
def phase (n : ℕ) := (P.recipe e).phase e n
def instr (n : ℕ) := P.code n (P.phase e n).a (P.phase e n).s (P.phase e n).past

theorem step_exact (n : ℕ) (w : Word A (n+1)) :
    (P.instr e n).Implements e w (((P.recipe e).step e n).h w) :=
  ((P.instr e n).realize e w).choose_spec

end Program

end ToralAbC
