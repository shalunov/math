import IU881GridMultipliers
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus

variable {r s : Nat}

def GPerm.identity (m : Nat) (k : N M) : GPerm m k :=
  ⟨id,id,fun _ _ _ u => u,fun _ _ _ u => u,fun _ t => t,fun _ t => t,fun _ _ => rfl,fun _ _ => rfl⟩

def GPerm.after (p q : GPerm m k) : GPerm m k where
  run x := p.run (q.run x)
  back x := q.back (p.back x)
  fr := fun _ _ _ u => p.fr (q.fr u)
  br := fun _ _ _ u => q.br (p.br u)
  fwd _ h := p.fwd _ (q.fwd _ h)
  bwd _ h := q.bwd _ (p.bwd _ h)
  left := by intro i h; rw [p.left _ (q.fwd _ h),q.left _ h]
  right := by intro i h; rw [q.right _ (p.bwd _ h),p.right _ h]

def GPerm.turn (p : GPerm m k) : Nat → GPerm m k
  | 0 => GPerm.identity m k
  | t+1 => p.after (p.turn t)

theorem turn_next (p : GPerm m k) (t : Nat) (a : N M) :
    (p.turn (t+1)).run a = p.run ((p.turn t).run a) := rfl

theorem turn_first (p : GPerm m k) (t : Nat) (a : N M) :
    (p.turn (t+1)).run a = (p.turn t).run (p.run a) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg p.run ih

def mag (z : SR M) := if z < 0 then -z else z
theorem mag_val (z : SR M) : 0 ≤ mag z ∧ -mag z ≤ z ∧ z ≤ mag z ∧ (mag z = 0 ↔ z = 0) := by
  unfold mag; split <;> grind only
theorem mag_le {u v : SR M} : mag u ≤ v ↔ -v ≤ u ∧ u ≤ v := by
  unfold mag; split <;> grind only
theorem magV {u : Γ → SR M} (v : SV A u) : SV A (fun t => mag (u t)) :=
  SV.ite (v.lt (SV.const _)) v.opp v

def coord (k : N M) (r : Nat) (a : N M) := center k (axis r a)
theorem coordV (k : N M) (r : Nat) (u : Num A i) : SV A (fun t => coord k r (i t)) :=
  centerV (Num.const _) (axisV _ u)

def wedge (k : N M) (r s : Nat) (a : N M) :=
  0 < mag (coord k s a) ∧ 64 * mag (coord k s a) < period k ∧
    mag (coord k r a) ≤ mag (coord k s a)

theorem wedgeD (k : N M) (r s : Nat) (u : Num A i) : D A (fun t => wedge k r s (i t)) :=
  let y := magV (coordV k s u)
  ((SV.const _).lt y).and ((((SV.const _).mul y).lt (SV.const _)).and
    ((magV (coordV k r u)).le y))

theorem turn_axis (u : r < m) (v : s < m) (e : r ≠ s) (k a : N M) (n : Nat) :
    axis s (((shearPerm k u v e).turn n).run a) = axis s a := by
  induction n with
  | zero => rfl
  | succ n ih => exact (axis_other (Ne.symm e) _ _).trans ih

theorem lift_step {z w L : SR M} (b : 64 * mag w < L) (g : mag z ≤ mag w)
    {n : Nat} (l : n ≤ 24) :
    -L < 2 * (z + n*w) ∧ 2 * (z + n*w) ≤ L := by
  have p : (n : SR M) ≤ 24 := by exact_mod_cast l
  have t := mul_le_mul_of_nonneg_right p (mag_val w).1
  have d := mag_le.mp g
  have n0 : (0 : SR M) ≤ n := by exact_mod_cast (Nat.zero_le n)
  have d₁ := mul_le_mul_of_nonneg_left (mag_val w).2.1 n0
  have d₂ := mul_le_mul_of_nonneg_left (mag_val w).2.2.1 n0
  have g0 := (mag_val w).1
  rw [mul_neg] at d₁
  grind only

theorem turn_coord (u : r < m) (v : s < m) (e : r ≠ s) (g : grid m k a)
    (h : wedge k r s a) {n : Nat} (l : n ≤ 24) :
    coord k r (((shearPerm k u v e).turn n).run a) =
      coord k r a + n * coord k s a := by
  induction n with
  | zero =>
    change coord k r a = _
    rw [Nat.cast_zero]; grind only
  | succ n ih =>
    let p := shearPerm k u v e
    let x := (p.turn n).run a
    have b := (p.turn n).fwd _ g
    have y : coord k r x + coord k s x = coord k r a + ((n+1 : Nat) : SR M) * coord k s a := by
      have t : coord k s x = coord k s a := congrArg (center k) (turn_axis u v e k a n)
      rw [t,show coord k r x = _ from ih (Nat.le_of_succ_le l),Nat.cast_succ]
      grind only
    have t := lift_step h.2.1 h.2.2 l
    rw [← y] at t ⊢
    change center k (axis r (put r (resAdd k (axis r x) (axis s x)) x)) = _
    rw [axis_put]
    exact center_add (axis_mem b u) (axis_mem b v) t.1 t.2

theorem disjoint_turns (u : r < m) (v : s < m) (e : r ≠ s)
    (g : grid m k a) (j : grid m k b) (h : wedge k r s a) (f : wedge k r s b)
    {t w : Nat} (l : t < w) (p : w ≤ 8) :
    ((shearPerm k u v e).turn (3*t)).run a ≠ ((shearPerm k u v e).turn (3*w)).run b := by
  intro q
  have d : coord k s a = coord k s b := congrArg (center k)
    (((turn_axis u v e k a (3*t)).symm.trans (congrArg (axis s) q)).trans
      (turn_axis u v e k b (3*w)))
  have z := congrArg (coord k r) q
  rw [turn_coord u v e g h (by omega),turn_coord u v e j f (by omega),d] at z
  have t₁ := mag_le.mp h.2.2
  rw [d] at t₁
  have t₂ := mag_le.mp f.2.2
  have l' : ((3*t : Nat) : SR M) + 3 ≤ ((3*w : Nat) : SR M) := by
    exact_mod_cast (show 3*t + 3 ≤ 3*w by omega)
  have c := mul_le_mul_of_nonneg_right l' (mag_val (coord k s b)).1
  have z' := f.1
  unfold mag at t₁ t₂ c z'
  split at c <;> grind only
end IU881.Freeze.Block.Fourier
