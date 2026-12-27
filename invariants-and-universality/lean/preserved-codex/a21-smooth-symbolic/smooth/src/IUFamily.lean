import IUSmoothTopology

/-! A simultaneous smooth approximation-by-conjugation recursion over finite histories.
Only one-step maps enter the construction. No convergence, distribution, or limit data enter. -/
noncomputable section
open Filter Function Topology Set MeasureTheory
namespace ToralAbC

abbrev Word (A : ℕ → Type) (n : ℕ) := (i : Fin n) → A i.val
abbrev Codes (A : ℕ → Type) := (i : ℕ) → A i
variable {A : ℕ → Type} {n : ℕ}
def cut (x : Codes A) (n : ℕ) : Word A n := fun i => x i.val
def prev (w : Word A (n+1)) : Word A n := fun i => w i.castSucc

/-- The global parameters are shared by all histories. Conjugators are code-dependent. -/
structure Phase (A : ℕ → Type) (n : ℕ) where
  a : Angle
  s : Pos
  past : List (Pos × Pos × Pos)
  H : Word A n → Lift

def Phase.stage (u : Phase A n) (x : Codes A) := conjugate (u.H (cut x n)) u.a.val

/-- (4.11). The auxiliary inputs can depend on the previous choices, but not on the
yet unchosen l. Extra lower bounds and a divisibility requirement are allowed. -/
structure Move (u : Phase A n) where
  c : Pos
  mult : u.s.val ^ 2 ∣ c.val
  rows : Pos
  divides : u.s.val ∣ rows.val
  lower : ℕ
  divisor : Pos
  h : Word A (n+1) → Lift
  commutes : ∀ w, Respects u.a (h w)

namespace Move
variable {u : Phase A n} (m : Move u)

def k : Pos := ⟨2^(n+2) * u.a.q * m.c.val,
  Nat.mul_pos (Nat.mul_pos (by positivity) u.a.pos) m.c.property⟩

def nextPhase (l : Pos) : Phase A (n+1) where
  a := u.a.advance m.k l
  s := m.rows
  past := (m.k,l,m.rows) :: u.past
  H := fun w => (u.H (prev w)).comp (m.h w)

variable [∀ i, Finite (A i)]
theorem select (e : Tolerances) :
    ∃ l : Pos, m.lower ≤ l.val ∧ m.divisor.val ∣ l.val ∧ 2^n ≤ l.val ∧
      ∀ x, Both (e.K n) (e.d n) (u.stage x) ((m.nextPhase l).stage x) := by
  obtain ⟨N,hN⟩ := finite_threshold u.a (fun w => u.H (prev w)) m.h m.commutes m.k
    (e.K n) (e.dpos n)
  let b := N + m.lower + 2^n
  have hb : 0 < b := by unfold b; positivity
  let l : Pos := ⟨m.divisor.val*b,Nat.mul_pos m.divisor.property hb⟩
  have hl : N + m.lower + 2^n ≤ l.val := Nat.le_mul_of_pos_left b m.divisor.property
  have hp : 0 < (2:ℕ)^n := by positivity
  exact ⟨l,by omega,dvd_mul_right _ _,by omega,fun x => hN l (by omega) (cut x (n+1))⟩

def late (e : Tolerances) : Pos := (m.select e).choose
end Move

structure Recipe (A : ℕ → Type) where
  start : Angle
  rows : Pos
  move : ∀ n (u : Phase A n), Move u

namespace Recipe
variable [∀ i, Finite (A i)] (R : Recipe A) (e : Tolerances)

def phase : (n : ℕ) → Phase A n
  | 0 => ⟨R.start,R.rows,[],fun _ => Lift.one⟩
  | n+1 =>
    let m := R.move n (phase n)
    m.nextPhase (m.late e)

def step (n : ℕ) := R.move n (R.phase e n)
def ell (n : ℕ) := (R.step e n).late e
def T (x : Codes A) (n : ℕ) := (R.phase e n).stage x

theorem recurrence (n : ℕ) : R.phase e (n+1) = (R.step e n).nextPhase (R.ell e n) := by
  rw [phase]; rfl

theorem rational_update (n : ℕ) :
    (R.phase e (n+1)).a.val = (R.phase e n).a.val +
      1 / (((R.step e n).k.val : ℝ) * (R.ell e n).val * (R.phase e n).a.q ^ 2) := by
  rw [R.recurrence e]
  exact Angle.advance_val _ _ _

theorem parameters (n : ℕ) :
    (R.step e n).lower ≤ (R.ell e n).val ∧
    (R.step e n).divisor.val ∣ (R.ell e n).val ∧
    2^n ≤ (R.ell e n).val ∧ ∀ x, Both (e.K n) (e.d n) (R.T e x n) (R.T e x (n+1)) := by
  unfold T
  rw [recurrence]
  exact ((R.step e n).select e).choose_spec

theorem summable_reciprocals : Summable fun n => 1 / ((R.ell e n).val : ℝ) := by
  apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
  · intro n; positivity
  · intro n
    rw [div_pow,one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (R.parameters e n).2.2.1

theorem increments (x : Codes A) (n : ℕ) :
    Both (e.K n) (e.d n) (R.T e x n) (R.T e x (n+1)) :=
  (R.parameters e n).2.2.2 x

theorem step_gap (x : Codes A) (n : ℕ) :
    gap (R.T e x n) (R.T e x (n+1)) < e.ε n / 4 := by
  apply lt_of_le_of_lt ((R.increments e x n).gap_le (e.dpos n).le)
  unfold Tolerances.d
  linarith [e.pos n,e.high n]

theorem converges (x : Codes A) :
    ∃ v : Lift, (∀ n, Both (e.K n) (tail e.d n) (R.T e x n) v) ∧
      TendstoUniformly (fun n => (R.T e x n).up) v.up atTop ∧
      TendstoUniformly (fun n => (R.T e x n).rev) v.rev atTop :=
  lift_limit (R.T e x) e.dsummable e.mono e.order (R.increments e x)

def limit (x : Codes A) := (R.converges e x).choose

theorem tails (x : Codes A) (n : ℕ) :
    Both (e.K n) (tail e.d n) (R.T e x n) (R.limit e x) :=
  (R.converges e x).choose_spec.1 n

theorem stage_agreement {x y : Codes A} (h : cut x n = cut y n) :
    R.T e x n = R.T e y n := by unfold T Phase.stage; rw [h]

theorem prefix_estimate {x y : Codes A} (h : cut x n = cut y n) :
    Both (e.K n) (tail e.d n + tail e.d n) (R.limit e x) (R.limit e y) := by
  have b := (R.tails e x n).symm
  rw [R.stage_agreement e h] at b
  exact b.trans (R.tails e y n)

theorem prefix_gap {x y : Codes A} (h : cut x n = cut y n) :
    gap (R.limit e x) (R.limit e y) < e.ε n := by
  have ht : 0 ≤ tail e.d n := tsum_nonneg fun i => (e.dpos _).le
  apply lt_of_le_of_lt ((R.prefix_estimate e h).gap_le (add_nonneg ht ht))
  linarith [e.pos n,e.high n,e.tail_small n]

variable [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]

theorem continuous_limit : Continuous (R.limit e) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨k,r,hr,hu⟩ := hU (R.limit e x) hx
  have ht : Tendsto (tail e.d) atTop (𝓝 0) := tendsto_sum_nat_add _
  obtain ⟨n,hn,hk⟩ := ((ht.eventually (gt_mem_nhds (half_pos hr))).and
    (eventually_ge_atTop k)).exists
  have hc : Continuous (fun y : Codes A => cut y n) :=
    continuous_pi fun i => continuous_apply i.val
  have ho : IsOpen ({cut x n} : Set (Word A n)) := isOpen_discrete _
  apply mem_of_superset ((ho.preimage hc).mem_nhds (show cut x n ∈ ({cut x n} : Set (Word A n))
    from mem_singleton _))
  intro y hy
  have hh : cut y n = cut x n := hy
  exact hu _ ((R.prefix_estimate e hh.symm).mono (hk.trans (e.order n)) (by
    change tail e.d n < r / 2 at hn; linarith))
end Recipe
end ToralAbC
