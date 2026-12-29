import G53Group
import G53Cylinders

/-! Boundary action defined from the permutations of finite vertices. -/
noncomputable section
namespace G53
open Set

theorem run_injective (g : Γ) : Function.Injective (run g) := g.val.injective

theorem run_prefix (g : Γ) {v w : Node} (h : v <+: w) : run g v <+: run g w := by
  obtain ⟨u,rfl⟩ := h
  rw [run_append]
  exact List.prefix_append _ _

@[simp] theorem run_back (g : Γ) (v : Node) : run g⁻¹ (run g v) = v := by
  rw [← run_mul,inv_mul_cancel,run_one]

@[simp] theorem run_forth (g : Γ) (v : Node) : run g (run g⁻¹ v) = v := by
  rw [← run_mul,mul_inv_cancel,run_one]

theorem run_prefix_iff (g : Γ) (v w : Node) : run g v <+: run g w ↔ v <+: w :=
  ⟨fun e => by simpa using run_prefix g⁻¹ e,run_prefix g⟩

def move (g : Γ) (r : Ray) : Ray :=
  fun i => (run g (pref r (i+1)))[i]'(by simp)

theorem pref_move (g : Γ) (r : Ray) (n : ℕ) :
    pref (move g r) n = run g (pref r n) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [pref_get,move]
  have e : i+1 ≤ n := by simpa using hi
  have t := List.prefix_iff_eq_take.mp (run_prefix g (pref_prefix r e))
  conv_lhs => arg 1; rw [t]
  rw [List.getElem_take]

@[simp] theorem move_one (r : Ray) : move 1 r = r :=
  ray_ext fun n => by rw [pref_move,run_one]

theorem move_mul (g h : Γ) (r : Ray) : move (g*h) r = move g (move h r) :=
  ray_ext fun n => by rw [pref_move,pref_move,pref_move,run_mul]

def o : Ray := fun _ => true
def singular : Set Ray := Set.range (fun g : Γ => move g o)
abbrev Sing := ↥singular

theorem singular_countable : singular.Countable := countable_range _
instance : Countable Sing := singular_countable.to_subtype
def pole : Sing := ⟨o,1,move_one _⟩

def shift (g : Γ) (p : Sing) : Sing := ⟨move g p.val,by
  obtain ⟨h,e⟩ := p.property
  exact ⟨g*h,(move_mul g h o).trans (congrArg (move g) e)⟩⟩

theorem shift_pref (g : Γ) (p : Sing) (n : ℕ) :
    pref (shift g p).val n = run g (pref p.val n) := pref_move _ _ _

@[simp] theorem shift_one (p : Sing) : shift 1 p = p := Subtype.ext (move_one _)
theorem shift_mul (g h : Γ) (p : Sing) : shift (g*h) p = shift g (shift h p) :=
  Subtype.ext (move_mul _ _ _)

@[simp] theorem shift_back (g : Γ) (p : Sing) : shift g⁻¹ (shift g p) = p := by
  rw [← shift_mul,inv_mul_cancel,shift_one]

@[simp] theorem shift_forth (g : Γ) (p : Sing) : shift g (shift g⁻¹ p) = p := by
  rw [← shift_mul,mul_inv_cancel,shift_one]

def perm (g : Γ) : Equiv.Perm Sing :=
  ⟨shift g,shift g⁻¹,shift_back g,shift_forth g⟩

theorem pole_pref (n : ℕ) : pref pole.val n = List.replicate n true := by
  apply List.ext_getElem (by simp)
  intro i _ _
  rw [pref_get,List.getElem_replicate]
  rfl

def Gen (s : Γ) := s = a ∨ s = b ∨ s = c ∨ s = d
def DirectedGen (s : Γ) := s = b ∨ s = c ∨ s = d

theorem directed_fix {s : Γ} (hs : DirectedGen s) (n : ℕ) :
    run s (List.replicate n true) = List.replicate n true := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    rcases hs with rfl|rfl|rfl
    · rw [run_b_cons,ite_eq_left rfl,ih (s:=c) (Or.inr (Or.inl rfl))]
    · rw [run_c_cons,ite_eq_left rfl,ih (s:=d) (Or.inr (Or.inr rfl))]
    · rw [run_d_cons,ite_eq_left rfl,ih (s:=b) (Or.inl rfl)]

theorem shift_pole {s : Γ} (hs : DirectedGen s) : shift s pole = pole := by
  apply Subtype.ext
  apply ray_ext
  intro n
  rw [shift_pref,pole_pref,directed_fix hs]

theorem gen_sq {s : Γ} (hs : Gen s) : s*s = 1 := by
  rcases hs with rfl|rfl|rfl|rfl <;> simp

end G53
