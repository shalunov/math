module
public import SKPauli

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
def block (Γ β : ℝ) (A : Mat (Cube n)) (es : List (Pair n)) (J : Bonds n) : ℂ :=
  traceJet Γ β A es J / (partition (basis (potential J) Γ) β : ℂ)

theorem block_bound {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) {A : Mat (Cube n)}
    (ha : monUnit A) (es : List (Pair n)) (J : Bonds n) :
    ‖block Γ β A es J‖ ≤ slotCost n β ^ es.length := by
  rw [block,norm_div,Complex.norm_real,Real.norm_of_nonneg (partition_pos _ _).le,
    div_le_iff₀ (partition_pos _ _),mul_comm]
  exact trace_slot_bound hg hb A es J ha

theorem block_deriv {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (A : Mat (Cube n))
    (es : List (Pair n)) (e : Pair n) (J : Bonds n) :
    HasDerivAt (fun t => block Γ β A es (shiftJ J e t))
      (block Γ β A (e::es) J - block Γ β A es J * block Γ β 1 [e] J) 0 := by
  have ht (J : Bonds n) : traceJet Γ β 1 [] J =
      (partition (basis (potential J) Γ) β : ℂ) := by
    rw [trace_nil hg hb,mul_one,Z_trace (basis _ _)]
  have hv := trace_bond_deriv hg hb 1 [] J e
  simp_rw [ht] at hv
  have hp := Complex.ofReal_ne_zero.mpr (partition_pos (basis (potential J) Γ) β).ne'
  have q := (trace_bond_deriv hg hb A es J e).div hv (by rw [shift_zero];exact hp)
  simp only [shift_zero] at q
  unfold block
  convert q using 1
  all_goals first | rfl | (rw [shift_zero J e]; field_simp [hp])

/-- All derivatives through level k, with a budget of l factors at the current level. -/
noncomputable def Slots (b : ℝ) : ℕ → ℝ → ℝ → (Bonds n → ℂ) → Prop
  | 0, _, C, f => ∀ J, ‖f J‖ ≤ C
  | k+1, l, C, f => (∀ J, ‖f J‖ ≤ C) ∧ ∀ e : Pair n, ∃ g : Bonds n → ℂ,
      (∀ J, HasDerivAt (fun t => f (shiftJ J e t)) (g J) 0) ∧
      Slots b k (l+1) (b*l*C) g

variable {k : ℕ} {b l m C D : ℝ} {f g : Bonds n → ℂ}

theorem slots_cap (h : Slots b k l C f) : ∀ J, ‖f J‖ ≤ C := by
  cases k with
  | zero => rw [Slots] at h;exact h
  | succ => rw [Slots] at h;exact h.1

theorem slots_reduce (h : Slots b (k+1) l C f) : Slots b k l C f := by
  induction k generalizing l C f with
  | zero => rw [Slots];exact slots_cap h
  | succ k ih =>
    rw [Slots] at h ⊢
    refine ⟨h.1,fun e => ?_⟩
    obtain ⟨g',hg,hg'⟩ := h.2 e
    exact ⟨g',hg,ih hg'⟩

theorem slots_relax (hb : 0 ≤ b) (hl : 0 ≤ l) (hlm : l ≤ m) (hc : 0 ≤ C) (hd : C ≤ D)
    (h : Slots b k l C f) : Slots b k m D f := by
  induction k generalizing l m C D f with
  | zero => rw [Slots];exact fun J => (slots_cap h J).trans hd
  | succ k ih =>
    rw [Slots] at h ⊢
    refine ⟨fun J => (h.1 J).trans hd,fun e => ?_⟩
    obtain ⟨g',hg,hg'⟩ := h.2 e
    exact ⟨g',hg,ih (by positivity) (by linarith) (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left hlm hb) hd hc (mul_nonneg hb (hl.trans hlm))) hg'⟩

-- REPORTS
end SK
end
end
#check SK.block_bound
#print axioms SK.block_bound
#check SK.block_deriv
#print axioms SK.block_deriv
#check SK.slots_cap
#print axioms SK.slots_cap
#check SK.slots_reduce
#print axioms SK.slots_reduce
#check SK.slots_relax
#print axioms SK.slots_relax
