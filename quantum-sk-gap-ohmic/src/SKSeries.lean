module
public import SKDysonTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
variable (d : Cube n → ℝ) (Γ β : ℝ)

noncomputable def markedM (s : ℝ) : Plan n → Mat (Cube n)
  | [] => propM d Γ s β
  | (t,a)::m => propM d Γ s t * (diagonal a * markedM t m)

theorem scale_tail {t : ℝ} (B C : ℝ) (k : ℕ) :
    B * tailD d Γ β C t k = tailD d Γ β (B*C) t k := by
  unfold tailD
  ring

theorem propagate (y : Cube n) (A : Mat (Cube n)) (m : Plan n) {t B : ℝ}
    (h : ordered β t m) (hb : 0 ≤ B)
    (endE : ∀ x k, ‖truncDy d Γ β t x y m (k+1) - A x y‖ ≤ tailD d Γ β B t (k+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s → s ≤ t → ∀ x k,
       ‖truncDy d Γ β s x y m k - (propM d Γ s t * A) x y‖ ≤ tailD d Γ β C s k := by
  have hh (x : Cube n) : ∃ c : ℝ, ∀ s ∈ Icc 0 t, ‖(propM d Γ s t * A) x y‖ ≤ c :=
    isCompact_Icc.exists_bound_of_continuousOn
      (f := fun s => (propM d Γ s t * A) x y)
      (fun s _ => (propM_deriv d Γ t x y A s).continuousAt.continuousWithinAt)
  choose c hc using hh
  let C := B + ∑ x, |c x|
  have bc : B ≤ C := le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
  have pos := hb.trans bc
  refine ⟨C,pos,fun s hs st x k => ?_⟩
  induction k generalizing s x with
  | zero =>
    simp only [truncDy,range_zero,sum_empty,zero_sub,norm_neg,tailD,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    apply (hc x s ⟨hs,st⟩).trans
    have h1 : c x ≤ C := (le_abs_self _).trans
      ((single_le_sum (f := fun z => |c z|) (fun _ _ => abs_nonneg _) (mem_univ x)).trans
        (le_add_of_nonneg_left hb))
    have h2 : 0 ≤ sizeD d := sum_nonneg fun _ _ => abs_nonneg _
    exact h1.trans (le_mul_of_one_le_left pos (Real.one_le_exp
      (mul_nonneg h2 (sub_nonneg.mpr (st.trans (ordered_end h))))))
  | succ k ih =>
    apply advance_error x y A m hs st h pos
    · refine (endE x k).trans ?_
      have he := sub_nonneg.mpr (ordered_end h)
      unfold tailD
      gcongr
    · exact fun u hu z => ih u (hs.trans hu.1.le) hu.2 z

theorem series_error (y : Cube n) (m : Plan n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s → ordered β s m → ∀ x k,
      ‖truncDy d Γ β s x y m k - markedM d Γ β s m x y‖ ≤ tailD d Γ β C s k := by
  induction m with
  | nil =>
    have e (x : Cube n) (k : ℕ) :
        ‖truncDy d Γ β β x y [] (k+1) - (1 : Mat (Cube n)) x y‖ ≤
          tailD d Γ β 0 β (k+1) := by simp [terminal,Matrix.one_apply,tailD]
    obtain ⟨C,hc,h⟩ := propagate d Γ β y 1 [] (t := β) le_rfl le_rfl e
    exact ⟨C,hc,fun s hs h' x k => by simpa only [markedM,mul_one] using h s hs h' x k⟩
  | cons a m ih =>
    obtain ⟨t,f⟩ := a
    by_cases hh : 0 ≤ t ∧ ordered β t m
    · obtain ⟨B,hb,b⟩ := ih
      let A := diagonal f * markedM d Γ β t m
      let M := ∑ z, ‖f z‖
      have e (x : Cube n) (k : ℕ) :
          ‖truncDy d Γ β t x y ((t,f)::m) (k+1) - A x y‖ ≤ tailD d Γ β (M*B) t (k+1) := by
        unfold A
        rw [mark_here,diagonal_mul,← mul_sub,norm_mul,← scale_tail]
        exact mul_le_mul (single_le_sum (f := fun z => ‖f z‖) (fun _ _ => norm_nonneg _)
          (mem_univ x)) (b t hh.1 hh.2 x _) (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
      obtain ⟨C,hc,h⟩ := propagate d Γ β y A ((t,f)::m) (t := t) ⟨le_rfl,hh.2⟩
        (mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) hb) e
      exact ⟨C,hc,fun s hs h' x k => h s hs h'.1 x k⟩
    · exact ⟨0,le_rfl,fun _ hs h => (hh ⟨hs.trans h.1,h.2⟩).elim⟩

theorem marked_series {s : ℝ} (hs : 0 ≤ s) (x y : Cube n) {m : Plan n}
    (h : ordered β s m) :
    Tendsto (truncDy d Γ β s x y m) atTop (𝓝 (markedM d Γ β s m x y)) := by
  obtain ⟨C,_,q⟩ := series_error d Γ β y m
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail_zero d Γ β C s)
      (fun _ => norm_nonneg _) (q s hs h x))

-- REPORTS
end SK
end
end
#check SK.scale_tail
#print axioms SK.scale_tail
#check SK.propagate
#print axioms SK.propagate
#check SK.series_error
#print axioms SK.series_error
#check SK.marked_series
#print axioms SK.marked_series
