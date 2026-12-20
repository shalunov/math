module
public import SKWordTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
open scoped Classical

def termBudget (Γ β : ℝ) (S : Finset (Fin n)) (t : HistoryTerm n) :=
  Γ^t.transverse *
    ((t.edges.length.factorial * (orderCost β t.edges.length / n)) +
      if growing S t.edges then orderCost β t.edges.length else 0) /
        (n:ℝ)^(freshSites S t.edges)

variable {S : Finset (Fin n)} {Γ β : ℝ} {k : ℕ}

theorem term_bound (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) (t : HistoryTerm n)
    (h : verifiedTerm S k t) :
    ‖termMean Γ β t‖ ≤ termBudget Γ β S t := by
  obtain ⟨_,hz,r,u⟩ := h
  have a := support_string u
  rw [termMean,← gaussian_pairings hg hb a]
  change ‖bare n Γ t.transverse t.edges.length t.phase * gaussianWord Γ β t.op t.edges‖ ≤ _
  rw [termBudget,le_div_iff₀ (by positivity),bare,norm_mul,norm_mul,norm_mul,hz,
    one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hg,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have b : assignmentScale n t.edges.length (freshSites S t.edges) *
        ‖gaussianWord Γ β t.op t.edges‖ ≤
        t.edges.length.factorial * (orderCost β t.edges.length / n) +
          if growing S t.edges then orderCost β t.edges.length else 0 := by
    split
    · exact history_bound hn hg hb a r
    next g => rw [add_zero];exact lost_history hn hg hb a r g
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (pow_nonneg hg t.transverse))
  unfold assignmentScale
  ring

theorem sum_budget (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) (ts : List (HistoryTerm n))
    (h : ∀ t ∈ ts, verifiedTerm S k t) :
    ‖(ts.map (termMean Γ β)).sum‖ ≤ (ts.map (termBudget Γ β S)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans
      (add_le_add (term_bound hn hg hb t (h _ List.mem_cons_self))
        (ih fun x m => h _ (List.mem_cons_of_mem _ m)))

theorem microscopic_estimate (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) (w : Word S) :
    ∃ ts : List (HistoryTerm n), (∀ t ∈ ts, verifiedTerm S w.order t) ∧
      (∀ J, w.eval Γ J = (ts.map (termValue Γ J)).sum) ∧
      (∫ J, trace (rho (potential J) Γ β * w.eval Γ J) ∂bondLaw n) =
        (ts.map (termMean Γ β)).sum ∧
      ‖∫ J, trace (rho (potential J) Γ β * w.eval Γ J) ∂bondLaw n‖ ≤
        (ts.map (termBudget Γ β S)).sum := by
  obtain ⟨_,ts,a,b,c⟩ := microscopic_word hg hb w
  exact ⟨ts,a,b,c,c.symm ▸ sum_budget hn hg hb ts a⟩

-- REPORTS
end SK
end
end
#check SK.term_bound
#print axioms SK.term_bound
#check SK.sum_budget
#print axioms SK.sum_budget
#check SK.microscopic_estimate
#print axioms SK.microscopic_estimate
