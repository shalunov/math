module
public import SKCount

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
def allRate (q k : ℕ) := (2 * (((q:ℝ)+k)^2+2*(q+k)))^k
def leadRate (q k : ℕ) := (4*(q:ℝ)+6)^k * k.factorial

theorem count_rate (hn : 0 < n) (b : Bool) (ht : T ⊆ S) (w : Word T) :
    positions (historiesOf w) (fun t => charge b S t.edges) ≤ massRate b S.card 0 w.order := by
  have v := charged_history hn b ht w [] 0 (by rw [rooted];trivial) le_rfl
  have z : charge b S [] = 1 := by simp [charge,freshSites,reached,growing]
  simpa only [List.append_nil,z,mul_one] using v

theorem count_all (hn : 0 < n) (w : Word S) :
    positions (historiesOf w) (fun t => (n:ℝ)⁻¹ ^ freshSites S t.edges) ≤
      allRate S.card w.order := by
  simpa only [charge,Bool.false_eq_true,false_implies,if_true,allRate] using
    (count_rate hn false (Finset.Subset.refl _) w).trans (rate_all _ _)

theorem count_growing (hn : 0 < n) (w : Word S) :
    positions (historiesOf w) (fun t => if growing S t.edges then
      (n:ℝ)⁻¹ ^ freshSites S t.edges else 0) ≤ leadRate S.card w.order := by
  simpa only [charge,true_implies,leadRate] using
    (count_rate hn true (Finset.Subset.refl _) w).trans (rate_growing _ _)

theorem canonical_estimate (hn : 0 < n) {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (w : Word S) :
    let ts := historiesOf w
    (∀ t ∈ ts, verifiedTerm S w.order t) ∧
    (∀ J, w.eval Γ J = (ts.map (termValue Γ J)).sum) ∧
    averaged Γ β (fun J => w.eval Γ J) = (ts.map (termMean Γ β)).sum ∧
    ‖averaged Γ β (fun J => w.eval Γ J)‖ ≤ (ts.map (termBudget Γ β S)).sum ∧
    (ts.map (fun t => (n:ℝ)⁻¹ ^ freshSites S t.edges)).sum ≤ allRate S.card w.order ∧
    (ts.map (fun t => if growing S t.edges then (n:ℝ)⁻¹ ^ freshSites S t.edges else 0)).sum ≤
      leadRate S.card w.order := by
  have m := (list_mean hg hb _ (verify_history w)).2
  simp_rw [realize] at m
  exact ⟨verify_history w,fun J => (realize Γ J w).symm,m,
    (congrArg Norm.norm m).le.trans (sum_budget hn hg hb _ (verify_history w)),
    count_all hn w,count_growing hn w⟩

-- REPORTS
end SK
end
end
#check SK.count_rate
#print axioms SK.count_rate
#check SK.count_all
#print axioms SK.count_all
#check SK.count_growing
#print axioms SK.count_growing
#check SK.canonical_estimate
#print axioms SK.canonical_estimate
