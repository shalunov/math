module
public import StrictProjectiveCuts14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Return14

theorem norm_eval_all (P : Polynomial ℂ) (a : ℂ) :
    ‖P.eval a‖ = ‖P.leadingCoeff‖ * (P.roots.map (fun z=>dist a z)).prod := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots,norm_mul]
  congr 1
  suffices ∀s : Multiset ℂ,‖(s.map (a-·)).prod‖=(s.map fun z=>dist a z).prod from this _
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [norm_mul,ih,dist_eq_norm]

/-- Degree can drop and some roots may run off to infinity. If no root
lies in the indicated ball, values at any fixed probe b cannot grow by
more than an explicit bounded-degree factor from the value at its center. -/
theorem pencil_growth (P : Polynomial ℂ) (a b : ℂ) {ε : ℝ} (ep : 0<ε) {M : ℕ}
    (deg : P.natDegree≤M) (miss : ∀z,P.eval z=0→ε≤dist a z) :
    ‖P.eval b‖ ≤ (1+dist b a/ε)^M * ‖P.eval a‖ := by
  by_cases hP : P=0
  · simp [hP]
  let h := 1+dist b a/ε
  have hp : 1 ≤ h := by dsimp [h]; linarith [div_nonneg (dist_nonneg (x:=b) (y:=a)) ep.le]
  have compare (z : ℂ) (hz : z∈P.roots) : dist b z ≤ h*dist a z := by
    have bound := miss z ((mem_roots hP).mp hz)
    have p := mul_le_mul_of_nonneg_left bound (by positivity : 0≤dist b a/ε)
    rw [div_mul_cancel₀ _ ep.ne'] at p
    calc dist b z ≤ dist b a + dist a z := dist_triangle _ _ _
         _ ≤ h*dist a z := by dsimp [h]; linarith
  have prod := Multiset.prod_map_le_prod_map₀ (fun z=>dist b z) (fun z=>h*dist a z)
    (fun _ _=>dist_nonneg) compare
  rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,← (IsAlgClosed.splits P).natDegree_eq_card_roots] at prod
  rw [norm_eval_all P b,norm_eval_all P a]
  calc
    _ ≤ ‖P.leadingCoeff‖ * (h^P.natDegree*(P.roots.map (fun z=>dist a z)).prod) := mul_le_mul_of_nonneg_left prod (norm_nonneg _)
    _ = h^P.natDegree* (‖P.leadingCoeff‖ * (P.roots.map (fun z=>dist a z)).prod) := by ring
    _ ≤ h^M* (‖P.leadingCoeff‖ * (P.roots.map (fun z=>dist a z)).prod) := by
      apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp deg)
      rw [←norm_eval_all]; exact norm_nonneg _

/-- Lower support for univariate restrictions of continuously moving
homogeneous records, even when neither the leading coefficient nor
the degree remains fixed, and with a possibly multiple root. -/
theorem pencil_roots (P : ℕ→Polynomial ℂ) (a b : ℂ) {v : ℂ} (ne : v≠0) {M : ℕ}
    (deg : ∀j,(P j).natDegree≤M)
    (zero : Tendsto (fun j=>(P j).eval a) atTop (𝓝 0))
    (live : Tendsto (fun j=>(P j).eval b) atTop (𝓝 v)) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ j in atTop,∃z,(P j).eval z=0∧dist a z<ε := by
  let h := (1+dist b a/ε)^M
  have limit : Tendsto (fun j=>h*‖(P j).eval a‖) atTop (𝓝 0) := by simpa using zero.norm.const_mul h
  have strict := limit.eventually_lt live.norm (by simpa using (norm_pos_iff.mpr ne : 0<‖v‖))
  filter_upwards [strict] with j hj
  by_contra! miss
  exact hj.not_ge (pencil_growth (P j) a b ep (deg j) miss)
end EAC.ResultI.Return14
end
