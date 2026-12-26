import IU862NativeArbitraryRowContinuity

/-! Literal representation of the row's induced law. A completed-full
raw event means it contains a Borel event of actual probability one.
Positive Borel raw sets therefore have full Turing-degree image
under the represented row ultrafilter. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5900000
set_option maxRecDepth 6600

def RowRepresentsDegreeLaw (M : Model.{u}) (μ W : M.obj) :=
  ∀ A, M.sub A (Deg M) →
    (M.mem A W ↔ ∃ B, M.mem B (ActualBorel M) ∧
      read M μ B = CutOne M ∧ ∀ x : Real M, M.mem x.v B → M.mem (degree x) A)

theorem dDegreeImageOfTape (E : M.obj) :
    D (base M) (fun d => ∃ x : Real M, M.mem x.v E ∧ degree x = d) := by
  apply D.exR
  let x := RV.view (V.last (base M))
  exact (x.v.mem (V.const E)).and ((V.degree x).eq (V.root M).up)

theorem rational_cut_below_positive {U : M.obj} (m : M.mem U (NumberCuts M)) {q : QPos M}
    (h : cutHas U q) : M.sub (RationalCut M q) U := by
  intro z e
  obtain ⟨p,d⟩ := (rationalCut_spec q z).mp e
  rw [← qCode_read p]
  exact numerical_cut_down m h d

theorem represented_row_positive_degree_image {μ W E : M.obj}
    (m : BorelProbability M μ) (w : Ultra M (Deg M) W)
    (rep : RowRepresentsDegreeLaw M μ W)
    (borel : M.mem E (ActualBorel M)) (positive : PositiveCut M (read M μ E)) :
    Big M W (fun d => ∃ x : Real M, M.mem x.v E ∧ degree x = d) := by
  rcases w.decide (dDegreeImageOfTape E) with ok|bad
  · exact ok
  · obtain ⟨A,a,no⟩ := bad
    obtain ⟨B,b,mB,reflect⟩ := (rep A (w.sub a)).mp a
    have disj : ∀ x, ¬ (M.mem x E ∧ M.mem x B) := by
      rintro x ⟨e,h⟩
      obtain ⟨x,rfl⟩ := (C_spec _).mp (((actualBorel_spec _).mp borel).1 x e)
      exact no (degree x) (reflect x h) ⟨x,e,rfl⟩
    have sum := probability_add_two m borel b disj
    have bound := probability_cut_bounded m (borel_union_two borel b)
    rw [sum,mB] at bound
    obtain ⟨x,q⟩ := positive
    have r := m.1.2 _ borel
    let p := qRead M x
    have code := qCode_read (((numerical_cut_spec _).mp r).1 x q)
    have u : M.sub (RationalCut M p) (read M μ E) :=
      rational_cut_below_positive r (by rwa [cutHas,code])
    have z := cut_add_mono (cutOne_mem M) (rationalCut_mem p) (cutOne_mem M) r (fun _ a => a) u
    rw [cutAdd_comm (cutOne_mem M) r] at z
    exact (cut_not_absorb_positive (cutOne_mem M) (fun _ a => a) p
      (fun i h => bound i (z i h))).elim

end IU862.Native.Arithmetic
end
