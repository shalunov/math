import NTNQuotients

/-! Scope: two positive observations, including the first inherited action.
The third and subsequent substitutions are left to a lawful continuation.
There is no claim of an infinite symbolic model or of Appendix A.2.1. -/
noncomputable section
open Function Equiv Filter Topology MeasureTheory
open scoped ContDiff
namespace ToralAbC.Nested
open Symbolic Branch History Window

def HistoryLaws (T : Trees) :=
  (HasBranch (control T) ↔ HasBranch T) ∧
  (HasBranch T ↔ ∃ g : ℕ → Branch.Vector,
    (∀ r, ∃ k, Visible (cut (bits T) (active T k+1)) r (g r)) ∧
    (∀ r t, r ≤ t → rho r (g t) = g r) ∧ ∀ r, parity (g r) = 1) ∧
  (bits (control T) 1 = birthBit T) ∧
  (early T (Finsupp.single (first T) 1)) ∧
  ((second T).length = 1 ∨ ((second T).length = 2 ∧ (second T).take 1 = first T)) ∧
  ((second T).length = 1 → later T 0 (Finsupp.single (second T) 1)) ∧
  ((second T).length = 2 → later T 1 (Finsupp.single (second T) 1) ∧
    ∀ g, later T 1 g → rho 0 g = Finsupp.single (first T) (g (second T)))

theorem history_laws (T : Trees) : HistoryLaws T :=
  ⟨branch_control T,branch_readback T,control_reads T,early_generator T,cases_two T,
    sibling_generator T,fun h => ⟨child_generator T h,fun _ => actual_parent T h⟩⟩

namespace Plan
variable (P : Plan) (B : Book Bits) (e : Tolerances)

def Law :=
  let U := P.frame B e 1
  let S := P.S U.a
  let Z := P.book B
  let R := Z.path e
  let F := fun T => family Z e (control T)
  (Z.entry e 0 = P.entry₀) ∧
  (Z.entry e 1 = P.entry₁ U.a U.s (P.first_height B e) U.past) ∧
  U.s.val = P.oldRows ∧ (P.frame B e 2).s.val = P.newRows ∧
  (∀ T z i (j : Fin P.firstLength), P.entry₀.letters (cut (bits (control T)) 1)
      (j.cast (mul_assoc P.first.D P.first.U (width P.p₀ P.first.L)),
       P.firstRow (P.decoded U.a U.s (P.first_height B e) U.past T z i)) =
      S.odometer P.U₀ (P.shape_ok 1 U.a) P.p₀ P.p₁ (birthBit T) z
        (finProdFinEquiv (i,j))) ∧
  S.Classes P.U₀ (P.shape_ok 1 U.a) P.p₀ P.p₁ ∧
  (∀ T, S.Actions (P.shape_ok 1 U.a) P.p₁ T) ∧
  S.Estimates (P.shape_ok 1 U.a) P.p₁ ∧
  (2*P.first.J*P.p₀^2 ∣ P.first.D*P.firstCols) ∧
  (2*S.J*P.p₁^2 ∣ S.D*P.cols U.a) ∧
  (∀ w j d x y, let W := P.entry₀
    Fintype.card {c : Fin W.c.val //
      (W.letters w (finProdFinEquiv (d,c),j),
       W.letters w (finProdFinEquiv (finRotate _ d,c),j)) = (x,y)} = W.c.val / base.val^2) ∧
  (∀ w j d x y, let W := P.entry₁ U.a U.s (P.first_height B e) U.past
    Fintype.card {c : Fin W.c.val //
      (W.letters w (finProdFinEquiv (d,c),j),
       W.letters w (finProdFinEquiv (finRotate _ d,c),j)) = (x,y)} = W.c.val / U.s.val^2) ∧
  (4*P.R₂^2+2 ≤ (R.ell e 0).val ∧
    max (4*P.R₃^2) (9*(R.ell e 0).val^2)+2 ≤ (R.ell e 1).val) ∧
  Continuous F ∧
  (∀ n w, let D := Z.entry e n
      D.instruction.Implements e w ((R.step e n).h w) ∧
      ∀ z, rowLabel (s := (Z.program.phase e n).s.val) (d := D.ratio.val)
        (D.instruction.perm w z) = D.letters w z) ∧
  (∀ T, ContDiff ℝ ∞ (F T).up ∧ ContDiff ℝ ∞ (F T).rev ∧
      LeftInverse (F T).rev (F T).up ∧ LeftInverse (F T).up (F T).rev ∧
      MeasurePreserving (F T).torus area area ∧ MeasurePreserving (F T).torus.symm area area) ∧
  (∀ T n, Both (e.K n) (tail e.d n) (R.T e (bits (control T)) n) (F T))

theorem law : P.Law B e := by
  let U := P.frame B e 1
  let S := P.S U.a
  exact ⟨P.first_entry B e,P.second_entry B e,P.first_height B e,P.second_height B e,
    P.read_word U.a U.s (P.first_height B e) U.past,
    S.classes P.U₀ (P.shape_ok 1 U.a) P.hp₀ P.hp₁,
    fun T => S.actions (P.shape_ok 1 U.a) T P.Keven P.hp₁,
    S.estimates (P.shape_ok 1 U.a) P.hp₁,P.first.div_window P.p₀,S.div_window P.p₁,
    P.cyclic₀,P.exact_cyclic U.a U.s (P.first_height B e) U.past,
    P.late_bounds B e,P.realized B e⟩

end Plan

open Plan Scale
theorem nested_two_step :
    Nonempty (Book Bits) ∧
    (∀ T, HistoryLaws T) ∧ Continuous control ∧ Injective control ∧
    Summable (fun n => (1:ℝ)/p n) ∧ StrictMono E ∧
    (2*chosen.V = 2^(4*E 1) ∧ 2*chosen.K = 2^(4*E 2)) ∧
    (∀ B e, chosen.Law B e ∧
      ¬ ∃ r d : ℕ, r.Prime ∧ countAt (chosen.book B) e 1 = r^2*2^d) :=
  ⟨book_nonempty _,history_laws,control_continuous,control_inj,margin_sum,
    E_mono,chosen_sizes,fun B e => ⟨chosen.law B e,multiplicity B e⟩⟩

end ToralAbC.Nested
