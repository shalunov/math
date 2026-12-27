import IU881FinitePrefixCore
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def comparisonCore := prefixClosed (allFlipNames d)

theorem comparison_core_full (ad : AD M) : fullEvent M d.μ (comparisonCore d) :=
  prefix_closed_full d.m (all_flip_full d ad)

theorem comparison_core_closed {x y : Real M} (h : M.mem x.v (comparisonCore d))
    (s : IU222FO.TailEq x y) : M.mem y.v (comparisonCore d) := by
  obtain ⟨k,e⟩ := s
  apply (prefix_closed_mem y).mpr
  intro l z t
  exact (prefix_closed_mem x).mp h (plus k l) z
    (fun i u => (e i (ll (leP k l) u)).trans (t i (ll (leQ k l) u)))

theorem same_after_series (x : Real M) (h : M.mem x.v (comparisonCore d)) (k : N M) :
    ∀ y, sameAfter k y x → ¬ rowOverflow (tapeDistance d x y) := by
  have g (l : N M) (y) (t : sameAfter l y x) :=
    (prefix_closed_mem x).mp h l y (fun i v => (t i v).symm)
  apply D.ind (r:=fun n => ∀ y, sameAfter n y x → ¬ rowOverflow (tapeDistance d x y)) _ _ _ k
  · apply D.allR
    have y := RV.view (V.last (base M))
    exact (sameAfterD (Num.norm (V.root M)).up y (RV.const x)).imp ((overflowD d (RV.const x) y).neg)
  · intro y t
    have e : y = x := Real.by_bit (fun i => t i (zle i))
    subst y
    have a := all_flip_series d x (g 0 x t) 0
    have b := a
    rw [tape_distance_symm] at b
    exact (row_bounded (distance_bank d x x)).mpr (distance_trans d a b)
  intro n ih y s
  rcases (same_step n y x).mp s with u|u
  · exact ih y u
  have z := (row_bounded (distance_bank d x (orbitFlip n y))).mp (ih _ u)
  have b := all_flip_series d (orbitFlip n y) (g n _ u) n
  rw [orbitFlip_invol] at b
  exact (row_bounded (distance_bank d x y)).mpr (distance_trans d z b)

/-- The exceptional set is chosen once for all model-finite changes,
including changes past every standard finite bound. -/
theorem prefix_comparison (x y : Real M) (h : M.mem x.v (comparisonCore d))
    (s : IU222FO.TailEq x y) : CutSummable M (tapeDistance d x y) := by
  obtain ⟨k,t⟩ := s
  exact (row_bounded (distance_bank d x y)).mp
    (same_after_series d x h k y (fun i u => (t i u).symm))

end IU881.Freeze
