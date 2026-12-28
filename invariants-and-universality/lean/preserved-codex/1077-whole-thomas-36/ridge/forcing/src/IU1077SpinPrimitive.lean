import IU1077FlightCentral
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
    (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)

include h hg eq hh line

theorem spin_shadows (n K : ℕ)
    (hn : 2*(K+100*(metric L).span w C δ)*(metric L).width δ < n) :
    (spinning h hg eq hh line n K hn).FiniteShadows := by
  let W := metric L
  intro x
  apply ((W.ball_finite (W.d 1 x + W.slack w C δ)).image (wheel w n)).subset
  rintro _ ⟨a,rfl,big⟩
  change W.span w C δ < W.proj w a 1 x at big
  have t := W.projecting hh line (a := a) (x := 1) (y := x)
    (by unfold span at big; omega)
  refine ⟨W.foot w a 1,?_,(wheel_same w n (W.foot_on w a 1).1).symm⟩
  have m : W.d 1 (W.foot w a 1) ≤ W.d 1 x + W.slack w C δ := by omega
  simpa only [inv_one,one_mul] using W.d_le.mp m

/-- A word with just one large projection has no proper root.
Every element commuting with it acts by an integral shift of
the distinguished marks. -/
theorem jump_primitive {t : L.Q} {M : ℕ}
    (m : (metric L).span w C δ ≤ M) (t0 : t ∉ zpowers w)
    (jump : 10*M < (metric L).proj w 1 1 t)
    (bound : ∀ a ∉ zpowers w, (metric L).proj w a 1 t ≤ M) :
    ¬ IsOfFinOrder t ∧ zpowers t = axisGroup t := by
  let n := 2*(0+100*(metric L).span w C δ)*(metric L).width δ+1
  let P := spinning h hg eq hh line n 0 (Nat.lt_succ_self _)
  have j : P.Launch t M := launch_transverse h hg eq hh line m t0 jump bound n 0 _
  have fin : P.FiniteShadows := spin_shadows h hg eq hh line n 0 _
  refine ⟨P.flight_regular j,le_antisymm (zpowers_le.mpr (along _).property) ?_⟩
  intro y hy
  have c : Commute y t := mem_centralizer_singleton_iff.mp hy
  obtain ⟨k,e⟩ := P.central_mark j fin c
  let z := (t^k)⁻¹ * y
  have r : P.R 1 = P.R z := by
    have b := (P.spin_left _ _ (t^k)⁻¹).mpr e
    rwa [inv_mul_cancel] at b
  have st : (1 : L.Q)⁻¹*z ∈ zpowers w := wheel_identifies h hg eq (n := n) (Nat.succ_ne_zero _) r
  rw [inv_one,one_mul,eq] at st
  have f : Commute z t := (((Commute.refl t).zpow_left k).inv_left).mul_left c
  have ze : z = 1 := by
    by_contra nz
    apply t0
    rw [eq]
    apply no_cross h hg st nz
    rwa [MulAut.conj_apply,← f.eq,mul_inv_cancel_right]
  exact ⟨k,inv_mul_eq_one.mp ze⟩

end
end IU1077.Cap.Filling
