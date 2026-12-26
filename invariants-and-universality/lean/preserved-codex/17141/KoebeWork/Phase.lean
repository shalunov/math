import KoebeWork.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! Developing a consistent direction on every dart. First integrate within
each vertex link. The remaining mismatch of frames is a closed cochain
on the primal graph with values in ℝ modulo 2π. -/

namespace PlanarHost.PackingData
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V} (P : PackingData G a b c)
variable {r : V → ℝ}

theorem beta_pi (hr : ∀ i, 0 < r i) (d : G.Dart) :
    (P.beta r d : Angle) + (P.beta r (P.rot d) : Angle) +
      (P.beta r (P.rot (P.rot d)) : Angle) = (π : Angle) := by
  rw [← Angle.coe_add, ← Angle.coe_add, P.beta_sum hr]
  split
  · rw [Angle.coe_neg,Angle.neg_coe_pi]
  · rfl

structure Frame (r : V → ℝ) (s : G.Dart → Angle) : Prop where
  reverse : ∀ d, s d.symm = s d + (π : Angle)
  pivot : ∀ d, s (P.turn d) = s d + (P.beta r d : Angle)

theorem frame [Fintype V] (hr : P.Balanced r) : ∃ s : G.Dart → Angle, P.Frame r s := by
  have good (x : V) :
      ∑ d ∈ star (G:=G) x, Angle.coeHom (P.beta r d) = 0 := by
    have hx := sub_eq_zero.mp (hr.2 x)
    rw [← map_sum, hx]
    change (P.goal x : Angle) = 0
    unfold goal
    split
    · exact Angle.coe_zero
    · exact Angle.coe_two_pi
  obtain ⟨l,hl⟩ := P.local_phase (P.integrates ℤ) (fun d => Angle.coeHom (P.beta r d)) good
  have rev (d : G.Dart) : l d.symm = l (P.rot d) + (P.beta r (P.rot d) : Angle) := by
    rw [← P.turn_rot d]
    exact hl _
  let f (d : G.Dart) := l d + (π : Angle) - l d.symm
  have skew (d) : f d.symm = -f d := by
    unfold f
    rw [Dart.symm_symm, neg_sub, sub_add_eq_sub_sub, sub_eq_add_neg (l d.symm - l d), Angle.neg_coe_pi]
    abel
  have closed (d) : f d + f (P.rot d) + f (P.rot (P.rot d)) = 0 := by
    have ht := P.beta_pi hr.1 d
    simp only [f,rev,rot_three]
    calc
      _ = (π : Angle) + π + π -
          ((P.beta r d : Angle) + (P.beta r (P.rot d) : Angle) +
            (P.beta r (P.rot (P.rot d)) : Angle)) := by abel
      _ = 0 := by rw [ht,Angle.coe_pi_add_coe_pi,zero_add,sub_self]
  obtain ⟨g,hg⟩ := P.exactPotential f skew closed
  refine ⟨fun d => l d + g d.fst, ?_, ?_⟩
  · intro d
    have hd := hg d
    unfold f at hd
    change l d.symm + g d.snd = l d + g d.fst + (π : Angle)
    rw [← eq_sub_iff_add_eq.mp hd]
    abel
  · intro d
    rw [hl,P.turn_fst]
    change l d + (P.beta r d : Angle) + g d.fst = _
    abel

def unit (a : Angle) : ℂ := (a.cos : ℂ) + (a.sin : ℂ) * Complex.I

theorem unit_coe (x : ℝ) : unit x = Complex.exp (x * Complex.I) := by
  simp only [unit,Angle.cos_coe,Angle.sin_coe,Complex.exp_ofReal_mul_I]

theorem unit_add (a : Angle) (x : ℝ) :
    unit (a + (x : Angle)) = unit a * Complex.exp (x * Complex.I) := by
  induction a using Angle.induction_on with
  | _ a => rw [← Angle.coe_add,unit_coe,unit_coe,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem unit_norm (a : Angle) : ‖unit a‖ = 1 := by
  induction a using Angle.induction_on with
  | _ a => rw [unit_coe,Complex.norm_exp_ofReal_mul_I]

variable {P} {s : G.Dart → Angle}
theorem Frame.walk (hs : P.Frame r s) (d : G.Dart) :
    s (P.rot d) = s d + ((π - P.beta r (P.rot d) : ℝ) : Angle) := by
  have h := hs.pivot (P.rot d)
  rw [P.turn_rot,hs.reverse] at h
  rw [Angle.coe_sub,← add_sub_assoc,h,add_sub_cancel_right]

end
end PlanarHost.PackingData
