import IU222DebitScale
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

def cold (P : Real M → Prop) (X Y : Real M → Real M) (o d j : N M)
    (r : Real M) := ¬ HighBlock P X Y o d j (X r) (Y r)

theorem coldD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) : ChoiceDef M (cold P X Y o d) :=
  fun j r => (highD p x y o d j (x r) (y r)).neg

theorem cold_le (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (e : cold P X Y o d j r) (v : four M ≤ z) :
    let R := digitScore P X Y o d z j (digitWord o d j (X r)) r
    num z ≤ 4 * num (IU823FO.cut z R) := by
  intro R
  have q := rank_spec p x y (digitTests x) (digitQuery o d j (digitWord o d j (X r))) z
    (baseAt o d j) r
  have n : plus R (IU823FO.cut z R) = z := rest q.2
  have a := congrArg num n; rw [nadd] at a
  have b : (4:Z M) ≤ num z := by
    have b := nle.mpr v; simp only [four,twice,nadd,n1] at b; grind
  rcases casesN R with f|⟨c,f⟩
  · rw [f,n0] at a; grind
  have h : weighted 1 z ≤ weighted c (S 1) → False := by
    intro l
    have g : c < R := by rw [f]; exact next _
    exact e (above_down (not_not.mp (q.1.2 _ g)) (llt (zle _) (next _)) l)
  have t := nltZ.mpr ((split_lt _ _).resolve_right h)
  rw [one_mul,nweight,ns,n1] at t
  rw [f,ns] at a
  grind

theorem cold_step (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d j a : N M) (r : Real M) (v : four M ≤ z) (B : N M → Real M → N M) :
    num z * oneAt (cold P X Y o d j r) (num (strain P X Y o d a z B j r)) ≤
      4 * num (Penalty P X Y o d a z B j r) +
      num z * num (Realized P X Y o d a z B j r) := by
  have t := nn (Penalty P X Y o d a z B j r)
  by_cases e : cold P X Y o d j r
  · rw [one_yes e]
    by_cases g : Digit X o d j a r
    · unfold Digit at g; subst a
      have l := mul_le_mul_of_nonneg_right (cold_le p x y e v)
        (nn (strain P X Y o d (digitWord o d j (X r)) z B j r))
      have h := mul_nonneg (nn z) (nn (Realized P X Y o d (digitWord o d j (X r)) z B j r))
      unfold Penalty reserve bill
      rw [nweight]; grind
    unfold Realized spent off; rw [ite_eq_right g]; grind
  rw [one_no e]
  have := mul_nonneg (nn z) (nn (Realized P X Y o d a z B j r))
  grind

end Stopping
end IU222FO.Decode
