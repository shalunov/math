import IU222CrowdRead
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Expansion
open IU863.Labels.Walsh Lean.Grind.OrderedRing
open IU863.Labels.Walsh (total)
set_option maxHeartbeats 14000000
variable {m l a b : N M} {s t : Real M} {P Q : Real M → Prop}
    {F C : Real M → Z M} {G : N M → Real M → Z M}


theorem crowd_volume (p : Region M P) (q : Region M Q) (x : Local m P) (y : Local m Q)
    (h : 8 * mass m (weight P) ≤ volume m) (w : ∀ s, Q s → Crowded (half M) P s) :
    9 * mass m (weight Q) ≤ 4 * mass m (weight P) := by
  obtain ⟨l,g,r⟩ := wired m
  have u := paired_norm r (centerR m p) (centerL x) (center0 m p)
  rw [variance m p] at u
  have j := vol_pos m
  have b := vol_pos l
  have c := scaleMass q y g
  have t := mul_le_mul_of_nonneg_left (crowd_lower p q h w l)
    (show 0 ≤ volume m by grind)
  have f := mul_nonneg (show 0 ≤ volume l * volume m by have := mul_pos b j; grind)
    (IU863.Labels.Walsh.square (mass m (weight P)))
  have a := congrArg (fun x => x * (volume m * volume m)) c
  apply cancel_le (mul_pos b (mul_pos j j))
  grind

theorem eight (M : Model.{u}) : volume (three M) = 8 := by
  have j : three M = S (S (S 0)) := by
    unfold three twice
    rw [show (1:N M) = S 0 from rfl,ps,p0,ps,ps,p0]
  rw [j,volS,volS,volS,vol0]
  grind

theorem contraction (p : Region M P) (q : Region M Q) (x : Local m P) (y : Local m Q)
    (h : stretch (size P m) (three M) ≤ pow m)
    (w : ∀ s, Q s → Crowded (half M) P s) :
    twice (size Q m) ≤ size P m := by
  have t := nle.mpr h
  have e : num (pow (three M)) = 8 := eight M
  rw [num_stretch,e] at t
  have v := crowd_volume p q x y (by rw [massSize p x]; unfold volume; grind) w
  rw [massSize p x,massSize q y] at v
  have := nn (size Q m)
  apply nle.mp
  rw [twice,nadd]
  grind

theorem no_pressure (M : Model.{u}) : ¬ FinitePressure (three M) (half M) := by
  rintro ⟨m,P,Q,p,q,x,y,w,h,v⟩
  have t := nle.mpr (contraction p q x y h w)
  have b := nle.mpr h
  have k := nltZ.mpr v
  have e : num (pow (three M)) = 8 := eight M
  rw [twice,nadd] at t
  rw [num_stretch,e] at b
  rw [stretch_s,nadd,num_stretch,e] at k
  grind

theorem no_revelation {G : M.obj} {x C E : Real M} {n : N M} (ad : AD M)
    (o : Obstruction x n G C E) : ¬Eventual G n :=
  fun h => no_pressure M (eventual_pressure ad o h (half M))

end Expansion
end IU222FO.Decode
