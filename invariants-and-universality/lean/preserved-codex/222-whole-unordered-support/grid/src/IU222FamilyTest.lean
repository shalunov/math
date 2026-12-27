import IU222FamilyNear
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


open Directions
variable {B D : N M → Real M → Z M} {H R : Z M} {z : N M}
local notation "Σₜ" => IU863.Labels.Walsh.total


theorem norm_witness (p : ZR A₀) (q : ZR B₀) (m : N M) :
    4 * dot m A₀ B₀ ≤ 4 * energy m A₀ + energy m B₀ := by
  have a := massLe m ((zrC 4).mul (p.mul q))
    (((zrC 4).mul (p.mul p)).add (q.mul q))
    (fun r => by have := IU863.Labels.Walsh.square (2*A₀ r-B₀ r); grind)
  rw [massAdd _ ((zrC _).mul (p.mul p)) (q.mul q),
    massMul _ (p.mul p),massMul _ (p.mul q)] at a
  exact a

theorem dot_diff {X : Real M → Z M} (p : ZR A₀) (q : ZR B₀) (r : ZR X) (m : N M) :
    dot m (fun s => A₀ s - B₀ s) X = dot m A₀ X - dot m B₀ X := by
  unfold dot
  rw [← mass_sub _ (p.mul r) (q.mul r)]
  exact massEq _ fun _ => by grind

theorem lower_total (p : Family B) (q : ZR A₀)
    (a : i < n) (v : ∀ j, j < n → 0 ≤ dot m (B j) A₀)
    (w : dot m (B i) A₀ = R) : R ≤ dot m (Σₜ n B) A₀ := by
  have d : ZI (fun j => dot m (B j) A₀) :=
    Family.integral (G:=fun j s => B j s * A₀ s) (fun _ _ _ _ j s => (p j s).mul (q s)) m
  have f : ZI (fun j => oneAt (j=i) R) :=
    fun _ _ _ j => oneD (j.eq (Num.const _)) (ZV.const _)
  have h := sumLe (n:=n) f d (by
    intro j l
    by_cases e : j = i
    · subst j; rw [one_yes rfl,w]; grind
    rw [one_no e]
    exact v j l)
  rw [sumPoint,one_yes a] at h
  unfold dot
  rw [total_mul p q]
  exact h

theorem upper_total (p : Family B) (q : ZR A₀) (a : 0 < n)
    (v : ∀ j, j < n → 2 * num n * dot m (B j) A₀ ≤ R) :
    2 * dot m (Σₜ n B) A₀ ≤ R := by
  have d : ZI (fun j => dot m (B j) A₀) :=
    Family.integral (G:=fun j s => B j s * A₀ s) (fun _ _ _ _ j s => (p j s).mul (q s)) m
  have h := sumLe ((ziC (2*num n)).mul d) (ziC R) v
  rw [sumMul _ d,sumC] at h
  apply cancel_le (show 0 < num n from nltZ.mpr a)
  unfold dot at *
  rw [total_mul p q]
  grind

theorem test_total (p : Family B) (q : Family D) (a : i < n)
    (e : energy m (B i) = R)
    (v : ∀ j, j < n → 0 ≤ dot m (B j) (B i))
    (w : ∀ j, j < n → 2 * num n * dot m (D j) (B i) ≤ R) :
    R ≤ 4 * energy m (fun s => Σₜ n B s - Σₜ n D s) := by
  have z := lower_total p (p.atNat i) a v e
  have y := upper_total q (p.atNat i) (llt (zle i) a) w
  have t := norm_witness ((p.sum n).sub (q.sum n)) (p.atNat i) m
  rw [dot_diff (p.sum n) (q.sum n) (p.atNat i)] at t
  grind

end Switch
end IU222FO.Decode
