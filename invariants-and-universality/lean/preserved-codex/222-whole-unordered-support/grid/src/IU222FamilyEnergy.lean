import IU222LabelImage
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


theorem schwarz_n {F : N M → Z M} (v : 0 < n) (d : ZI F) :
    sum n F * sum n F ≤ num n * sum n (fun i => F i * F i) := by
  let s := sum n F
  let k := num n
  have a := (ziC k).mul (d.mul d)
  have b := (ziC (-2*s)).mul d
  have c := ziC (s*s)
  have p := sumLe (n:=n) (ziC 0) (((ziC k).mul (a.add b)).add c) (by
    intro i _; have := IU863.Labels.Walsh.square (k*F i-s); grind)
  rw [sumC,sumAdd _ ((ziC k).mul (a.add b)) c,sumC,sumMul _ (a.add b),
    sumAdd _ a b,sumMul _ (d.mul d),sumMul _ d] at p
  apply cancel_le (show 0 < k from nltZ.mpr v)
  unfold s k at *
  grind

theorem total_energy (m : N M) (v : 0 < n) (d : Family B) :
    energy m (Σₜ n B) ≤ num n * sum n (fun j => energy m (B j)) := by
  have h := massLe m ((d.sum n).mul (d.sum n)) ((zrC (num n)).mul ((d.mul d).sum n))
    (fun a => schwarz_n v (d.atReal a))
  rw [massMul _ ((d.mul d).sum n),switch (d.mul d)] at h
  exact h

theorem energy_bound (m : N M) (v : 0 < n) (d : Family B) (u : 0 ≤ H)
    (e : ∀ i, i < n → H * energy m (B i) ≤ R) :
    H * energy m (Σₜ n B) ≤ num n * num n * R := by
  have r := mul_le_mul_of_nonneg_left (total_energy m v d) u
  have q := sumLe ((ziC H).mul (d.norm m)) (ziC R) e
  rw [sumMul _ (d.norm m),sumC] at q
  have := mul_le_mul_of_nonneg_left q (nn n)
  grind

theorem mate_sum (o : Obstruction x n G C E) (a : Edge x E r s)
    {J : N M → Z M} (d : ZI J) :
    sum n (fun i => J (mate G n r s i)) = sum n J := by
  let A := fun i j => oneAt (mate G n r s i = j) (J j)
  have p : ZII A := fun _ _ _ _ i j =>
    oneD ((mateD G n (RV.const r) (RV.const s) i).eq j) (d j)
  have q : ZI (fun i => J (mate G n r s i)) :=
    fun _ _ _ i => d (mateD G n (RV.const _) (RV.const _) i)
  have y : ZII (fun j i => A i j) := fun _ _ _ _ j i => p i j
  rw [sumEq q (p.across n) (n:=n) (by
    intro i l
    rw [sumSingle (p.row i) (matching o a l).1 (fun _ _ h => one_no (Ne.symm h) _)]
    exact (one_yes rfl _).symm),exchange p]
  refine sumEq (y.across n) d ?_
  intro j l
  rw [sumSingle (p.col j) (matching o a.rev l).1 (fun i u h => ?_)]
  · exact one_yes (inverse_match o a.rev l) _
  apply one_no
  intro e
  exact h ((inverse_match o a u).symm.trans (congrArg (mate G n s r) e))

end Switch
end IU222FO.Decode
