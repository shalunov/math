import IU222GuidePenalty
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

def nine (M : Model.{u}) := S (eight M)

theorem nine_val (M : Model.{u}) : num (nine M) = 9 := by
  simp only [nine,ns,eight,four,twice,nadd,n1]; grind

theorem nCube (z : N M) : num (cubeScale z) = num z * (num z * num z) := by
  rw [cubeScale,Decode.square,nweight,nweight]

theorem complement_bound (l : i ≤ z) (v : j ≤ c)
    (x : weighted j z ≤ plus (weighted i c) z) :
    num (IU823FO.cut z i) * num c ≤ num (IU823FO.cut c j) * num z + num z := by
  have a := congrArg num (rest l)
  have b := congrArg num (rest v)
  rw [nadd] at a b
  have u := congrArg (fun t => t * num c) a
  have w := congrArg (fun t => t * num z) b
  have g := nle.mpr x
  rw [nweight,nadd,nweight] at g
  grind

theorem cubic_arith {A B D E L H : Z M} (a : 0 ≤ A) (e : 0 ≤ E)
    (u : 1 ≤ L) (v : L ≤ H) (w : D ≤ E + L) (q : E ≤ H*L)
    (x : A ≤ 2*B + 8*(H*H)) (y : A ≤ (H*H)*(L*L)) :
    D * A ≤ 2 * E * B + 9 * (H*(H*H)) * (L*L) := by
  have p : 0 ≤ L := by grind
  have r : 0 ≤ H := by grind
  have h := IU863.Labels.Walsh.square H
  have t := mul_le_mul_of_nonneg_right w a
  have j := mul_le_mul_of_nonneg_left x e
  have g := mul_le_mul_of_nonneg_left q h
  have i := mul_le_mul_of_nonneg_left y p
  have k := mul_le_mul_of_nonneg_right v (mul_nonneg h (IU863.Labels.Walsh.square L))
  have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u p) (mul_nonneg r h)
  grind

theorem cubic (v : 0 < z) (h : z ≤ c) (l : i ≤ z) (w : j ≤ c)
    (e : weighted j z ≤ plus (weighted i c) z)
    (u : a ≤ Decode.square z)
    (g : weighted a (Decode.square c) ≤
      plus (weighted b (twice (Decode.square z))) (weighted (eight M) (Decode.square c))) :
    weighted (weighted (IU823FO.cut z i) a) (cubeScale c) ≤
      plus (weighted (weighted (IU823FO.cut c j) b) (twice (cubeScale z)))
        (weighted (nine M) (weighted (cubeScale c) (Decode.square z))) := by
  have f := nle.mpr g
  have A : num (eight M) = 8 := by simp only [eight,four,twice,nadd,n1]; grind
  simp only [Decode.square,nadd,nweight,twice,A] at f
  have m := mul_le_mul_of_nonneg_right (nle.mpr (rest_le w)) (nn z)
  have y := mul_le_mul_of_nonneg_left (nle.mpr u) (IU863.Labels.Walsh.square (num c))
  rw [Decode.square,nweight] at y
  have q := cubic_arith (A:=num a * (num c * num c)) (B:=num b * (num z * num z))
    (mul_nonneg (nn _) (IU863.Labels.Walsh.square _)) (mul_nonneg (nn _) (nn _))
    (show 1 ≤ num z from nle.mpr (Sle.mpr v)) (nle.mpr h) (complement_bound l w e)
    m (by grind) (by grind)
  apply nle.mp
  simp only [nweight,nCube,Decode.square,nadd,nine_val,twice]
  grind

end Stopping
end IU222FO.Decode
