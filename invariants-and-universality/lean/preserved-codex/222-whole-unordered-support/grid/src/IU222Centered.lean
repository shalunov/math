import IU222RankLaw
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

def errorAt (B : N M → Real M → N M) (a b i : N M) (r : Real M) :=
  Decode.square (Decode.gap (weighted a (B i r)) b)

theorem errorD (v : Indices M B) (a b : N M) : Indices M (errorAt B a b) :=
  fun i r => let h := gapD (weightedD (Num.const a) (v i r)) (Num.const b)
             weightedD h h

def normSq (B : N M → Real M → N M) (i : N M) (r : Real M) := Decode.square (B i r)

theorem normSqD (v : Indices M B) : Indices M (normSq B) :=
  fun i r => weightedD (v i r) (v i r)

theorem expansion_error (v : Indices M B) (a b n : N M) (r : Real M) :
    num (tally (errorAt B a b) n r) =
      num a * num a * num (tally (normSq B) n r) +
      (-(2*num a*num b))*num (tally B n r) + num n * (num b*num b) := by
  have u : ZI (fun i => num (B i r)) := fun _ _ _ i => ZV.nat (v i (RV.const r))
  let c := num a * num a
  let e := -(2*num a*num b)
  let l := num b * num b
  have t : ZI (fun i => num (normSq B i r)) :=
    fun _ _ _ i => ZV.nat (normSqD v i (RV.const r))
  have f : ZI (fun i => num (errorAt B a b i r)) :=
    fun _ _ _ i => ZV.nat (errorD v a b i (RV.const r))
  have h := sumEq (n:=n) f ((((ziC c).mul t).add ((ziC e).mul u)).add (ziC l)) (by
    intro i _
    rw [errorAt,Switch.δ_gap,Switch.δ,nweight,normSq,Decode.square,nweight]
    unfold c e l
    grind)
  rw [sumAdd _ (((ziC c).mul t).add ((ziC e).mul u)) (ziC l),
      sumAdd _ ((ziC c).mul t) ((ziC e).mul u),sumMul _ t,sumMul _ u,sumC] at h
  rw [tally_cast (errorD v _ _),tally_cast (normSqD v),tally_cast v]
  exact h

theorem centered_bound (v : Indices M B) (r : Real M)
    (a : z ≤ tally B n r) (b : tally B n r ≤ plus z n) (w : j ≤ z) :
    tally (errorAt B n z) n r ≤ plus
      (weighted (Decode.square n) (tally (errorAt B 1 j) n r))
      (twice (weighted (cubeScale n) z)) := by
  have x := expansion_error v n z n r
  have y := expansion_error v 1 j n r
  rw [n1] at y
  have m := nle.mpr b; rw [nadd] at m
  have s := mul_nonneg (nn n) (IU863.Labels.Walsh.square (num n * num j - num z))
  have l := mul_le_mul_of_nonneg_left (nle.mpr a) (mul_nonneg (nn n) (nn z))
  have u := mul_le_mul_of_nonneg_left m
    (mul_nonneg (IU863.Labels.Walsh.square (num n)) (nn j))
  have t := mul_le_mul_of_nonneg_left (nle.mpr w)
    (mul_nonneg (IU863.Labels.Walsh.square (num n)) (nn n))
  have f := congrArg (fun t => num n * num n * t) y
  apply nle.mp
  simp only [twice,nadd,nweight,nCube,Decode.square]
  grind

def fineCost (B : N M → Real M → N M) (n z : N M) (r : Real M) :=
  plus (tally (errorAt B n z) n r) (twice (weighted n z))

theorem sum_squares_bound (v : Indices M B) (r : Real M) (h : 0 < n)
    (b : tally B n r ≤ plus z n) :
    weighted n (tally (normSq B) n r) ≤ plus (Decode.square z) (fineCost B n z r) := by
  have x := expansion_error v n z n r
  have m := nle.mpr b; rw [nadd] at m
  have l := mul_le_mul_of_nonneg_left m (mul_nonneg (nn n) (nn z))
  have t := mul_le_mul_of_nonneg_right (show 1 ≤ num n from nle.mpr (Sle.mpr h))
    (nn (tally (errorAt B n z) n r))
  apply nle.mp
  apply cancel_le (show 0 < num n from nltZ.mpr h)
  simp only [nweight,nadd,Decode.square,fineCost,twice]
  grind

end Stopping
end IU222FO.Decode
