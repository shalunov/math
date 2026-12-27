import IU222ReserveFit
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

open Likelihood

open Switch (prodN prod0 prodS prodD)
variable {t u₀ : N M}

def gross (n z i : N M) := weighted (weighted n i) (Decode.square z)

theorem fit_gain {u v : N M} (f : fit n z b u v) (x : 0 < z) (w : 0 < n) (e : i ≤ z)
    (a : N M) : fit n z (plus b a) (weighted u (gross n z i)) (weighted v (adj n z a i)) := by
  obtain ⟨h,l,y,k,t⟩ := f
  let m := expN (weighted (four M) n) h
  let c := Decode.square z
  have s : 0 < num c := nltZ.mpr (wt_positive x x)
  have r : 1 ≤ num n := nle.mpr (Sle.mpr w)
  have j : 2*num l ≤ num c := by
    have h := nle.mpr k; rw [twice,nadd] at h; unfold c; grind
  have u₀ := fit_big (nn u) s j t
  by_cases d : twice (plus l a) ≤ c
  · have q : twice a ≤ c := ll (sum_mono (leQ _ _) (leQ _ _)) d
    have p := ll (leP _ _) q
    refine ⟨h,plus l a,?_,d,?_⟩
    · have z := nle.mpr y
      apply nle.mp; simp only [twice,nadd] at z ⊢; grind
    have z₀ := fit_small (nn u) (nn (weighted n i)) (nn l) (nn a) (nle.mpr p) t
    have eq := congrArg num (rest p)
    rw [nadd] at eq
    have c₀ : num (IU823FO.cut c a) = num c - num a := by grind
    unfold c at c₀
    rw [nweight,adj,ite_eq_left q,nweight v,nadd,gross,nweight,
      wt_swap n,nweight (weighted n i),c₀]
    exact z₀
  refine ⟨S h,0,?_,?_,?_⟩
  · have z₀ := nle.mpr y
    have k₀ := nltZ.mpr ((split_lt _ _).resolve_right d)
    unfold c at k₀
    apply nle.mp; simp only [twice,nadd,n0,wt_s] at z₀ k₀ ⊢; grind
  · rw [twice,p0]; exact zle _
  have t₀ : num u * num (gross n z i) ≤
      num (expN (weighted (four M) n) (S h)) * (num v * num (adj n z a i)) := by
    rw [expS,nweight,nweight (four M) n,val_four]
    by_cases q : twice a ≤ c
    · have p := ll (leP _ _) q
      have a₀ := congrArg num (rest p)
      rw [nadd] at a₀
      have n₀ := nle.mpr q; rw [twice,nadd] at n₀
      have g := fit_reset (R:=num (weighted n i)) (A:=num a)
        (D₀:=num (IU823FO.cut c a)) u₀ (nn v) (nn m) (nn _) (nn c) r (by grind) (by grind)
      rw [adj,ite_eq_left q,wt_swap n,gross,nweight,nweight (weighted n i)]
      exact g
    rw [adj,ite_eq_right q]
    have g : gross n z i ≤ weighted n (cubeScale z) := by
      rw [gross,wt_assoc]; exact wt_monoR _ (wt_monoL _ e)
    have a₀ := mul_le_mul_of_nonneg_left (nle.mpr g) (nn u)
    rw [nweight] at a₀
    have l₀ := mul_le_mul_of_nonneg_right u₀ (mul_nonneg (nn n) (nn (cubeScale z)))
    have t₁ := mul_nonneg (nn u) (mul_nonneg (nn n) (nn (cubeScale z)))
    grind
  have f₀ := mul_le_mul_of_nonneg_right t₀ (nn (Decode.square z))
  rw [n0,nweight u,nweight v]
  grind

end Stopping
end IU222FO.Decode
