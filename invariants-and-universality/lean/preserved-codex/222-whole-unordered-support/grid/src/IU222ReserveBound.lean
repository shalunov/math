import IU222ReserveUpdate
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

theorem exp_mono (l : 0 < n) (v : h ≤ b) : expN n h ≤ expN n b := by
  obtain ⟨j,rfl⟩ := IU821FO.apart v
  refine D.ind (r:=fun i => expN n h ≤ expN n (plus h i)) ?_ ?_ ?_ j
  · exact (Num.const _).le (expD (Num.const _) ((Num.const _).add (Num.norm (V.root _))))
  · rw [p0]; exact refl _
  intro i k; rw [ps,expS]
  exact ll k (ll (.inl (wt_one _).symm) (wt_monoR _ (Sle.mpr l)))

def budget (n q a : N M) := twice (weighted (expN (weighted (four M) n) (twice q)) a)

theorem fit_bound {u v : N M} (l : fit n z b u v)
    (w : 0 < n) (x : 0 < z) (e : b ≤ weighted q (Decode.square z)) (f : v ≤ quota z a i) :
    u ≤ weighted (pow (budget n q a)) (expN (cubeScale z) i) := by
  obtain ⟨h,c,k,j,t⟩ := l
  have o := wt_positive x x
  have h₀ : h ≤ twice q := by
    apply cancel_right o
    rw [twice,wt_left_add]
    exact ll (leP _ _) (ll k (sum_mono e e))
  have t₀ := nle.mpr j; rw [twice,nadd] at t₀
  have s := fit_big (nn u) (show 0 < num (Decode.square z) from nltZ.mpr o) (by grind) t
  have y₀ : 0 < four M := by apply nltZ.mp; rw [val_four,n0]; grind
  have y := exp_mono (wt_positive y₀ w) h₀
  have g := nle.mpr (ll (wt_monoL _ y)
    (wt_monoR (expN (weighted (four M) n) (twice q)) f))
  apply ll _ (wt_monoL _ (.inr (pow_high (budget n q a))))
  apply nle.mp
  simp only [quota,nweight,nadd,budget,twice] at g ⊢
  grind

end Stopping
end IU222FO.Decode
