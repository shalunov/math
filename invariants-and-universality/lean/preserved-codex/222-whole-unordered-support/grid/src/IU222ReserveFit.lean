import IU222CapitalLaw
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

def fit (n z b u v : N M) :=
  ∃ h l : N M, plus (weighted h (Decode.square z)) (twice l) ≤ twice b ∧
    twice l ≤ Decode.square z ∧
    num u * (num (Decode.square z) - num l) ≤
      num (expN (weighted (four M) n) h) * num v * num (Decode.square z)

theorem fitD {n z b u v : Γ → N M} (q : Num A n) (y : Num A z) (r : Num A b)
    (e : Num A u) (t : Num A v) :
    D A (fun i => fit (n i) (z i) (b i) (u i) (v i)) := by
  let h := (Num.norm (V.last A)).up
  let l := Num.norm (V.last A.up)
  let k := weightedD y.up.up y.up.up
  let m := expD (weightedD (Num.const (four M)) q.up.up) h
  exact D.exN (D.exN ((((weightedD h k).add (l.add l)).le (r.up.up.add r.up.up)).and
    (((l.add l).le k).and (((ZV.nat e.up.up).mul ((ZV.nat k).sub (ZV.nat l))).le
      (((ZV.nat m).mul (ZV.nat t.up.up)).mul (ZV.nat k))))))

theorem fit_start (n z : N M) : fit n z 0 1 1 := by
  refine ⟨0,0,?_,?_,?_⟩
  · rw [wt_zero,zp]; exact refl _
  · rw [twice,p0]; exact zle _
  rw [exp0,n0,n1]; grind

theorem fit_rest {u v : N M} (l : fit n z b u v) (j a : N M) :
    fit n z (plus b a) (weighted u j) (weighted v j) := by
  obtain ⟨h,c,e,k,t⟩ := l
  refine ⟨h,c,ll e (sum_mono (leP _ _) (leP _ _)),k,?_⟩
  have f := mul_le_mul_of_nonneg_right t (nn j)
  rw [nweight,nweight v]; grind

theorem fit_small {U V H Z₀ A L R : Z M} (u : 0 ≤ U) (r : 0 ≤ R)
    (l : 0 ≤ L) (a : 0 ≤ A) (b : A ≤ Z₀)
    (e : U*(Z₀-L) ≤ H*V*Z₀) :
    U*(R*Z₀)*(Z₀-(L+A)) ≤ H*(V*(R*(Z₀-A)))*Z₀ := by
  have y := mul_le_mul_of_nonneg_right e (mul_nonneg r (show 0 ≤ Z₀-A by grind))
  have t := mul_nonneg (mul_nonneg u r) (mul_nonneg l a)
  grind

theorem fit_big {U V H Z₀ L : Z M} (u : 0 ≤ U)
    (z : 0 < Z₀) (l : 2*L ≤ Z₀)
    (e : U*(Z₀-L) ≤ H*V*Z₀) :
    U ≤ 2*H*V := by
  have y := mul_le_mul_of_nonneg_left l u
  apply cancel_le z
  grind

theorem fit_reset {U V H Z₀ N A R D₀ : Z M} (e : U ≤ 2*H*V) (v : 0 ≤ V)
    (h : 0 ≤ H) (r : 0 ≤ R) (z : 0 ≤ Z₀) (n : 1 ≤ N)
    (a : 2*A ≤ Z₀) (d : D₀ = Z₀ - A) :
    U*(R*Z₀) ≤ (H*(4*N)) * (V*(R*D₀)) := by
  have t := mul_le_mul_of_nonneg_right e (mul_nonneg r z)
  have b : Z₀ ≤ 2*N*D₀ := by
    have q := mul_le_mul_of_nonneg_right n (show 0 ≤ D₀ by grind)
    grind
  have j := mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg h v) r)
  grind

end Stopping
end IU222FO.Decode
