import IU222PredictableCapital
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

def crossed (P : Real M → Prop) (X Y : Real M → Real M) (d : N M) (g : Fn M)
    (a t z i : N M) (r : Real M) :=
  P r ∧ quota z a i ≤ capital P X Y d g a t z i r

theorem crossedD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    {a t z i : Γ → N M} {r : Γ → Real M} (v : Num A a) (b : Num A t)
    (l : Num A z) (e : Num A i) (u : RV A r) :
    D A (fun k => crossed P X Y d g (a k) (t k) (z k) (i k) (r k)) :=
  (p u).and ((quotaD l v e).le (capitalD p x y w v b l e u))

theorem crossed_mono (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (e : crossed P X Y d g a t z i r) (l : i ≤ m) : crossed P X Y d g a t z m r := by
  obtain ⟨k,rfl⟩ := IU821FO.apart l
  refine D.ind (r:=fun k => crossed P X Y d g a t z (plus i k) r) ?_ ?_ ?_ k
  · exact crossedD p x y w (Num.const _) (Num.const _) (Num.const _)
      ((Num.const _).add (Num.norm (V.root _))) (RV.const _)
  · rwa [p0]
  intro j h; rw [ps]
  refine ⟨e.1,?_⟩
  rw [capS p x y w,quota_s,wager,ite_eq_left (Or.inr h.2)]
  exact wt_monoL _ h.2

theorem cap_integral (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (w : Chart d g) (v : 0 < z) (a t m : N M) :
    Under (layers (capital P X Y d g a t z m) (maxCap d z m) P)
      (timesCost (expN (cubeScale z) m) (units P)) := by
  let F := capital P X Y d g a t z
  let L := fun i => layers (F i) (maxCap d z i) P
  let H := fun i => timesCost (expN (cubeScale z) i) (units P)
  have u : Tabulated M L :=
    fun i k => indexedLayersD p (capD p x y w a t z) (expD (Num.const _) i) i k
  have h : Tabulated M H := fun i k => weightedD (expD (Num.const _) i)
    ((units_ad ad).code (P:=fun _ => P) k (p (RV.view (V.last _))))
  apply prefix_compare u h
  · unfold H
    rw [exp0]
    exact flat_mean ad p (fun r => capD p x y w a t z (Num.const 0) r)
      (cap_bound p x y w a t z 0) (fun r _ => cap0 p x y w _ _ _ r)
  intro i _ ih
  refine (cap_integral_step ad p x y w v a t i).trans
    ((ih.scale _).trans (exact_under ?_))
  intro k; unfold H timesCost
  rw [expS,wt_comm _ (cubeScale z),wt_assoc]
  exact refl _

theorem crossed_mass (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (w : Chart d g) (v : 0 < z) (a t m : N M) :
    MassLE (crossed P X Y d g a t z m) P a 1 := by
  have u : Region M (crossed P X Y d g a t z m) :=
    fun r => crossedD p x y w (Num.const _) (Num.const _) (Num.const _) (Num.const _) r
  have l := layer_markov ad p (fun r => capD p x y w a t z (Num.const m) r)
    (cap_bound p x y w a t z m) (quota z a m)
  have q := (mass_iff_under u p _ _).mpr (l.trans (cap_integral ad p x y w v a t m))
  rw [quota,wt_comm] at q
  exact mass_scale_down (exp_pos (wt_positive v (wt_positive v v)) m)
    (.inl (wt_one _).symm) q

end Stopping
end IU222FO.Decode
