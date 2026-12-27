import IU222Capital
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

theorem stake_known (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (z i : N M) (u : Y r = Y s) (h : Agree (X r) (X s) (baseAt 0 d (S i))) :
    stake P X Y d g z i r = stake P X Y d g z i s := by
  have l := h.mono (base_mono 0 d (.inr (next i)))
  have v : risk P X Y 0 d g z i r = risk P X Y 0 d g z i s :=
    risk_same p x y w (fun _ _ => rank_fixed u l)
  rw [stake,stake,v,actual,actual,(digit_eq l).mpr h]
  exact congrArg _ (show digitScore P X Y 0 d z i (digitWord 0 d i (X s)) r =
    digitScore P X Y 0 d z i (digitWord 0 d i (X s)) s from rank_fixed u l)

theorem cap_known (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (a t z j : N M) : Known P X Y (baseAt 0 d j) (capital P X Y d g a t z j) := by
  intro r s _ _ u h
  let F := capital P X Y d g a t z
  have e : Indices M F := capD p x y w a t z
  refine D.ind (r:=fun i => i ≤ j → F i r = F i s) ?_ ?_ ?_ j (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((e i (RV.const r)).eq (e i (RV.const s)))
  · intro _; unfold F; rw [cap0 p x y w,cap0 p x y w]
  intro i v l
  unfold F at *
  rw [capS p x y w,capS p x y w,v (.inr (Sle.mp l)),stake_known p x y w z i u
    (h.mono (base_mono _ _ l))]

def maxCap (d z : N M) := expN (weighted (pow d) (cubeScale z))

theorem cap_bound (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (a t z i : N M) (r : Real M) : capital P X Y d g a t z i r ≤ maxCap d z i := by
  let F := capital P X Y d g a t z
  refine D.ind (r:=fun i => F i r ≤ maxCap d z i) ?_ ?_ ?_ i
  · let i := Num.norm (V.root M)
    exact (capD p x y w a t z i (RV.const r)).le (expD (Num.const _) i)
  · unfold F maxCap; rw [exp0,cap0 p x y w]; exact refl _
  intro i h
  unfold F maxCap at *
  rw [capS p x y w,wager,expS]
  apply ll (wt_monoL _ h)
  apply wt_monoR
  split
  · exact ll (.inl (one_mul _).symm) (wt_monoL _ (Sle.mpr (pow_pos _)))
  exact stake_bound p x y d g z i r

theorem cap_integral_step (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (w : Chart d g) (v : 0 < z) (a t i : N M) :
    let F := capital P X Y d g a t z
    Under (layers (F (S i)) (maxCap d z (S i)) P)
      (timesCost (cubeScale z) (layers (F i) (maxCap d z i) P)) := by
  intro F
  have e (i) : IndexD M (F i) := fun r => capD p x y w a t z (Num.const _) r
  apply charge_partition (layers_ad ad (e (S i)) (maxCap d z (S i)))
    (multiply_ad (layers_ad ad (e i) (maxCap d z i)) _) p (e i)
    (fun r _ => cap_bound p x y w a t z i r)
  intro c l
  let Q := fun r => P r ∧ F i r = c
  have q : Region M Q := fun r => (p r).and ((e i r).eq (Num.const _))
  have h : AtDepth P X Y (baseAt 0 d i) Q := by
    refine ⟨fun _ => And.left,fun r s u b e h => and_congr (iff_of_true u b) ?_⟩
    unfold F; rw [cap_known p x y w _ _ _ i _ _ u b e h]
  refine Under.trans (T:=timesCost (weighted (cubeScale z) c) (units Q)) ?_ (exact_under ?_)
  · by_cases j : i < t ∨ quota z a i ≤ c
    · apply flat_mean ad q (e (S i)) (cap_bound p x y w _ _ _ _)
      intro r m
      change F (S i) r = _
      unfold F
      rw [capS p x y w,wager,show capital P X Y d g a t z i r = c from m.2,ite_eq_left j,wt_comm]
    apply stake_mean ad p x y w v q h (e (S i)) (cap_bound p x y w _ _ _ _)
    intro r m
    unfold F
    rw [capS p x y w,wager,show capital P X Y d g a t z i r = c from m.2,ite_eq_right j]
  intro k
  unfold multiply timesCost
  rw [layers_constant (P:=Q) (e i) q l (fun _ h => h.2),wt_assoc]
  exact refl _

end Stopping
end IU222FO.Decode
