import IU222AdjustedMean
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

def expN (a : N M) := prodN (fun _ => a)
theorem expD {a i : Γ → N M} (v : Num A a) (w : Num A i) :
    Num A (fun t => expN (a t) (i t)) :=
  Num.iter (s:=fun t _ c => weighted c (a t)) (Num.const _) w
    (weightedD (Num.norm (V.last _)) v.up.up)
theorem exp0 (a : N M) : expN a 0 = 1 := prod0 (graph_exists (Num.const _))
theorem expS (a i : N M) : expN a (S i) = weighted (expN a i) a :=
  prodS (graph_exists (Num.const _)) _
theorem exp_pos (a : 0 < z) (i : N M) : 0 < expN z i := by
  refine D.ind (r:=fun i => 0 < expN z i)
    ((Num.const _).lt (expD (Num.const _) (Num.norm (V.root _)))) ?_ ?_ i
  · rw [exp0]; exact next _
  intro i h; rw [expS]; exact wt_positive h a

def quota (z a i : N M) := weighted a (expN (cubeScale z) i)
theorem quotaD {z a i : Γ → N M} (v : Num A z) (w : Num A a) (e : Num A i) :
    Num A (fun t => quota (z t) (a t) (i t)) :=
  weightedD w (expD (weightedD v (weightedD v v)) e)
theorem quota_s (z a i : N M) : quota z a (S i) = weighted (quota z a i) (cubeScale z) := by
  rw [quota,quota,expS,wt_assoc]

def wager (z a t i c b : N M) :=
  weighted c (if i < t ∨ quota z a i ≤ c then cubeScale z else b)

theorem wagerD {z a t i c b : Γ → N M} (v : Num A z) (w : Num A a) (e : Num A t)
    (u : Num A i) (l : Num A c) (h : Num A b) :
    Num A (fun r => wager (z r) (a r) (t r) (i r) (c r) (b r)) :=
  weightedD l (Num.cond ((u.lt e).or ((quotaD v w u).le l))
    (weightedD v (weightedD v v)) h)

def capital (P : Real M → Prop) (X Y : Real M → Real M) (d : N M) (g : Fn M)
    (a t z i : N M) (r : Real M) :=
  iter 1 (fun j c => wager z a t j c (stake P X Y d g z j r)) i

theorem capitalD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    {a t z i : Γ → N M} {r : Γ → Real M} (v : Num A a) (b : Num A t)
    (l : Num A z) (e : Num A i) (u : RV A r) :
    Num A (fun k => capital P X Y d g (a k) (t k) (z k) (i k) (r k)) := by
  let j := (Num.norm (V.last A)).up
  exact Num.iter (s:=fun k j c => wager (z k) (a k) (t k) j c (stake P X Y d g (z k) j (r k)))
    (Num.const _) e (wagerD l.up.up v.up.up b.up.up j (Num.norm (V.last _))
      (stakeD p x y w l.up.up j u.up.up))

theorem capD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (a t z : N M) : Indices M (capital P X Y d g a t z) :=
  fun i r => capitalD p x y w (Num.const _) (Num.const _) (Num.const _) i r

theorem cap_step (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (a t z : N M) (r : Real M) :
    Step (fun j c => wager z a t j c (stake P X Y d g z j r)) :=
  fun j c => wagerD (Num.const _) (Num.const _) (Num.const _) j c
    (stakeD p x y w (Num.const _) j (RV.const _))

theorem cap0 (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (a t z : N M) (r : Real M) : capital P X Y d g a t z 0 r = 1 :=
  iter_zero _ (cap_step p x y w a t z r)

theorem capS (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (a t z i : N M) (r : Real M) :
    capital P X Y d g a t z (S i) r =
      wager z a t i (capital P X Y d g a t z i r) (stake P X Y d g z i r) :=
  iter_succ _ (cap_step p x y w a t z r) _

end Stopping
end IU222FO.Decode
