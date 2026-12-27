import IU222CapitalBound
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

def persistentHit (P : Real M → Prop) (X Y : Real M → Real M) (d : N M) (g : Fn M)
    (a t m : N M) (r : Real M) :=
  ∀ z, m < z → crossed P X Y d g a t z m r

theorem persistentD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    {a t m : Γ → N M} {r : Γ → Real M} (v : Num A a) (b : Num A t)
    (l : Num A m) (u : RV A r) :
    D A (fun k => persistentHit P X Y d g (a k) (t k) (m k) (r k)) := by
  let z := Num.norm (V.last A)
  exact D.allN ((l.up.lt z).imp (crossedD p x y w v.up b.up z l.up u.up))

theorem persistent_mass (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (w : Chart d g) (a t : N M) :
    MassLE (fun r => ∃ m, persistentHit P X Y d g a t m r) P a 1 := by
  let F := persistentHit P X Y d g a t
  have f : ChoiceDef M F := fun i r => persistentD p x y w (Num.const _) (Num.const _) i r
  apply mass_increasing ad p f
  · intro i j l r h z v
    exact crossed_mono p x y w (h z (llt l v)) l
  intro i
  exact mass_restrict (fun r => f (Num.const i) r)
    (fun r => crossedD p x y w (Num.const a) (Num.const t) (Num.const (S i)) (Num.const i) r)
    (fun _ h => h _ (next _)) (crossed_mass ad p x y w (ltS.mpr (zle i)) a t i)

def grows (P : Real M → Prop) (X Y : Real M → Real M) (d : N M) (g : Fn M)
    (t : N M) (r : Real M) := ∀ a, ∃ m, persistentHit P X Y d g a t m r

theorem growsD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g) :
    ChoiceDef M (grows P X Y d g) := by
  intro Γ A t r b u
  exact D.allN (D.exN (persistentD p x y w (Num.norm (V.last A)).up b.up.up
    (Num.norm (V.last A.up)) u.up.up))

def FairGame (P : Real M → Prop) (X Y : Real M → Real M) (d : N M) (g : Fn M)
    (r : Real M) := ∀ t, ¬grows P X Y d g t r

theorem gameD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g) :
    Region M (FairGame P X Y d g) := by
  intro Γ A r u
  exact D.allN (growsD p x y w (Num.norm (V.last A)) u.up).neg

theorem fair_game (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (w : Chart d g) : AE M (FairGame P X Y d g) := by
  have j : ChoiceDef M (fun i r => ¬grows P X Y d g i r) := fun i r => (growsD p x y w i r).neg
  apply codes_ae ad j
  intro t
  have v : Region M (grows P X Y d g t) := fun r => growsD p x y w (Num.const _) r
  have l : Vanishes (grows P X Y d g t) := by
    apply mass_tiny (Q:=P) v 1
    intro a
    have e : Region M (fun r => ∃ m, persistentHit P X Y d g a t m r) := by
      intro Γ A r u
      exact D.exN (persistentD p x y w (Num.const _) (Num.const _) (Num.norm (V.last _)) u.up)
    exact mass_restrict v e (fun _ h => h a) (persistent_mass ad p x y w a t)
  exact (raw_law ad (fun r => (v r).neg)).mpr fun k => (l k).sub (fun _ => not_not.mp)

end Stopping
end IU222FO.Decode
