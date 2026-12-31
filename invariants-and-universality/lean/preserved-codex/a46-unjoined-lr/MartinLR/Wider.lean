import MartinLR.RateCone
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Rates
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp MartinLR.Signed
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt Catalog dataRow)
open FirstJump.Coding.Internal (wordsD stage_local)
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}
open FirstJump.Minima.Internal (accessSelf)
open Rounding (distance)
open MartinLR.Tables MartinLR.Recovery.Hidden
open FirstJump.Internal.Shifted (AE)
open RR.Internal.Reading
variable {d' k' L : N M} {T R : Fn M} {I₆ I₇ : Γ → N M}

theorem rescale {G : Real M → N M} (a : Measured G) (v : N M)
    (w : Window k G) (u : l ≤ k) (x : Real M) :
    Energy.cond (L2.list (plus k v)) G l x =
      stretch (Energy.cond (L2.list k) G l x) v := by
  let c := L2.list k
  let b := L2.list (plus k v)
  have o : Window b.width G := fun r t h => w r t (h.mono (leP _ _))
  have z := tower (c:=c) (b₀:=b) a o u x
  have t : Energy.cond b G c.width = fun r => times (pow (plus k v)) (G r) :=
    funext (cond_full b w)
  rw [t] at z
  have r : Measured (fun y => G (patch l x y)) :=
    fun y => a (patchD (Num.const _) (RV.const _) y)
  have p := (times_mass c (pow (plus k v)) r).symm.trans z
  change times (pow (plus k v)) (Energy.cond c G l x) = times (pow k) (Energy.cond b G l x) at p
  rw [power_left,power_left,stretch_assoc (Energy.cond c G l x) k v,stretch_swap] at p
  change Energy.cond b G l x = stretch (Energy.cond c G l x) v
  apply anti <;> apply cancel_stretch (n:=k) <;> rw [p] <;> exact refl _

theorem same_law (h : Data F v₀ E i u β Δ) (a : Clock f)
    (v : N M) (s : sizeAt f d k L = plus (sizeAt f d k l) v)
    (m x r : Real M) (n e g : N M) :
    projected (L2.list (sizeAt f d k L)) (frozen Δ f x m e n d k k) l r g =
      stretch (entry Δ f x m e n d k l r g) v := by
  rw [s]
  exact rescale (Energy.Scalar.row (frozenD h a _ _ _ _ _ _ _) g) v
    (frozen_window a (leQ ..) _ _) (leP ..) r

theorem expand_error {u v ρ p q : N M} (z : q ≤ p)
    (h : stretch (distance (stretch u q) (stretch v p)) ρ ≤ pow (plus p q)) (w : N M) :
    stretch (distance (stretch u w) (stretch v (IU823FO.cut (plus p w) q))) ρ ≤
      pow (plus p w) := by
  obtain ⟨j,rfl⟩ := apart z
  rw [add_assoc q j w,Exit.cut_plus,stretch_assoc v j w,←stretch_dist,stretch_swap]
  have b := h
  rw [comm q j,stretch_assoc v j q,←stretch_dist,stretch_swap _ q ρ,pow,
    stretch_assoc 1 (plus j q)] at b
  rw [←add_assoc,comm q j,pow,stretch_assoc]
  exact stretch_mono _ (cancel_stretch b)

end MartinLR.Rates
