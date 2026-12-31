import MartinLR.Recovery.FreshMean
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (Measured Window point_eq point_id pointD)
open FirstJump.Coding.Internal (fair)
variable {φ : Real M → N M} {δ : N M}

theorem scale_error {α β γ : N M} (h : distance α (stretch β j) ≤ stretch γ p)
    (t : plus p j ≤ l) : distance (stretch α (IU823FO.cut l (plus p j)))
      (stretch β (IU823FO.cut l p)) ≤ stretch γ (IU823FO.cut l j) := by
  obtain ⟨u,rfl⟩ := apart t
  rw [Exit.cut_plus,add_assoc,Exit.cut_plus,←add_assoc,comm p j,add_assoc,
    Exit.cut_plus,stretch_assoc β,stretch_assoc γ]
  apply Energy.dist_bound
  · rw [←stretch_add]
    exact stretch_mono _ (ll (to_distance _ _) (monoR _ h))
  rw [←stretch_add]
  exact stretch_mono _ (ll (to_distance _ _) (monoR _ (by rwa [distance_symm])))

def stage (H : N M → Real M → N M → Fn M) (d n q i : N M) (x r : Real M) (l : N M) :=
  stretch (raw H d n q i x r) (IU823FO.cut l (pos (strong H) d))

def debt (H : N M → Real M → N M → Fn M) (d n q i l : N M) :=
  stretch (weights H d (S n) q i) (IU823FO.cut l (width (strong H) d))

theorem stage_step (a : GridDef H) (n q i : N M) (x r : Real M)
    (h : pos (strong H) (S d) ≤ l) :
    distance (stage H (S d) n q i x r l) (stage H d n q i x r l) ≤ debt H d n q i l := by
  unfold stage
  rw [(strong_clock a).advance] at h ⊢
  exact scale_error (fresh_step a d n q i x r) h

theorem debtD (a : GridDef H) (d : Num A I) (n q i l : N M) :
    Num A (fun z => debt H (I z) n q i l) :=
  stretchD (weightD a d (Num.const _) (Num.const _) (Num.const _))
    ((Num.const _).cut (((FnV.fixed (strong_clock a).inside).call d).hi.lo))

theorem stageD (a : GridDef H) (d : Num A I) (n q i : N M) (x r : Real M) (l : N M) :
    Num A (fun z => stage H (I z) n q i x r l) := by
  let c := FnV.fixed (A:=A) (strong_clock a).inside
  let p := (c.call d).lo
  let t := sampleD ((wordsD p.up).look (Num.norm (V.last A)))
  exact stretchD (sumD (F:=fun z j => actual H (I z) n q i x r
      (point (fair (pos (strong H) (I z))) j)) (powerD p)
    ((a (Num.const _) (vdD c.up d.up (RV.const x) ((RV.const r).join t))
      (Num.const _)).call (Num.const _))) ((Num.const _).cut p)

end MartinLR.Recovery.Hidden
