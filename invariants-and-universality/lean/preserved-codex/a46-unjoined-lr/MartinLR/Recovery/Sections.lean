import MartinLR.Recovery.ThreeTape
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

open Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal (Coherent quoteD limitD)
open FirstJump.Majorants.Internal.L2
variable {f : Fn M} {W₀ : Γ → Fn M} {a d q p l : N M} {L : Γ → N M}

def widthAt (k : N M) := S (S (S (S k)))

def BandCut (f : Fn M) (a k n : N M) (h : Real M) :=
  Thin (fun x => ¬Band f a (widthAt k) n (insert h x)) (S (S k))

theorem bandD (f : FnV A W₀) (a : Num A I) (q : Num A J) (n : Num A K) (x : RV A X) :
    D A (fun z => Band (W₀ z) (I z) (J z) (K z) (X z)) := by
  apply D.allN
  let m := Num.norm (V.last A)
  let y := quoteD f.up a.up x.up m q.up
  let w := (limitD f x).up.call (a.cp q).up
  exact (n.up.le m).imp ((y.lo.le w.hi).and (w.lo.le y.hi))

theorem cutD (f : FnV A W₀) (a : Num A I) (q : Num A J) (n : Num A K) (h : RV A X) :
    D A (fun z => BandCut (W₀ z) (I z) (J z) (K z) (X z)) := by
  apply D.exR
  let B := RV.view (V.last A)
  apply D.and (boundD B q.s.s.up)
  apply allR
  let x := RV.view (V.last A.up)
  exact (bandD f.up.up a.up.up q.s.s.s.s.up.up n.up.up (insertD h.up.up x)).neg.imp
    (openD B.up q.s.s.up.up x)

theorem cut_ae (ad : AD M) (v : Brackets f) (u : Coherent f) (b : Rounding.Cube f)
    (a k : N M) : AE (fun h => ∃ n, BandCut f a k n h) := by
  let T := fun n x => Band f a (widthAt k) n x
  have t : ChoiceDef M T := fun n x =>
    bandD (FnV.fixed v.inside) (Num.const _) (Num.const _) n x
  have e : AE (discarded T) := by
    intro j
    obtain ⟨n,y⟩ := band_thin ad v u b a (widthAt k) j
    exact y.sub fun x w p => w ⟨n,p⟩
  apply (section_ae ad (discardedR t) e).mono
  intro h g
  apply ae_exhaust (F:=fun n x => T n (insert h x)) ad
    (fun n x => t n (insertD (RV.const _) x)) _ g
  exact fun l _ y _ q => y _ (ll l q)

def Approximation (f : Fn M) (a i p : N M) (h x : Real M) :=
  approx f a i p (insert h x)

theorem approx_section (u : Inside f) (a i p : N M) (h : Real M) :
    Measured (Approximation f a i p h) :=
  fun y => approxM u _ _ _ (insertD (RV.const _) y)

theorem insert_agree (e : Agree x y (ev i)) (v : Agree s t i) :
    Agree (insert s x) (insert t y) i := by
  obtain ⟨u,w⟩ := split_agree e
  exact join_window (join_window u v) w

theorem approx_window (f : Fn M) (a i p : N M) (h : Real M) :
    Window (ev i) (Approximation f a i p h) :=
  fun _ _ e => approxW f a i p _ _ (insert_agree e (fun _ _ => rfl))
end MartinLR.Recovery.Hidden
