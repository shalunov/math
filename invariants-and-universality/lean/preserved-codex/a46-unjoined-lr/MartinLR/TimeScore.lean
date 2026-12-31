import MartinLR.TimeStep
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Time
open Classical Computes
open MartinLR.Hyp (Full)
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding
open RR.Internal.Listing.Lottery.Grid (digit digit_get digitD draw_design)
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M}
variable {a b c d e i j n q g w k l p h L B d' k' : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K I₁ I₂ I₃ I₄ I₅ : Γ → N M}
variable {f u₀ t₀ : Fn M} {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
variable {G V : Real M → N M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5800
variable {a' b' : N M}

open MartinLR.Signed (pad schedule orderGrid pad_def)
open MartinLR.Tables (entry sizeAt rateAt)
variable {o : N M} {G₀ : Real M → N M}
open Signed (frozen depth order_def order_majorant)
open Weighted (Ordering)

def line (e n g : N M) := cp (cp e n) g

theorem frozen_read (b : Ordering n g) (p j d q : N M) (x m t : Real M) :
    let f := schedule (orderGrid Δ)
    refreshed p j (frozen Δ f x m e n d q q g) t =
      Energy.cond (list p) (Signed.raw (orderGrid Δ) d (line e n g) q
        (idx q (join m (seedPart t))) x (pairPart (pairPart t))) j (seedPart (pairPart t)) := by
  dsimp only [refreshed,Energy.cond,avg]
  apply congrArg (Energy.mass (list p))
  funext r
  unfold frozen refresh Signed.raw
  rw [ite_eq_left b,pair_join,seed_join]
  exact L2.approxW _ _ _ _ _ _ (fun i h => (point_eq (list q) (join m (seedPart t)) i h).symm)

def span (p : N M) := ev (ev p)
def units (q p : N M) := plus (plus q (span p)) p

def score (Δ : Real M → Real M) (e n l g q p : N M) (x m r : Real M) (d : N M) :=
  stretch (Energy.cond (list (span p)) (frozen Δ (schedule (orderGrid Δ)) x m e n d q q g) l r) p

def bill (H : N M → Real M → N M → Fn M) (n q p l : N M) (m : Real M) (d : N M) :=
  stretch (avg (span p) (basket H d n q p m)) l

theorem conditional_mono (a : Measured G) (b : Measured V) (c : Measured G₀)
    (u : ∀ t, G t ≤ plus (V t) (G₀ t)) (p l : N M) (x : Real M) :
    Energy.cond (list p) G l x ≤ plus (Energy.cond (list p) V l x)
      (Energy.cond (list p) G₀ l x) := by
  have z {T : Real M → N M} (y : Measured T) : Measured (fun r => T (patch l x r)) :=
    fun r => y (patchD (Num.const _) (RV.const _) r)
  unfold Energy.cond
  rw [←Energy.mass_plus _ (z b) (z c)]
  exact Energy.mass_mono _ (z a) (fun r => (z b r).add (z c r)) (fun t => u _)

theorem refreshed_error (a : Measured G) (b : Measured V) (c : Measured G₀)
    (w : Window (span p) G) (y : Window (span p) V) (z : Window (span p) G₀)
    (v : l ≤ j) (h : j ≤ p)
    (u : ∀ t, distance (refreshed p j G t) (refreshed p j V t) ≤ G₀ t) (r : Real M) :
    distance (stretch (Energy.cond (list (span p)) G l r) p)
      (stretch (Energy.cond (list (span p)) V l r) p) ≤ stretch (avg (span p) G₀) l := by
  unfold span at *
  rw [←refreshed_cond a w h v,←refreshed_cond b y h v]
  apply ll _ (cond_bound c z l r)
  apply RR.Internal.Energy.dist_bound
  · apply conditional_mono (refreshedM a _ _) (refreshedM b _ _) c
    exact fun t => ll (to_distance _ _) (monoR _ (u t))
  apply conditional_mono (refreshedM b _ _) (refreshedM a _ _) c
  intro t
  exact ll (to_distance _ _) (monoR _ (by rw [distance_symm];exact u t))

theorem score_step (h : Data F v₀ E i u β Δ) (b : Ordering n g)
    (v : l ≤ d) (y : depth (schedule (orderGrid Δ)) (S d) q ≤ ev p)
    (e : N M) (x m r : Real M) :
    let H := orderGrid Δ
    let G := score Δ e n l g q p x m r
    distance (G (S d)) (G d) ≤ bill H (line e n g) q p l m d := by
  let f := schedule (orderGrid Δ)
  have a : Clock f := clock (pad_def (order_def h))
  have z : plus (ev (pos f (S d))) q ≤ p := by
    apply cancel_stretch (n:=S 0)
    rw [stretch_s,stretch_zero,stretch_s,stretch_zero]
    exact y
  have c : q ≤ p := ll (leQ ..) z
  have t : pos f (S d) ≤ p := ll (leP ..) (ll (leP ..) z)
  have j : pos f d ≤ pos f (S d) := position_le a (le_of_lt (next _))
  have w : depth f d q ≤ span p :=
    ll (sum_mono (monoL q (sum_mono j j)) (monoL q (sum_mono j j))) (ll y (leP ..))
  have W : depth f (S d) q ≤ span p := ll y (leP ..)
  have M₀ (k) : Measured (frozen Δ f x m e n k q q g) := Energy.Scalar.row (Signed.frozenD h a x m e n k q q) g
  refine refreshed_error (M₀ (S d)) (M₀ d) (basketM (order_def h) _ _ _ _ m)
    (Signed.frozen_window a W q g) (Signed.frozen_window a w q g) (basketW c _ _ m)
    (ll v (le_of_lt (a.high d))) (ll j t) ?_ r
  intro s
  rw [frozen_read b,frozen_read b]
  exact raw_step (order_def h) t _ _ _ _ _ _

end MartinLR.Time
