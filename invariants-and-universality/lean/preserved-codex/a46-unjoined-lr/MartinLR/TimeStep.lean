import MartinLR.TimePay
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

theorem raw_step (a : GridDef H) (b : pos (schedule H) (S d) ≤ p)
    (n q : N M) (y x r t : Real M) :
    let i := idx q y
    let j := pos (schedule H) d
    distance
      (Energy.cond (list p) (Signed.raw H (S d) n q i x r) j t)
      (Energy.cond (list p) (Signed.raw H d n q i x r) j t) ≤ pay H d n q p y := by
  let f := schedule H
  let k := pos f (S d)
  let i := idx q y
  have b₀ : Clock f := clock (pad_def a)
  have v : Window (pos f (S d)) (Signed.raw H d n q i x r) :=
    fun _ _ u => rawW a d n q i x r _ _ (u.mono (ll (leP ..) (b₀.past _ _ (next d))))
  have z := Signed.signed_raw a d n (show i < pow q from (digit_get (list q) y).1)
    x r t (list (pos f (S d))) rfl
  have u := charge (pad_def a) d n (plus n q) i x r t
  dsimp only
  rw [extend_cond (rawM a (S d) n q i x r) (rawW a (S d) n q i x r) b,
    extend_cond (rawM a d n q i x r) v b]
  change distance (stretch (Energy.cond (list (pos f (S d))) (Signed.raw H (S d) n q i x r)
    (pos f d) t) (IU823FO.cut p (pos f (S d)))) (stretch (Energy.cond (list (pos f (S d)))
    (Signed.raw H d n q i x r) (pos f d) t) (IU823FO.cut p (pos f (S d)))) ≤ _
  rw [z.1,z.2,←stretch_dist,←stretch_dist]
  have r₀ : IU823FO.cut p (width f d) = plus (pos f d) (IU823FO.cut p (pos f (S d))) := by
    obtain ⟨t,w⟩ := apart b
    change p = plus (pos f (S d)) t at w
    rw [w,Exit.cut_plus,b₀.advance,comm (pos f d),add_assoc,Exit.cut_plus]
  change _ ≤ stretch _ (IU823FO.cut p (width f d))
  rw [r₀,stretch_assoc]
  exact stretch_mono _ (stretch_mono _ u)

def basket (H : N M → Real M → N M → Fn M) (d n q p : N M) (m s : Real M) :=
  pay H d n q p (join m (seedPart s))

theorem basketM (a : GridDef H) (d n q p : N M) (m : Real M) :
    Measured (basket H d n q p m) :=
  fun s => payM a _ _ _ _ ((RV.const m).join (seedD s))

theorem basketW (b : q ≤ p) (d n : N M) (m : Real M) :
    Window (ev (ev p)) (basket H d n q p m) := by
  intro r s v
  have z : Agree (seedPart r) (seedPart s) q := seed_agree v
    (sum_mono (ll b (leP _ _)) (ll b (leP _ _)))
  exact payW d n q p _ _ ((join_local (x:=m) (y:=m) (fun _ _ => rfl) z).mono (leP _ _))

end MartinLR.Time
