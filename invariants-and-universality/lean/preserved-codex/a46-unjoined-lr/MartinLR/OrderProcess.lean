import MartinLR.OrderEvents
import MartinLR.Passage
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Regular present presentVarD Decided decidedD regular_decides
  Refines stable_decisions join_window)
universe u
variable {M : Model.{u}} {b B m r s t v x y : Real M} {d e g i j n q w : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
open Weighted RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
variable {F : Real M → M.obj} {f P Z₀ : Real M} {β Δ : Real M → Real M} {J₀ : Catalog x}
open FirstJump.Majorants.Internal (pairPart seedPart pairD seedD pair_join seed_join
  pair_agree seed_agree split_join)

/-! At the actual pooled mark, turn strict finite outcomes into a single
internal function of the outer and inner tapes. Junk outputs are ignored. -/

theorem orderLimitPC (x : Real M) : Computes (bit x) orderLimit :=
  (Computes.tab (r:=fun i _ => pow i) (lastWordPC ident).succ
    (stretchPC (kon 1) ident.left)).succ

def orderCatalog (x : Real M) (precision support weights : Fn M)
    (p : Computes (bit x) precision) (s : Computes (bit x) support)
    (w : Computes (bit x) weights) : Catalog x :=
  ⟨orderLimit,precision,support,weights,orderLimitPC x,p,s,w⟩

def orderProcess (β Δ : Real M → Real M) (m : Real M) (e : N M) : Process M :=
  fun n r => pick 0 (fun g =>
    Emits (β (pairPart r)) (Δ (pairPart r)) m e n g (seedPart r))

theorem orderProcessD (a : Field (fun r => (β r).v)) (c : Field (fun r => (Δ r).v))
    (m : Real M) (e : N M) : Scalar (orderProcess β Δ m e) := by
  intro Γ C I X n r
  have b : RV C (fun z => β (pairPart (X z))) := a.graph (pairD r)
  have B : RV C (fun z => Δ (pairPart (X z))) := c.graph (pairD r)
  apply Num.pick
  exact emitsD b.up B.up (RV.const m) (Num.const e) n.up (Num.norm (V.last C)) (seedD r.up)

theorem read_order (a : Emits (β (pairPart r)) (Δ (pairPart r)) m e n g (seedPart r)) :
    orderProcess β Δ m e n r = g :=
  pick_spec a fun _ h => h.unique a

/-- A neighborhood only has to preserve positive chart information.
No total upper program is required outside the successful set. -/
def OpenChart (β Δ : Real M → Real M) :=
  (∀ r, Coordinates (Δ r)) ∧ ∀ r k, ∃ l, ∀ s, Agree r s l →
    Agree (β r) (β s) k ∧ Refines k (Δ r) (Δ s)

theorem order_near (a : OpenChart β Δ)
    (u : Emits (β (pairPart r)) (Δ (pairPart r)) m e n g (seedPart r)) :
    ∃ l, ∀ y, Agree r y l → orderProcess β Δ m e n r = orderProcess β Δ m e n y := by
  obtain ⟨k,w⟩ := u.window (a.1 _)
  obtain ⟨l,q⟩ := a.2 (pairPart r) k
  refine ⟨ev (plus l k), fun y t => ?_⟩
  obtain ⟨s,f⟩ := q (pairPart y) ((pair_agree t (refl _)).mono (leP _ _))
  have v := w _ _ m _ (a.1 _) s f (fun _ _ => rfl) ((seed_agree t (refl _)).mono (leQ _ _))
  exact (read_order u).trans (read_order v).symm

theorem cost_congr {A H : Fn M} {L : Table M} {D : Real M}
    (c : ∀ i w, Level i w → look (A i) w = look (H i) w)
    (h : Summable L D H d) : Summable L D A d := by
  intro l j
  have eq : cost L D A j = cost L D H j := by
    funext i
    unfold cost
    rw [c i (Cyl D i) ⟨D,rfl⟩]
  rw [eq]; exact h l j

end MartinLR
