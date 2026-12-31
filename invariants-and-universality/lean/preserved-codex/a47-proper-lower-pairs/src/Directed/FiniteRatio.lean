import Directed.FinitePrices
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000

/-- Common level for the source and observation partition, when the
source prefix has length at most j. -/
def span (f : Fn M) (j : N M) := plus j (lo (f j))
def cell (f : Fn M) (j i v : N M) (x : Real M) := viewAt f j i x = v
def mass (f : Fn M) (j i v : N M) := size (cell f j i v) (span f j)
def overlap (f : Fn M) (j i v : N M) (X : Real M) (m : N M) :=
  amt (cell f j i v) X m (span f j)

def limited (f : Fn M) (j i v : N M) (X : Real M) (m l : N M) :=
  stretch (overlap f j i v X m) m ≤ stretch (mass f j i v) l

theorem spanD (h : Inside f) (d : Num A p) :
    Num A (fun a => span f (p a)) := d.add ((FnV.fixed h).call d).lo

theorem cellD (h : Inside f) {r : Γ → N M} (d : Num A p) (a : Num A q) (v : Num A r)
    (u : RV A x) : IU823FO.D A (fun w => cell f (p w) (q w) (r w) (x w)) :=
  (viewD h d a u).eq v

theorem cellR (h : Inside f) (j i v : N M) : Region M (cell f j i v) :=
  fun x => cellD h (Num.const _) (Num.const _) (Num.const _) x

theorem cellL (f : Fn M) (j i v : N M) : Local (span f j) (cell f j i v) :=
  fun _ _ h a => (view_agree (h.mono (leQ _ _)) i).symm.trans a

theorem massD (h : Inside f) {r : Γ → N M} (d : Num A p) (a : Num A q) (v : Num A r) :
    Num A (fun w => mass f (p w) (q w) (r w)) :=
  measureD (P:=fun w => cell f (p w) (q w) (r w)) (spanD h d)
    (cellD h d.up.up a.up.up v.up.up (RV.view (V.last _)))

theorem overlapD (h : Inside f) {r t : Γ → N M} (d : Num A p) (a : Num A q) (v : Num A r)
    (b : RV A x) (m : Num A t) :
    Num A (fun w => overlap f (p w) (q w) (r w) (x w) (t w)) :=
  measureD (P:=fun w => onBlock (cell f (p w) (q w) (r w)) (x w) (t w)) (spanD h d)
    ((agreeD b.up.up (RV.view (V.last _)) m.up.up).and
      (cellD h d.up.up a.up.up v.up.up (RV.view (V.last _))))

theorem limitedD (h : Inside f) {r t l : Γ → N M} (d : Num A p) (a : Num A q) (v : Num A r)
    (b : RV A x) (m : Num A t) (u : Num A l) :
    IU823FO.D A (fun w => limited f (p w) (q w) (r w) (x w) (t w) (l w)) :=
  (stretchD (overlapD h d a v b m) m).le (stretchD (massD h d a v) u)

theorem overlap_move (f : Fn M) (j i v : N M) (a : Agree X Y m) :
    overlap f j i v X m = overlap f j i v Y m := by
  unfold overlap amt
  apply congrArg (fun p => size p (span f j))
  funext x
  apply propext
  exact and_congr_left' ⟨fun h d l => (a d l).symm.trans (h d l),
    fun h d l => (a d l).trans (h d l)⟩

theorem ratio_union (h : Inside f) (j i : N M) (X : Real M) (u : m ≤ j)
    {P : N M → Prop} (d : LocalPred M P) (a : ∀ v, P v → limited f j i v X m l)
    (n : N M) :
    stretch (size (gather (fun v => onBlock (fun x => P v ∧ cell f j i v x) X m) n)
      (span f j)) m ≤
    stretch (size (gather (fun v x => P v ∧ cell f j i v x) n) (span f j)) l := by
  let G := fun v x => P v ∧ cell f j i v x
  have q : ChoiceDef M G := fun v x =>
    (d v).and (cellD h (Num.const j) (Num.const i) v x)
  have r : ChoiceDef M (fun v => onBlock (G v) X m) :=
    fun v x => (agreeD (RV.const _) x (Num.const _)).and (q v x)
  have y (v) : Local (span f j) (G v) :=
    fun _ _ l e => ⟨e.1,cellL _ _ _ _ _ _ l e.2⟩
  have z : Disjoint G := fun _ _ _ b c => Eq.trans (Eq.symm b.2) c.2
  apply gather_bound r q (fun v => blockL (y v) X (ll u (leP _ _))) y
    (fun _ _ _ b c => z _ _ _ b.2 c.2) z
  intro v
  by_cases e : P v
  · have l : G v = cell f j i v := by
      funext x;exact propext ⟨And.right,fun h => ⟨e,h⟩⟩
    rw [l]
    exact a v e
  have t : size (onBlock (G v) X m) (span f j) = 0 :=
    Card.value (Card.zero (by rintro _ ⟨_,_,_,y,_⟩;exact e y))
  rw [t,zero_stretch]
  exact zle _

end Predictor

end Directed
