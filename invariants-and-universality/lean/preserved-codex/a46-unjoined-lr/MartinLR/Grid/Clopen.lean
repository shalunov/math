import MartinLR.Grid.Alphabet
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 280000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open Computes

/-- list (cp i v) is the full finite word list after the first-row
    substitution for the suffix prefix v. The list is clipped by the
    processor itself. For a skipped identifier take the empty list
    with a padded length. -/
structure Clopen (X : Real M) where
  n : Fn M
  r : Fn M
  h : Fn M
  width : Fn M
  list : Fn M
  nPC : Computes (IU823FO.bit X) n
  rPC : Computes (IU823FO.bit X) r
  hPC : Computes (IU823FO.bit X) h
  wPC : Computes (IU823FO.bit X) width
  lPC : Computes (IU823FO.bit X) list
  rule : ∀ i, 8*(i+r i+h i+4) ≤ n i
  valid : ∀ i v, Level (width i) v →
    let w := list (cp i v)
    ∃ P : N M → Prop, Lists P (lo w) (look w) ∧ ∀ z, P z → Level (n i) z

namespace Clopen
variable {X Y : Real M} (T : Clopen X) {o : Fn M}

def raw (i : N M) (Y : Real M) := T.list (cp i (Cyl Y (T.width i)))
def hit (i z : N M) (Y : Real M) :=
  Clip (look (T.raw i Y)) (lo (T.raw i Y)) (pow (T.h i)) z
def event (f : Fn M) (i j : N M) (Y : Real M) :=
  T.hit i (look (f (T.n i)) j) Y

theorem clipPC {W H Z : Fn M} (w : Computes o W) (h : Computes o H) (z : Computes o Z) :
    Check o (fun i => Clip (look (W i)) (lo (W i)) (pow (H i)) (Z i)) := by
  unfold Clip
  apply checkSome _ w.left
  exact (Check.lt ident.right ((powerPC h).ap ident.left)).both
    (Check.eq ((w.ap ident.left).look ident.right) (z.ap ident.left))

theorem hitPC {I Z B : Fn M} (i : Computes (IU823FO.bit X) I)
    (z : Computes (IU823FO.bit X) Z) (b : Computes (IU823FO.bit X) B) :
    Computes (IU823FO.bit X) (fun j => bit (T.hit (I j) (Z j) (sample (B j)))) := by
  have c := Computes.tab (r:=fun j => IU823FO.bit (sample (B j))) (T.wPC.ap i)
    (samplePC (b.ap ident.left) ident.right)
  have h := clipPC (T.lPC.ap (i.pair c)) (T.hPC.ap i) z
  refine (h.choose (kon 1) (kon 0)).cong (fun j => ?_)
  unfold bit hit raw Cyl
  split <;> rfl

theorem hitD {Z : Γ → N M} {Y : Γ → Real M} (i : N M) (z : Num A Z) (y : RV A Y) :
    D A (fun a => T.hit i (Z a) (Y a)) := by
  have w := (FnV.fixed T.lPC.1).call ((Num.const i).cp (cylD y (Num.const (T.width i))))
  let r := Num.norm (V.last A)
  exact D.exN ((r.lt w.up.lo).and ((r.lt (Num.const _)).and ((w.up.look r).eq z.up)))

theorem eventD (f : Fn M) (i : N M) : ChoiceDef M (T.event f i) :=
  fun j x => T.hitD i ((Num.const _).look j) x

theorem cap (f : Fn M) (i : N M) (a : Lists (Level (T.n i)) (pow (T.n i)) (look (f (T.n i))))
    (Y : Real M) : sigma (pow (T.n i)) (fun j => bit (T.event f i j Y)) ≤ pow (T.h i) := by
  obtain ⟨P,b,v⟩ := T.valid i _ ⟨Y,rfl⟩
  exact Alphabet.clip_sum (Lottery.look_in _) a (Lottery.look_in _) b v _

def scores (f : Fn M) (z : N M) :=
  sigma (pow (T.width (lo z))) (fun k =>
    bit (T.event f (lo z) (hi z) (sample (look (f (T.width (lo z))) k))))

theorem scoresPC (a : Computes (IU823FO.bit X) f) : Computes (IU823FO.bit X) (T.scores f) := by
  apply Weighted.sigmaPC (F:=fun z k =>
    bit (T.event f (lo z) (hi z) (sample (look (f (T.width (lo z))) k))))
    (powerPC (T.wPC.ap ident.left))
  exact T.hitPC ident.left.left ((a.ap (T.nPC.ap ident.left.left)).look ident.left.right)
    ((a.ap (T.wPC.ap ident.left.left)).look ident.right)

def report (a : Computes (IU823FO.bit X) f) : LeafReport X where
  len := T.n
  exp := T.r
  den := fun i => pow (T.width i)
  word := fun z => look (f (T.n (lo z))) (hi z)
  num := T.scores f
  lenPC := T.nPC
  expPC := T.rPC
  denPC := powerPC T.wPC
  wordPC := (a.ap (T.nPC.ap ident.left)).look ident.right
  numPC := T.scoresPC a

def coins (b : ∀ n, Lists (Level n) (pow n) (look (f n))) (i : N M) :
    Coins (pow (T.width i)) := ⟨_,_,b (T.width i)⟩

theorem report_words (a : Computes (IU823FO.bit X) f) (i j : N M) :
    (T.report a).words i j = look (f (T.n i)) j := by
  simp only [LeafReport.words,report,lo_cp,hi_cp]

theorem report_scores (a : Computes (IU823FO.bit X) f)
    (b : ∀ n, Lists (Level n) (pow n) (look (f n))) (i j : N M) :
    (T.report a).scores i j = Energy.mass (T.coins b i) (fun x => bit (T.event f i j x)) := by
  simp only [LeafReport.scores,report,scores,lo_cp,hi_cp]
  rfl

theorem from_table (a : Computes (IU823FO.bit X) f)
    (b : ∀ n, Lists (Level n) (pow n) (look (f n))) (i : N M) :
    (T.report a).FromTable i := by
  refine .inr ⟨?_,pow_pos _,T.h i,T.rule i,T.coins b i,T.event f i,
    T.eventD _ _,T.cap _ i (b _),fun j _ => T.report_scores a b _ _⟩
  rw [funext (T.report_words a i)]
  exact b _

end Clopen
end Schedule

end MartinLR.Grid
