import MartinLR.Transfer.Defects
import MartinLR.Transfer.Successor
import MartinLR.Transfer.AffineTotal
import RR.ModelMoment

/-! A finite report for a proposed word. The common denominator is
cleared before recording the threshold. The table can be arbitrary. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Consumer (splice splice_bit)
open MartinLR.Grid
namespace Codes
variable {P : N M → Prop} {x y r z : Real M} {i n j w m : N M}
  {I J T : Γ → N M} {X Y : Γ → Real M}

def rate (i j : N M) := plus (ev (ev i)) (ev (ev j))
def valid (w : N M) := GoodList (lo w) (lo (hi w))
def threshold (w : N M) := lo (hi (hi w))
def table (w : N M) (x : Real M) := look (hi (hi (hi w))) (Cyl x (lo w))
def value (P : N M → Prop) (w : N M) (x : Real M) :=
  sigma (pow (lo w)) (fun i => table w (fill P x (sample (look (lo (hi w)) i))))
def Miss (o : BitOrder M) (i j w : N M) (x : Real M) :=
  valid w ∧ stretch (value (Successor.prior o j) w x) (rate i j) ≤ threshold w ∧
    threshold w < value (Successor.through o j) w x

theorem rateD (i : Num A I) (j : Num A J) : Num A (fun z => rate (I z) (J z)) :=
  ((i.add i).add (i.add i)).add ((j.add j).add (j.add j))
theorem tableD (w : Num A T) (x : RV A X) :
    Num A (fun z => table (T z) (X z)) := w.hi.hi.hi.look (cylD x w.lo)
theorem measured (w : N M) : Measured (table w) := fun x => tableD (Num.const _) x
theorem local_table (w : N M) : Window (lo w) (table w) :=
  fun _ _ u => congrArg (look (hi (hi (hi w)))) (cyl_eq u)

theorem valueD {R : Γ → N M → Prop} (p : Family A R) (w : Num A T) (x : RV A X) :
    Num A (fun z => value (R z) (T z) (X z)) := by
  apply sigmaD (F:=fun z i =>
    table (T z) (fill (R z) (X z) (sample (look (lo (hi (T z))) i)))) (powD w.lo)
  apply tableD w.up
  let t := Num.norm (V.last A.up)
  let y := sampleD (w.up.hi.lo.look (Num.norm (V.last A)))
  exact FnV.tape (Num.cond p.up (bitD x.up.up t) (bitD y.up t))

theorem missD (o : BitOrder M) (i : Num A I) (j : Num A J) (w : Num A T) (x : RV A X) :
    D A (fun z => Miss o (I z) (J z) (T z) (X z)) := by
  have d : Family A (fun z => Successor.prior o (J z)) :=
    o.definable (Num.norm (V.last A)).lo j.up
  have e : Family A (fun z => Successor.through o (J z)) :=
    d.or ((Num.norm (V.last A)).lo.eq j.up)
  exact (listD w.lo w.hi.lo).and
    (((stretchD (valueD d w x) (rateD i j)).le w.hi.hi.lo).and
      (w.hi.hi.lo.lt (valueD e w x)))

theorem stable (p : LocalPred M P)
    (e : ∀ b, b < lo w → P b → bit x b = bit y b) :
    value P w x = value P w y := by
  apply congrArg (sigma _)
  funext i
  apply local_table
  intro b l
  rw [fill_bit p,fill_bit p]
  by_cases h : P b
  · rw [ite_eq_left h,ite_eq_left h,e b l h]
  rw [ite_eq_right h,ite_eq_right h]

theorem missL (o : BitOrder M) (i j w) : Local (lo w) (Miss o i j w) := by
  intro a b e
  unfold Miss
  rw [stable (x:=a) (y:=b) (w:=w) (Successor.priorD o j) (fun i l _ => e i l),
    stable (x:=a) (y:=b) (w:=w) (Successor.throughD o j) (fun i l _ => e i l)]
  exact id

theorem row_price (o : BitOrder M) (i j w) (x : Real M) :
    Thin (fun y => Miss o i j w (splice x y j)) (rate i j) := by
  by_cases v : valid w
  · let c : Coins (pow (lo w)) := ⟨lo w,lo (hi w),v⟩
    apply (Successor.row_price o c j (threshold w) (rate i j) (measured w)
      (local_table w) x).sub
    intro y b
    have a : value (Successor.prior o j) w (splice x y j) = value (Successor.prior o j) w x := by
      apply stable (Successor.priorD _ _)
      intro k _ t
      have p : lo k ≠ j := by
        intro e
        unfold Successor.prior at t
        rw [e] at t
        exact o.ir _ t
      rw [splice_bit,ite_eq_right p]
    have f := b.2.1
    rw [a] at f
    exact ⟨f,b.2.2⟩
  exact empty_price (fun _ g => v g.1) _

end Codes
end MartinLR.Transfer
