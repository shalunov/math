import MartinLR.Recovery.SignedTickets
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

theorem coord_in (a : GridDef H) (n : N M) (y : Real M) (q : N M) : Inside (H n y q) :=
  graph_exists ((a (Num.const _) (RV.const _) (Num.const _)).call (Num.norm (V.root M)))

def term (H : N M → Real M → N M → Fn M) (y h : Real M) (n k : N M) :=
  accum (weighted (H n y (depth k)) (bucket k) (address k h)) (pow (depth k))

theorem termD (a : GridDef H) (y : RV A Y) (h : RV A X) (n : Num A I) (k : Num A J) :
    Num A (fun z => term H (Y z) (X z) (I z) (J z)) := by
  apply sumD (F:=fun z => weighted (H (I z) (Y z) (depth (J z))) (bucket (J z))
    (address (J z) (X z))) (powerD (depthD k))
  let i := Num.norm (V.last A)
  exact Num.cond ((bucketD k.up i).eq (addressD k h).up)
    ((a n.up y.up (depthD k.up)).call i) (Num.const _)

theorem byHidden_succ (a : GridDef H) (y h : Real M) (n k : N M) :
    byHidden H y (S n) k (address k h) =
    plus (byHidden H y n k (address k h)) (term H y h n k) := by
  have l := row_in (weightedD (pile_in a y n (depth k)) (bucket_in k)) (address k h)
  have v := row_in (weightedD (coord_in a n y (depth k)) (bucket_in k)) (address k h)
  unfold byHidden term
  rw [←sum_add l v]
  apply congrArg (fun f => accum f (pow (depth k)))
  funext i
  unfold weighted pileAt
  rw [accum_s (graph_exists ((a (Num.norm (V.root M)) (RV.const y)
    (Num.const (depth k))).call (Num.const i)))]
  split
  · rfl
  rw [zp]

def Low (H : N M → Real M → N M → Fn M) (y h : Real M) (d n : N M) :=
  ∀ r, ∃ k, r ≤ k ∧ stretch (term H y h n k) d ≤ pow (unitDepth k)

theorem lowD (a : GridDef H) (y : RV A Y) (h : RV A X) (d : Num A I) (n : Num A J) :
    D A (fun z => Low H (Y z) (X z) (I z) (J z)) := by
  apply D.allN
  apply D.exN
  let k := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le k).and
    ((stretchD (termD a y.up.up h.up.up n.up.up k) d.up.up).le
      (powerD ((k.add (k.add k)).add (depthD k))))

end MartinLR.Recovery.Hidden
