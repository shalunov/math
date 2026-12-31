import MartinLR.Transfer.TableOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

theorem source_bit (T : Real M) (n i : N M) :
    IU823FO.bit (source T n) i=IU823FO.bit T (cp 0 (n+i)) := by
  have u : Inside (fun j => IU823FO.bit T (cp 0 (n+j))) :=
    graph_exists (IU821FO.bitD (RV.const _)
      ((Num.const _).cp ((Num.const _).add (Num.norm (V.root M)))))
  exact (u.bit_tape i).trans (bit_bool _ _)

theorem atomRankPC (t : Computes o f) (n : Computes o a) (m : Computes o b) :
    Computes o (fun z => Cubical.rank (source (sample (f z)) (a z)) (b z)) := by
  have p : Computes o (fun z => Cyl (source (sample (f z)) (a z)) (b z)) := by
    apply Computes.tab (r:=fun z => IU823FO.bit (source (sample (f z)) (a z))) m
    exact (samplePC (t.ap ident.left)
      ((kon 0).pair ((n.ap ident.left).add ident.right))).cong (fun _ => (source_bit _ _ _).symm)
  exact (FirstJump.Minima.Internal.rankPC p m).cong (fun _ =>
    (rank_agree (agreeCyl (sample_mem _))).symm)

include y in
theorem rollPC (t : Computes C.o f) (i : Computes C.o g) :
    Computes C.o (fun z => roll J O (sample (f z)) (g z)) := by
  apply Computes.tab (r:=fun z => atom J O (sample (f z)) (g z)) ((blocksPC J).ap i)
  let l := i.ap ident.left
  let d := (widthPC J).ap l
  exact atomRankPC (t.ap ident.left) (((beginPC J O y).ap l).add (mulPC ident.right d)) d

def raw (k c x t : N M) (T : Real M) :=
  Spoil J O (branchIn J k c x t) k c (lo x) T

def issue (i : N M) :=
  raw J O (lo (point J i)) (nodeID J i)
    (lo (hi (hi (config J i)))) (hi (hi (hi (config J i))))

def useAt (i : N M) :=
  let j := lo (lo (hi (hi (config J i))))
  span J O.width (lo (point J i)) + cp 0 (beginAt J O j + charge J j)

theorem issueAt (v : AtCall J k c x t) :
    issue J O (lo x)=raw J O k c x t := by
  obtain ⟨j,b⟩ := v.1
  have s : entry J k j=visit c x t := b
  have p := asVisit J s
  simp only [issue,nodeID,config_at J p,selected_at J p,s,visit,lo_cp,hi_cp]

include y in
theorem usePC : Computes C.o (useAt J O) :=
  let j := (configPC J).right.right.left.left
  (spanPC J (pointPC J).left (wPC O y)).add
    ((kon 0).pair (((beginPC J O y).ap j).add ((chargePC J).ap j)))

include y key in
theorem issuePC (i : Computes C.o f) (v : Computes C.o g) :
    Check C.o (fun z => issue J O (f z) (sample (g z))) :=
  let u := ((configPC J).ap i).right.right
  errorPC J O y key ((pointPC J).ap i).left ((nodePC J).ap i) u.left u.right v
    (rollPC J O y v u.left.left)

theorem issueL (i : N M) : Local (useAt J O i) (issue J O i) := by
  intro T U h
  unfold issue raw Spoil
  rw [Binary.read_row,Binary.read_row,Binary.local_draw
    (lane_agree 0 (leQ _ _) h)]
  exact (error_eq J O _ (h.mono (leP _ _)) _ _ _).mp

end Visits
end MartinLR.Transfer
