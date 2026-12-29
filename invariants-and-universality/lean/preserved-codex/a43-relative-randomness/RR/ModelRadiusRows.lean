import RR.ModelRoundMetric
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart OpenMass Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {f g h a : Fn M} {Z X : Real M} {A : N M → Real M}

/-- A single positive name for every row in a family. -/
def Rows (X : Real M) (A : N M → Real M) :=
  ∀ n i, bit X (cp n i) = 1 ↔ bit (A n) i = 1

def tagged (n w : N M) := tab (lo w) (fun i => cp n (look w i))

theorem taggedPC (u : Computes (Null M) f) (v : Computes (Null M) g) :
    Computes (Null M) (fun i => tagged (f i) (g i)) :=
  Computes.tab (r:=fun x i => cp (f x) (look (g x) i)) v.left
    ((u.ap ident.left).pair ((v.ap ident.left).look ident.right))

theorem tagged_spec (r : Rows X A) (n w : N M) :
    Shows (tagged n w) X ↔ Shows w (A n) := by
  have u : Inside (fun i => cp n (look w i)) := graph_exists (by fw)
  unfold Shows tagged
  rw [lo_tab]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  rw [look_tab u l,r]

theorem row_upper (c : Computes (Null M) a) (u : Computes (Null M) f)
    (v : Computes (Null M) g) (t : Computes (Null M) h) :
    Computes (Null M) (fun i => upperWord (a i) (f i) (g i) (h i)) :=
  Computes.tab (r:=fun i e => compareAt (row (cp (f i) e)) 0 (plus (h i) (S 1)) (g i))
    c (comparePC (rowPC ((u.ap ident.left).pair ident.right)) (kon 0)
      ((t.ap ident.left).add (kon _)) (v.ap ident.left))

def manyBoxes (L : Computes (Null M) f) (V : Computes (Null M) g) : Op M where
  live z :=
    let n := lo (lo z)
    (boxes (f n) (g n)).live (cp (hi (lo z)) (hi z))
  need z :=
    let n := lo (lo z)
    tagged n ((boxes (f n) (g n)).need (cp (hi (lo z)) (hi z)))
  test := by
    simp only [boxes,hi_cp,lo_cp]
    exact ((Check.eq ident.left.right.right (kon 0)).neg.both
      (Check.lt ident.right (L.ap ident.left.left)).neg).neg.congr
      (fun _ => by simp only [not_and,not_not]; exact Classical.or_iff_not_imp_left.symm)
  asks := by
    simp only [boxes,hi_cp,lo_cp]
    have x := ident (o:=Null M) |>.left.right.right
    have j := ident (o:=Null M) |>.left.right.left.right
    have n := ident (o:=Null M) |>.left.right.left.left
    have p := (V.ap ident.left.left).add (n.add n)
    have w := row_upper (L.ap ident.left.left) j p x
    exact taggedPC ident.left.left
      (x.ifz w (extraPC w (comparePC (rowPC (j.pair ident.right)) (kon 1) x p)))

theorem manyBoxes_spec (L : Computes (Null M) f) (V : Computes (Null M) g)
    (r : Rows X A) :
    Rows (Listing.run (manyBoxes L V) X) (fun n => Listing.run (boxes (f n) (g n)) (A n)) := by
  intro n i
  simp only [listed,Hits,Fires,manyBoxes,hi_cp,lo_cp,tagged_spec r]

def manyCuts (V : Computes (Null M) g) : Op M where
  live z :=
    let n := lo (lo z)
    Enough (g n) 0 1 (hi (lo z)) (hi z)
  need z := tagged (lo (lo z)) (requests (hi z))
  test := by
    simp only [Enough,ite_true]
    have s := ident (o:=Null M) |>.right.left.add ident.right.left
    exact Check.lt (shiftPC (kon 1) ((V.ap ident.left.left).add (s.add s)))
      (shiftPC (lowPC ident.right) ident.left.right)
  asks := taggedPC ident.left.left
    (Computes.tab (r:=fun z i => cp (cp (lo (hi z)) i) (look (hi z) i))
      ident.right.left ((ident.left.right.left.pair ident.right).pair
        (ident.left.right.look ident.right)))

theorem manyCuts_spec (V : Computes (Null M) g) (r : Rows X A) (n j : N M) :
    Hits (manyCuts V) X (cp n j) ↔ CutAt (A n) (g n) 0 1 j := by
  simp only [Hits,Fires,manyCuts,hi_cp,lo_cp,tagged_spec r,requests_spec,CutAt,and_comm]

def guide (L : Computes (Null M) f) (V : Computes (Null M) g) (p : Op M) :=
  chain (manyCuts V) (chain (manyBoxes L V) p)

theorem guide_spec (L : Computes (Null M) f) (V : Computes (Null M) g) {p : Op M}
    (r : Rows (Listing.run p Z) A) (n j : N M) :
    Hits (guide L V p) Z (cp n j) ↔
      CutAt (Listing.run (boxes (f n) (g n)) (A n)) (g n) 0 1 j := by
  rw [← listed,guide,chain_run,chain_run,listed,manyCuts_spec V (manyBoxes_spec L V r)]

end RR.Internal.Rounding
