import MartinLR.Passage.Machine
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 170000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

/-- The oracle for this description is the input X. Each key encodes
(n, l, tape prefix of length l). The row code depends on the key and
on a finite prefix of the whole array, prior to substitution. -/
structure Catalog (X : Real M) where
  count : Fn M
  precision : Fn M
  support : Fn M
  weights : Fn M
  countPC : Computes (bit X) count
  precisionPC : Computes (bit X) precision
  supportPC : Computes (bit X) support
  weightsPC : Computes (bit X) weights

variable (J : Catalog X) (Z : Real M)
def keyAt (n l : N M) (r : Real M) := cp n (cp l (Cyl r l))
def dataRow (J : Catalog X) (Z : Real M) (k : N M) :=
  J.weights (cp k (Cyl Z (J.support k)))
def clopen (J : Catalog X) (Z : Real M) : Reports M :=
  fun n i w l r => candidate (look (dataRow J Z (keyAt n l r))) n (pow i)
    (J.count n) (J.precision (keyAt n l r)) w

theorem clopenTables : Tables (clopen J Z) := by
  constructor
  · intro Γ A n i w l r a b c d g
    have k := a.cp (d.cp (cylD g d))
    have u := (FnV.fixed J.supportPC.1).call k
    have v := (FnV.fixed J.weightsPC.1).call (k.cp (cylD (RV.const Z) u))
    exact candidateD v a (powD b) ((FnV.fixed J.countPC.1).call a)
      ((FnV.fixed J.precisionPC.1).call k) c
  · intro n i w l x y h
    unfold clopen keyAt
    rw [cyl_eq h]
    exact id
  · exact fun _ _ _ _ _ h => h.1
  · exact fun _ _ _ _ h => ⟨h,.inl rfl⟩

theorem ambientWidth (n i l : N M) (r : Real M) :
    tally (fun w => clopen J Z n i w l r) (alphabet n) ≤ times (three M) (pow i) :=
  candidate_count (look_in _) _ _ _ _

theorem arrayLocal {R : Real M} (n i w l : N M) (r : Real M)
    (g : Agree Z R (J.support (keyAt n l r))) :
    clopen J Z n i w l r ↔ clopen J R n i w l r := by
  unfold clopen dataRow
  rw [cyl_eq g]

def payload (J : Catalog X) (k i z : N M) :=
  description (J.weights (cp k z)) (lo k) (pow i) (J.count (lo k)) (J.precision k)

def fullTable (J : Catalog X) (k i : N M) :=
  cp (J.support k) (IU823FO.tab (alphabet (J.support k)) (payload J k i))

theorem payloadPC (g : Computes (bit X) a) (p : Computes (bit X) b) (r : Computes (bit X) c) :
    Computes (bit X) (fun i => payload J (a i) (b i) (c i)) :=
  descriptionPC (J.weightsPC.ap (g.pair r)) g.left (stretchPC (kon 1) p)
    (J.countPC.ap g.left) (J.precisionPC.ap g)

theorem fullTablePC (g : Computes (bit X) a) (p : Computes (bit X) b) :
    Computes (bit X) (fun i => fullTable J (a i) (b i)) :=
  (J.supportPC.ap g).pair
    (Computes.tab (r:=fun i => payload J (a i) (b i)) (lastWordPC (J.supportPC.ap g)).succ
      (payloadPC J (g.ap ident.left) (p.ap ident.left) ident.right))

theorem fullTableRead (n i l w : N M) (r : Real M) (h : Level n w) :
    let t := fullTable J (keyAt n l r) i
    look (look (hi t) (Cyl Z (lo t))) w = 1 ↔ clopen J Z n i w l r := by
  let k := keyAt n l r
  have v : Inside (payload J k i) := (payloadPC J (kon k) (kon i) ident).1
  have t : Level (J.support k) (Cyl Z (J.support k)) := ⟨Z,rfl⟩
  dsimp only [fullTable,alphabet]
  rw [lo_cp,hi_cp,look_tab v (ltS.mpr (level_le _ _ t))]
  simp only [payload,k,keyAt,lo_cp]
  exact read_description (dataRow J Z k) n (pow i) (J.count n) (J.precision k) w h

end MartinLR.Weighted
