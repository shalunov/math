import MartinLR.Grid.Accounts
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Journal
variable (J : Journal C (join w X) e)

variable {D A₀ T : Real M} {clock b' Q : Fn M} {H' : Catalogue w}

def resolution (k) := sigma (S (J.last k)) (J.board k).depth
def amount (k i) := Clock.units (J.resolution k) ((J.board k).depth i)
def massRoot (k) := Clock.units (J.resolution k) ((J.board k).baseDepth)
def stopAt (k i) := rightAt C.f (J.row k i)
def horizon (k) := S ((J.board k).len (J.last k))

theorem amountPC (k) : Computes C.o (J.amount k) :=
  powerPC ((kon _).cut (J.board k).dPC)
theorem width (t : i ≤ J.last k) : (J.board k).depth i ≤ J.resolution k :=
  Weighted.summand (J.board k).dPC.1 (ltS.mpr t)
theorem widthRoot (k) : (J.board k).baseDepth ≤ J.resolution k :=
  ll (leP _ _) (ll (J.transcript k).1.1.2.1 (J.width (refl _)))
theorem mass_eq (l : i ≤ J.last k) :
    J.amount k i*pow ((J.board k).depth i) = pow (J.board k).baseDepth * J.massRoot k := by
  unfold amount massRoot
  rw [←mul_eq,times_comm,mul_eq,Clock.units_eq (J.width l),Clock.units_eq (J.widthRoot k)]

theorem len_pos (k i) : 0 < (J.board k).len i := llt (zle _) (length_rule _ _ _).1
theorem longer (q : i < j) (l : j ≤ J.last k) :
    (J.board k).len i < (J.board k).len j := ((J.known l).2.2.2.2.2 _ q).2.1
theorem small (l : i ≤ J.last k) : (J.board k).len i < J.horizon k := by
  apply ltS.mpr
  rcases l with rfl|t
  · exact refl _
  exact le_of_lt (J.longer t (refl _))

def tree (H : Catalogue w) (A₀ T : Real M) (clock b Q : Fn M) (q k : N M) : Tree M where
  p := (J.board k).baseDepth
  r := (J.board k).exp
  root := J.massRoot k
  q := q
  last := J.last k
  len := J.amount k
  word i := wordAt (J.row k i)
  depth := (J.board k).depth
  right i := S ((J.board k).left i)
  stopAt := J.stopAt k
  row i := H.row X A₀ T clock b Q ((J.board k).len i)
  listing _ _ := 0

theorem word (l : i ≤ J.last k) :
    lo (wordAt (J.row k i)) = (J.board k).depth i :=
  wordDepth (llt (J.known l).1 (rank_bound _ _))

theorem last_word (k) : wordAt (J.row k (J.last k)) = Cyl C.Z ((J.board k).depth (J.last k)) := by
  let n := (J.board k).depth (J.last k)
  have b : (J.board k).left (J.last k) < pow n :=
    llt (J.known (refl _)).1 (rank_bound _ _)
  have t := Observations.alphabetCodes _ _ b
  apply number_inj _ _ t.1 ⟨C.Z,rfl⟩
  rw [number_cyl]
  exact t.2.trans (J.transcript k).1.2.1

theorem appears (cfg : Effective C.P w e) (eq : C.g = lists C.P.descriptions X)
    (H : Catalogue w) (A₀ T : Real M) (clock b Q : Fn M) (q k : N M) :
    Reader.Appears (J.tree H A₀ T clock b Q q k) X k C.P.reader := by
  obtain ⟨s,v⟩ := J.replay cfg eq k
  refine ⟨(J.board k).lenPC.1,fun i t => J.longer (IU823FO.next i) (Sle.mpr t),
    fun i t => J.mass_eq (le_of_lt t),fun i t => J.word t,J.choices k,s,J.canonical _,fun i t => ?_⟩
  simp only [v i t,Reader.present,Reader.parent,Reader.word,Reader.len,Reader.right,hi_cp,lo_cp]
  exact ⟨trivial,rfl,rfl,rfl,rfl⟩

theorem prices {W : Weighted.Table M} (u : Weighted.Semimeasure (join w X) W)
    (v : Inside b') (w' : Inside Q)
    (cost : ∀ s, sigma (J.horizon k) (fun n => W n s*Catalogue.expense b' Q q n) ≤ c*pow s*q) :
    (J.tree H' A₀ T clock b' Q q k).Prices W c := by
  have a := Catalogue.expenseIn v w' q
  refine ⟨_,restrictIn a (J.horizon k),fun i l => ?_,clipped u a cost⟩
  exact .inl (ite_eq_left (J.small (le_of_lt l))).symm
end Journal
end Schedule.Replay
end MartinLR.Grid
