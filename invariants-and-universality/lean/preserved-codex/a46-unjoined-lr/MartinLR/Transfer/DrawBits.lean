import MartinLR.Transfer.ReserveBits
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 400000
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

def stratum (i : N M) := span J O.width (lo (point J i))
def beginAt (i : N M) := sigma (S i) (stratum J O)+sigma i (Allocation.reserve J)
def offset (i j : N M) := beginAt J O i + j*width J i

theorem stratumPC (y : C.o=IU823FO.bit Y) : Computes C.o (stratum J O) :=
  spanPC J (pointPC J).left (wPC O y)

theorem beginPC (y : C.o=IU823FO.bit Y) : Computes C.o (beginAt J O) :=
  (MartinLR.Weighted.sigmaPC (F:=fun _ => stratum J O) ident.succ
    ((stratumPC J O y).ap ident.right)).add
    (MartinLR.Weighted.sigmaPC (F:=fun _ => Allocation.reserve J) ident ((Allocation.reservePC J).ap ident.right))

theorem separated_full (y : C.o=IU823FO.bit Y) (a : i<j) :
    beginAt J O i + Allocation.reserve J i ≤ beginAt J O j := by
  have p := CDF.prefix_le (Allocation.reservePC J).1 (Sle.mpr a)
  rw [sigmaS (Allocation.reservePC J).1,plus_eq] at p
  have b := CDF.prefix_le (stratumPC J O y).1 (monoS (le_of_lt a))
  unfold beginAt
  rw [show ∀ x y z : N M, x+y+z=x+(y+z) by intros;grind]
  exact add_bound b p

theorem separated (y : C.o=IU823FO.bit Y) (a : i<j) :
    beginAt J O i + charge J i ≤ beginAt J O j :=
  ll (monoR _ (leP _ _)) (separated_full J O y a)

theorem after_observations (y : C.o=IU823FO.bit Y) (v : AtCall J k c x t) :
    span J O.width k ≤ beginAt J O (lo x) := by
  obtain ⟨j,r⟩ := v.1
  have h := MartinLR.Weighted.summand (stratumPC J O y).1 (IU823FO.next (lo x))
  rw [stratum,selected_at J (asVisit J r),lo_cp] at h
  exact ll h (leP _ _)

def source (T : Real M) (n : N M) :=
  tape (fun i => IU823FO.bit T (cp 0 (n+i)))

theorem sourceD {I : Γ → N M} {W : Γ → Real M} (t : RV A W) (n : Num A I) :
    RV A (fun z => source (W z) (I z)) :=
  FnV.tape (IU821FO.bitD t.up ((Num.const 0).cp (n.up.add (Num.norm (V.last _)))))

def atom (T : Real M) (i j : N M) :=
  Cubical.rank (source T (offset J O i j)) (width J i)

def roll (T : Real M) (i : N M) := tab (blocks J i) (atom J O T i)

theorem atomD (y : C.o=IU823FO.bit Y) {I U : Γ → N M} {W : Γ → Real M}
    (t : RV A W) (i : Num A I) (j : Num A U) :
    Num A (fun z => atom J O (W z) (I z) (U z)) :=
  let b := (FnV.fixed (beginPC J O y).1).call i
  let a := (FnV.fixed (widthPC J).1).call i
  Cubical.rankD (sourceD t (b.add (timesD j a))) a

theorem rollIn (y : C.o=IU823FO.bit Y) (T : Real M) : Inside (roll J O T) := by
  let i := Num.norm (V.root M)
  exact graph_exists (Num.tab (r:=fun z => atom J O T (asN M z))
    ((FnV.fixed (blocksPC J).1).call i)
    (atomD J O y (RV.const _) i.up (Num.norm (V.last _))))

theorem rollBox (y : C.o=IU823FO.bit Y) (T : Real M) (i : N M) :
    Lottery.Box (blocks J i) (layoutAt J i).atoms (roll J O T i) := by
  have h : Inside (atom J O T i) :=
    graph_exists (atomD J O y (RV.const T) (Num.const i) (Num.norm (V.root M)))
  refine ⟨(code_tab _ h).symm,fun j l => ?_⟩
  rw [roll,look_tab h l,layoutAt,Plan.sample_bits]
  exact rank_bound (source T (offset J O i j)) (width J i)

end Visits
end MartinLR.Transfer
