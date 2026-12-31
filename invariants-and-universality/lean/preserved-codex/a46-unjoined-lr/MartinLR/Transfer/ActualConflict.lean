import MartinLR.Transfer.ConflictOracle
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

namespace Allocation
open Chunks
variable {p s b₀ : N M} {I U' V' : Γ → N M} {R' : Γ → Real M}

def Ready (k c q l z : N M) :=
  ∀ r, r<fan c q → Begun J k c q (chunk c q l) (z*fan c q+r)

def At (k c q j l z : N M) (T : Real M) :=
  (plan c q).layout.Pick (look (roll J O T q) j) l z ∧ Ready J k c q l z

def Ambiguous (k c q j l z : N M) (T : Real M) :=
  Spacing.Ambiguous (L J O k c q l z) (names J O k c q l z T)
    (fan c q) (rows c q) (Schedule.lanes (plan c q).s) (phase J O T q j)

def Bad (k c q j : N M) (T : Real M) :=
  ∃ l z, At J O k c q j l z T ∧ Ambiguous J O k c q j l z T

theorem readyPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o f) (z : Computes C.o g) :
    Check C.o (fun i => Ready J (K' i) (a i) (b i) (f i) (g i)) := by
  apply checkEvery _ (fanPC c q)
  exact begunPC J (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
    ((chunkPC c q l).ap ident.left) (((mulPC z (fanPC c q)).ap ident.left).add ident.right)

include y in
theorem phasePC (q : Computes C.o b) (j : Computes C.o K') (v : Computes C.o f) :
    Computes C.o (fun i => phase J O (sample (f i)) (b i) (K' i)) := by
  let p := startPC J O y q j
  let s := (sPC J).ap q
  let a := mulPC (kon 36) s
  let d := offsetPC s
  have u : Computes C.o (fun i => Schedule.span (scale J (b i))) := by
    simp only [span_pow]
    exact powerPC d
  have h := (atomRankPC v p a).succ.pair (u.add (atomRankPC v (p.add a) d))
  have eq (X : Real M) (n : N M) : source X n=Binary.tail (lane 0 X) n := by
    apply Real.by_bit
    intro k
    rw [source_bit,Binary.tail_bit,lane_bit]
  exact h.cong (fun i => by simp only [phase,pair,eq];rfl)

theorem scalePC (c : Computes o a) (q : Computes o b) :
    Computes o (fun z => (plan (a z) (b z)).s) :=
  ((q.add c.right.left).add c.right.right.right.right).add (kon 10)

theorem rankPC (c : Computes o a) (q : Computes o b) :
    Computes o (fun z => rows (a z) (b z)) := by
  have e (x : N M) : Rates.ranks x = pow (2*x) := by
    unfold Rates.ranks
    simp only [←Counting.mul_eq,Limit.mul_bridge]
    rfl
  simp only [Chunks.rows,e]
  exact powerPC (mulPC (kon 2) (scalePC c q))

include y key in
theorem ambPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (j : Computes C.o f) :
    Check C.o (fun r => Ambiguous J O (K' r) (a r) (b r) (f r) (F' r) (G' r) (sample (g r))) := by
  have h : Record C.o
      (fun r => L J O (K' r) (a r) (b r) (F' r) (G' r))
      (fun r => code (P J O (K' r) (a r) (b r) (F' r) (G' r) (sample (g r)))) :=
    ⟨fun d => LPC J O y (k.ap d) (c.ap d) (q.ap d) (l.ap d) (z.ap d),
      fun d => namesPC J O y key (k.ap d) (c.ap d) (q.ap d) (l.ap d) (z.ap d) (v.ap d)⟩
  exact h.ambiguous (fanPC c q) (rankPC c q) (powerPC (mulPC (kon 24) (scalePC c q)))
    (phasePC J O y q j v)

end Allocation
end Visits
end MartinLR.Transfer
