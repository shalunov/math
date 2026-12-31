import MartinLR.Transfer.ChunkNumbers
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

namespace Chunks
variable {I U' V' L' H' B' : Γ → N M} {R' : Γ → Real M} {b₀ u₀ r₀ : N M}

def fan (c q : N M) := (plan c q).layout.fan
def chunk (c q l : N M) := (plan c q).layout.width l
def offset (c q : N M) := Schedule.span (plan c q).s
def rows (c q : N M) := Rates.ranks (plan c q).s
def L (k c q l z : N M) := length J O k c q (chunk c q l) (fan c q) z
def P (k c q l z : N M) := words J O k c q (chunk c q l) (fan c q) z
def names (k c q l z : N M) (T : Real M) := Words.entry (P J O k c q l z T)
def valid (k c q l z : N M) (T : Real M) :=
  Words.Present (L J O k c q l z) (P J O k c q l z T)

theorem fan_pos (c q : N M) : 0 < fan c q := (plan c q).layout.fanPos
theorem chunk_pos (c q l : N M) : 0 < chunk c q l :=
  Grid.vol_pos (fan_pos _ _) _

theorem arity (c q : N M) : fan c q = 4*offset c q :=
  Schedule.arity q (Walk.exponent c) (Walk.height c)

theorem actual_list (h : MonotoneLengths J O k) (a : Fn M)
    (s : m*(R J k c q*Q J O k) <
      (plan c q).inverse*Grid.block (erased J O a D T k c q) m b₀)
    (v : Inside (erased J O a D T k c q)) :
    Listed J O k c q m b₀ (Cyl D (len J O k c q m b₀)) T := by
  let n := len J O k c q m b₀
  apply tll s
  apply mul_lle
  have b : Inside (fun i => erased J O a D T k c q (b₀*m+i)) :=
    graph_exists ((FnV.fixed v).call ((Num.const _).add (Num.norm (V.root M))))
  have d : Inside (fun i => avg J O k c q n (b₀*m+i) (Cyl D n) T) :=
    graph_exists (avgD J O _ _ _ (Num.const _) ((Num.const _).add (Num.norm (V.root M)))
      (Num.const _) (RV.const _))
  apply sigma_mono b d
  intro i r
  exact avg_dominates J O (fun j l p => len_small J O h ⟨l,i,r,p⟩) T D a

theorem begun (a : Selected J O D T k c x t j l z)
    (r : i<fan c (lo x)) :
    Begun J k c (lo x) (chunk c (lo x) l) (z*fan c (lo x)+i) := by
  obtain ⟨y,p,w⟩ := (a.2.2 i r).2
  exact nonempty J O T D (branch J k c x t) p w

theorem genuine (h : MonotoneLengths J O k) (a : Selected J O D T k c x t j l z) (i : N M) :
    P J O k c (lo x) l z T i (Cyl D (L J O k c (lo x) l z i)) := by
  let s := (a.2.2 _ (slot_lt (fan_pos c (lo x)) i)).1
  exact actual_list J O h (branch J k c x t) s
    ((actual J O k c x t T).score_in D)

theorem monotone (h : MonotoneLengths J O k) (a : Selected J O D T k c x t j l z) :
    ∀ i j, i≤j → L J O k c (lo x) l z i ≤ L J O k c (lo x) l z j :=
  length_mono J O h (fan_pos _ _) (fun _ r => begun J O a r)

end Chunks
end Visits
end MartinLR.Transfer
