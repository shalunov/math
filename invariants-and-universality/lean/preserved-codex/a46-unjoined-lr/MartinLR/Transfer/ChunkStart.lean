import MartinLR.Transfer.PrefixAverage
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

def Has (k c q m b j : N M) :=
  j<J.last k ∧ ∃ r, r<m ∧ portion J k c q (b*m+r) j≠0

def Begun (k c q m b : N M) := ∃ j, Has J k c q m b j
def first (k c q m b : N M) := minim (Has J k c q m b)
def len (k c q m b : N M) := lengthAt J O k (first J k c q m b)

theorem hasD (k c q m : N M) (b : Num A B') (j : Num A I) :
    IU823FO.D A (fun z => Has J k c q m (B' z) (I z)) := by
  let r := Num.norm (V.last A)
  exact (j.lt (Num.const _)).and (IU823FO.D.exN
    ((r.lt (Num.const _)).and (((portionD J k c q (((timesD b (Num.const _)).up).add r)
      j.up).eq (Num.const _)).neg)))

theorem started (u : Begun J k c q m b₀) : Has J k c q m b₀ (first J k c q m b₀) :=
  (min_spec (fun j => hasD J _ _ _ _ (Num.const _) j) u).1

theorem lenD (k c q m : N M) (b : Num A B') :
    Num A (fun z => len J O k c q m (B' z)) :=
  (FnV.fixed (lenIn J O k)).call (minD (P:=fun z => Has J k c q m (B' z))
    (hasD J k c q m b.up (Num.norm (V.last A))))

theorem precedes (e : i<j) (u : Has J k c q m i r) (v : Has J k c q m j t) : r<t := by
  obtain ⟨h,s,a,b⟩ := u
  obtain ⟨_,w,_,d⟩ := v
  exact earlier_leaf J h d b (tll (index_lt e a) (leP _ _))

theorem len_small (h : MonotoneLengths J O k) (u : Has J k c q m b₀ j) :
    len J O k c q m b₀ ≤ lengthAt J O k j := by
  have p : LocalPred M (Has J k c q m b₀) := fun i => hasD J _ _ _ _ (Num.const _) i
  have g := min_spec p ⟨_,u⟩
  rcases total (first J k c q m b₀) j with (v|v)|v
  · unfold len
    rw [v]
    exact refl _
  · exact h _ _ v u.1
  exact (g.2 j v u).elim

theorem len_mono (h : MonotoneLengths J O k) (e : i<j)
    (u : Begun J k c q m i) (v : Begun J k c q m j) :
    len J O k c q m i ≤ len J O k c q m j :=
  h _ _ (precedes J e (started J u) (started J v)) (started J v).1

theorem nonempty (T D : Real M) (a : Fn M) (h : r<m)
    (p : 0 < erased J O a D T k c q (b₀*m+r)) : Begun J k c q m b₀ := by
  apply Classical.byContradiction
  intro z
  have e := tll p (erased_le J O _ _ _ _ _ _ _)
  let i := b₀*m+r
  have g : resampled J O D T k c q i (cutOf c)=0 := by
    refine Eq.trans (sigma_eq (termIn J O _ _ _ _ _ _ _) (inside_const (0:N M)) ?_) ?_
    · intro j l
      have a : portion J k c q i j = 0 :=
        Classical.byContradiction (fun w => z ⟨j,l,r,h,w⟩)
      rw [a]
      grind
    rw [sum_const]
    grind
  exact ne_of_lt e g.symm

end Chunks
end Visits
end MartinLR.Transfer
