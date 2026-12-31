import MartinLR.Transfer.PairCost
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

namespace Allocation
variable {p s b₀ : N M} {I U' V' L' : Γ → N M} {R' : Γ → Real M}

open Chunks

theorem enough (c q : N M) :
    let s := (plan c q).s
    S (S (S q))+4*s≤4*s+4*s := by
  have v : S (S (S q)) ≤ 4*(plan c q).s :=
    Grid.slack (3*q+4*Walk.exponent c+4*Walk.height c+37) (by
      change _=4*(q+Walk.exponent c+Walk.height c+10)
      simp only [succ_add];grind)
  exact monoL _ v

theorem unique_pick {L : Layout M} {l' y : N M}
    (h : L.Pick x l z) (u : L.Pick x l' y) : l=l' ∧ z=y := by
  obtain ⟨a,b,w,r,e⟩ := h
  obtain ⟨c,d,v,g,f⟩ := u
  have h := index_lt b r
  have t := index_lt d g
  rw [L.exact_size (Sle.mpr a)] at h
  rw [L.exact_size (Sle.mpr c)] at t
  have u := e.symm.trans f
  obtain rfl := uniqueIndex h t u
  exact ⟨rfl,uniqueIndex r g (anti (drop_add (.inl u)) (drop_add (.inl u.symm)))⟩

theorem conflict_price {A : Fn M} {B : N M → N M → Real M}
    (u : Inside A) (v : Spacing.Entries B) (l : ∀ i j, i≤j → A i≤A j) (c q p : N M) :
    let s := (plan c q).s
    Thin (fun T => Spacing.Ambiguous A B (fan c q) (rows c q) (Schedule.lanes s)
      (pair p s T)) (q+4*s) := by
  intro s
  have g : LocalPred M (Spacing.Ambiguous A B (fan c q) (rows c q) (Schedule.lanes s)) :=
    fun w => Spacing.sumEventD (Spacing.trialD u v _ _) (Num.const _) w
  apply price g
  have a := Spacing.total_price u v l (rows c q) (Schedule.lanes s) (Schedule.span s) (cap s)
  simp only [←Counting.mul_eq,Limit.mul_bridge] at a
  rw [Chunks.arity]
  apply ll (mul_lle _ a)
  refine ll (.inl ?_) (mul_rle (budget s q (enough _ _)) (Schedule.span s))
  change pow (q+4*s)*(8*Schedule.lanes s*Rates.ranks s*Rates.ranks s*Schedule.span s) = _
  grind

def start (i j : N M) := beginAt J O i + charge J i + j*stride (scale J i)
def phase (T : Real M) (i j : N M) :=
  pair (start J O i j) (scale J i) (lane 0 T)

theorem after (i j : N M) : beginAt J O i+charge J i≤start J O i j := leP _ _

theorem finished (a : j<blocks J i) :
    start J O i j+stride (scale J i)≤beginAt J O i+reserve J i := by
  have u := mul_rle (Sle.mpr a) (stride (scale J i))
  unfold start reserve
  rw [succ_add] at u
  apply ll _ (monoR _ (monoR _ u))
  exact .inl (by simp only [plus_eq];grind)

theorem startPC (y : C.o=IU823FO.bit Y) (i : Computes C.o f) (j : Computes C.o g) :
    Computes C.o (fun z => start J O (f z) (g z)) :=
  (((beginPC J O y).ap i).add ((chargePC J).ap i)).add
    (mulPC j (stridePC ((sPC J).ap i)))

end Allocation
end Visits
end MartinLR.Transfer
