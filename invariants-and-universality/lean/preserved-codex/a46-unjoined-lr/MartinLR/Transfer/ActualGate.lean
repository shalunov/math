import MartinLR.Transfer.Candidate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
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

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

theorem passes_at (h : MonotoneLengths J O k) (v : Selected J O D T k c x t j l z)
    (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n) :
    testAt J O (branch J k c x t) k c (lo x) l z s i
      (parent (L J O k c (lo x) l z) D (midAt s (S i))) T := by
  have u : midAt s (S i) ≤ fan c (lo x) := by
    rw [Chunks.arity]
    have m := b.mid_le (Sle.mpr g)
    simp only [←Counting.mul_eq,Limit.mul_bridge] at m
    exact m
  rw [testAt,Spacing.parent,pred_s,passes]
  rw [←prefix_score J O h (usable J O v) (ltS.mpr (zle _)) (b.strict i) u
    (agreeCyl (sample_mem (Cyl D _))) T (branchIn J k c x t)]
  exact (v.2.2 _ (slot_lt (fan_pos _ _) _)).1

theorem true_word (h : MonotoneLengths J O k) (v : Allocation.Safe J O D T k c x t j l z)
    (g : i<Schedule.lanes (plan c (lo x)).s) :
    let U := L J O k c (lo x) l z
    let b := Allocation.phase J O T (lo x) j
    output J O (branch J k c x t) k c (lo x) l z b i (parent U D (midAt b i)) T =
      parent U D (midAt b (S i)) := by
  intro U b
  have r := v.2
  have m : nextAt J O k c (lo x) l z b i (parent U D (midAt b i)) T =
      parent U D (midAt b (S i)) :=
    midpoint r.spaced r.entries r.listed r.order r.pruned r.last r.safe g
  unfold output
  dsimp only
  rw [m,ite_eq_left (passes_at J O h v.1 r.spaced g)]

def runAt (a : Fn M) (k c q l z s i u : N M) (T : Real M) (r : N M) :=
  output J O a k c q l z s i u (refreshed C k J O c
    (a (indexAt c q l z (S (Spacing.endAt s i)))) T r)

theorem runIn (h : Inside a) (k c q l z s i u : N M) (T : Real M) :
    Inside (runAt J O a k c q l z s i u T) :=
  graph_exists (outputD J O h k c q l z s i (Num.const _) (fillD (Cut.maskD _ _)
    (RV.const _) (Energy.pointD (coins J O k) (Num.norm (V.root M)))))

theorem output_pass (d : output J O a k c q l z s i u T=S j) :
    testAt J O a k c q l z s i (S j) T := by
  unfold output at d
  dsimp only at d
  split at d
  next w => exact d ▸ w
  exact (sn _ d.symm).elim

theorem price (l' : Cut.Limit C.K (cutOf c)) (v : Usable J k c (lo x) l z)
    (p : Branches J k c x t a) (h : Computes C.o a) (s i u j : N M) (T : Real M) :
    16*tally (fun r => runAt J O a k c (lo x) l z s i u T r = S j) (Q J O k) ≤ Q J O k := by
  let B := S (Spacing.endAt s i)
  let m := chunk c (lo x) l
  let b := position c (lo x) z B
  let I := b*m
  have ex := active_index J v B
  apply Filtered.atom (V:=input J O (sample j) k c (lo x) I)
    (β:=cutOf c) (ξ:=upper C c (a I)) (t:=R J k c (lo x)*Q J O k)
    (coins J O k) C.order (ξIn _ _ _ I h)
    (inputD J O _ _ _ _ _) (fun i _ => inputWindow J O _ _ _ _ _ _)
    _ _ (mul_pos (pow_pos _) (pow_pos _)) (chunk_pos c (lo x) l)
    (runIn J O h.1 k c (lo x) l z s i u T) T
  · intro r _ e
    rw [←amounts_eq J O h T k c x m b j r (fun _ => in_range J v B)]
    have y := output_pass J O e
    rw [testAt,pred_s,passes] at y
    rw [amounts,pred_s,reassoc,show R J k c (lo x)*Q J O k*m=m*(R J k c (lo x)*Q J O k) by grind]
    exact mul_llt (ltS.mpr (zle _)) y
  · intro i _
    unfold ξ
    split <;> exact (picked l' _).2.1
  intro i _
  unfold ξ
  split
  · exact ordered J l' p ex (by assumption) (leP _ _)
  exact .inl rfl

theorem alternative (v : AtCall J k c x t) (l' : Cut.Limit C.K (cutOf c))
    (d : Usable J k c (lo x) l z) (s i u : N M) (T : Real M) :
    let G := runAt J O (branch J k c x t) k c (lo x) l z s i u T
    Q J O k < 2*tally (fun r => G r = 0) (Q J O k) ∨
      ∃ j, Q J O k ≤ 4*Block.weight G (Q J O k) j ∧ 2*Block.weight G (Q J O k) j ≤ Q J O k := by
  intro G
  have b := branchPC J (kon k) (kon c) (kon x) (kon t) ident
  exact Filtered.split_rule (runIn J O b.1 k c (lo x) l z s i u T) (pow_pos _)
    (fun j => price J O l' d (branch_ok J v l') b s i u j T)

end Book
end Visits
end MartinLR.Transfer

