import MartinLR.Transfer.Recover
import MartinLR.Transfer.Rule
import MartinLR.Transfer.Signs

/-! Both outcomes of the last score filter, on the same space of
rectangular block words. Threshold zero encodes the copy case. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

namespace Trial
variable {d θ j a₀ a₁ a₂ : N M} {R O Y Z B : Real M}


def Valid (h n : N M) (g : Fn M) (θ : N M) :=
  if θ=0 then count n h < 2*tally (fun w => g w=0) (count n h)
  else count n h ≤ 4*Block.weight g (count n h) θ ∧ 2*Block.weight g (count n h) θ ≤ count n h

theorem choose (a : Inside g) (h n : N M)
    (atoms : ∀ j, 16*tally (fun r => g r = S j) (count n h) ≤ count n h) :
    ∃ θ, Valid h n g θ := by
  rcases Filtered.split_rule a (count_pos n h) atoms with t|⟨θ,b,c⟩
  · exact ⟨0,by simpa [Valid] using t⟩
  have l : θ≠0 := by
    intro x
    rw [x,Block.weight_zero a,←mul_eq,times_zero] at b
    exact nlt b (count_pos n h)
  exact ⟨θ,by simpa [Valid,l] using And.intro b c⟩

def Map (h n d : N M) (g : Fn M) (θ : N M) (s : Prop) (R B : Real M) :=
  if θ=0 then Same h R B else
    Exact h n (density s (Block.portion g θ) (count n h) d) R B

def Paid (h n d : N M) (g : Fn M) (θ : N M) (s : Prop) (B : Real M) :=
  if θ=0 then g (pack n B h)=0 else Found s h n d (Block.portion g θ) B

def PaidAt (h n d : N M) (g : Fn M) (θ : N M) (s : Prop) (k w : N M) :=
  if θ=0 then g (reduced n k h w)=0 else Seen s h n d (Block.portion g θ) k w

theorem paidD (h n d θ k : N M) (s : Prop) (a : Inside g) :
    LocalPred M (PaidAt h n d g θ s k) := by
  intro Γ A I i
  by_cases b : θ=0
  · simp only [PaidAt,ite_eq_left b]
    exact (((FnV.fixed a).call (shrinkD _ _ (Num.const _) i)).eq (Num.const _))
  simp only [PaidAt,ite_eq_right b]
  exact seenD s h n d (Block.portionD a _) (Num.const k) i

theorem read_iff (a : Inside g) (p : 2≤d) (s : Prop) :
    Paid h n d g θ s B ↔ ∀ k, PaidAt h n d g θ s k (pack (n+k) B h) := by
  by_cases q : θ=0
  · simp only [Paid,PaidAt,ite_eq_left q,reduced,project]
    exact ⟨fun u _ => u,fun u => u 0⟩
  simp only [Paid,PaidAt,ite_eq_right q]
  exact found_iff (Block.portionD a _) p

theorem read_le (a : Inside g) (p : 2≤d) (s : Prop) (l : i≤k)
    (w : PaidAt h n d g θ s k (pack (n+k) B h)) :
    PaidAt h n d g θ s i (pack (n+i) B h) := by
  by_cases q : θ=0
  · simp only [PaidAt,ite_eq_left q,reduced,project] at w ⊢
    exact w
  simp only [PaidAt,ite_eq_right q] at w ⊢
  exact seen_mono (Block.portionD a _) p l w

theorem price (a : Inside g) (p : 2≤d) (s : Prop) (v : Valid h n g θ) (k : N M) :
    count (n+k) h≤4*d*tally (PaidAt h n d g θ s k) (count (n+k) h) := by
  by_cases q : θ=0
  · simp only [Valid,ite_eq_left q] at v
    have z : LocalPred M (fun w => g w=0) := fun i => ((FnV.fixed a).call i).eq (Num.const _)
    have u : PaidAt h n d g θ s k=expand n k h (fun w => g w=0) := by
      funext i
      rw [PaidAt,ite_eq_left q];rfl
    rw [u,mass_expand _ _ _ z,count_add]
    have t : 2≤4*d := ll p (ll (.inl (show d=1*d by grind))
      (mul_rle (one_le_of_pos (show (0:N M)<4 from ltS.mpr (zle _))) d))
    exact ll (mul_lle _ (le_of_lt v)) (ll (.inl (show
      count k h*(2*tally (fun w => g w=0) (count n h))=
        2*(count k h*tally (fun w => g w=0) (count n h)) by grind)) (mul_rle t _))
  simp only [Valid,ite_eq_right q] at v
  have u : PaidAt h n d g θ s k=Seen s h n d (Block.portion g θ) k := by
    funext i
    rw [PaidAt,ite_eq_right q]
  rw [u]
  exact price_seen s (Block.portionD a θ) p v.1 v.2 k

end Trial
end Mesh
end Kernel
end CDF
end MartinLR.Transfer
