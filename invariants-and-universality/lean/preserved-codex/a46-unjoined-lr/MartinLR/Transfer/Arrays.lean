import MartinLR.Transfer.Unscale

/-! A binary tape represents an array by the monograph's pairing. Its
first h rows at depth n give a base-2^n path in the conditional kernel. -/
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

variable {Z : Γ → Real M} {R B : Real M} {p : Fn M}
def appendRow (n : N M) (R : Real M) (i j : N M) := j*pow n+rank (lane i R) n
def pack (n : N M) (R : Real M) := iter 0 (appendRow n R)

theorem packD (n : Num A I) (r : RV A Z) (h : Num A J) :
    Num A (fun z => pack (I z) (Z z) (J z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  exact Num.iter (s:=fun z => appendRow (I z) (Z z)) (Num.const _) h
    ((timesD j (Energy.powD n.up.up)).add (rankD (laneD i.up r.up.up) n.up.up))

theorem pack_in (n : N M) (R : Real M) : Inside (pack n R) :=
  graph_exists (packD (Num.const _) (RV.const _) (Num.norm (V.root M)))

theorem append_step (n : N M) (R : Real M) : Step (appendRow n R) :=
  fun i j => (timesD j (Num.const _)).add (rankD (laneD i (RV.const _)) (Num.const _))

theorem start (n : N M) (R : Real M) : pack n R 0=0 := iter_zero _ (append_step n R)
theorem add_row (n : N M) (R : Real M) (i : N M) :
    pack n R (S i)=pack n R i*pow n+rank (lane i R) n := iter_succ _ (append_step n R) _

theorem size (n : N M) (R : Real M) (h : N M) :
    pack n R h<volume (pow n) h := by
  apply D.ind (r:=fun h => pack n R h<volume (pow n) h) _ _ _ h
  · let i := Num.norm (V.root M)
    exact ((FnV.fixed (pack_in n R)).call i).lt (volumeD (Num.const _) i)
  · rw [start,vol0]; exact one_pos
  intro i l
  rw [add_row,size_s]
  exact index_lt l (rank_bound _ _)

theorem local_pack (l : Agree R B (cp h n)) : pack n R h = pack n B h := by
  have q (i) (u : i<h) : rank (lane i R) n=rank (lane i B) n := by
    apply rank_agree
    intro j p
    rw [lane_bit,lane_bit]
    exact l _ (cp_lt (tll (strictR i p) (monoL _ (le_of_lt u))))
  apply D.ind (r:=fun i => i≤h → pack n R i=pack n B i) _ _ _ h (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((FnV.fixed (pack_in n R)).call i).eq
      ((FnV.fixed (pack_in n B)).call i))
  · intro _
    rw [start,start]
  intro i e p
  rw [add_row,add_row,e (le_of_lt (Sle.mp p)),q i (Sle.mp p)]

theorem cut_rank (n k : N M) (R : Real M) :
    ∃ a, a<pow k ∧ rank R (n+k)=rank R n*pow k+a := by
  obtain ⟨l,v⟩ := Steps.rank_span R n k
  obtain ⟨a,p⟩ := apart l
  rw [plus_eq] at p
  rw [p,succ_add,succ_add] at v
  refine ⟨a,?_,p⟩
  rw [show (rank R n+1)*pow k=rank R n*pow k+pow k by grind] at v
  apply Sle.mp
  rw [succ_add]
  grind only

theorem project (n k : N M) (R : Real M) (h : N M) :
    shrink (pow n) (pow k) h (pack (n+k) R h)=pack n R h := by
  apply D.ind (r:=fun i => shrink (pow n) (pow k) i (pack (n+k) R i)=pack n R i) _ _ _ h
  · let i := Num.norm (V.root M)
    exact (shrinkD _ _ i ((FnV.fixed (pack_in _ _)).call i)).eq ((FnV.fixed (pack_in _ _)).call i)
  · have y := size (n+k) R 0
    rw [powPlus] at y
    rw [zero y,start]
  intro i e
  have y := size (n+k) R i
  rw [powPlus] at y
  obtain ⟨a,p,v⟩ := cut_rank n k (lane i R)
  rw [add_row,v,powPlus,step y (rank_bound _ _) p,e,add_row]

theorem match_path (c : Path (pow n) h w p) (u : ∀ i, i<h →
    rank (lane i R) n=digit (pow n) p i) (v : i≤h) : pack n R i=p i := by
  apply D.ind (r:=fun i => i≤h → pack n R i=p i) _ _ _ i v
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((FnV.fixed (pack_in _ _)).call i).eq
      ((FnV.fixed c.defined).call i))
  · intro l
    have a := c.bound _ l
    rw [vol0] at a
    rw [start]
    exact ((ltS.mp a).resolve_right (lt0 _)).symm
  intro i e a
  have b := Sle.mp a
  rw [add_row,e (le_of_lt b),u i b,(c.next i b).2]

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
