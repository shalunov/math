import MartinLR.Transfer.ExactInverse

/-! A rational cumulative mass cannot be the exact point of a random
input row. All denominators here are model integers. -/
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

variable {R O Y : Real M} {α β : Fn M}

theorem mulPC (v : Computes f α) (w : Computes f β) :
    Computes f (fun i => α i*β i) :=
  loop (s:=fun i _ z => plus z (β i)) v (kon 0)
    (ident.right.right.add (w.ap ident.left))

def Encodes (n b w : N M) (R : Real M) := ∀ k,
  rank R (n+k)*b ≤ w*pow k ∧ w*pow k ≤ S (rank R (n+k))*b

theorem interior (a : MartinLof O R) (l : 0<b) (e : Encodes n b w R) (k : N M) :
    rank R (n+k)*b < w*pow k := by
  obtain ⟨j,x⟩ := strict_prefix a (n+k)
  rw [plus_eq,←Steps.scale] at x
  have z := tll (mul_rlt x l) (show rank R (n+k+j)*b≤w*pow (k+j) from by
    rw [show n+k+j=n+(k+j) by grind]; exact (e _).1)
  rw [powPlus,show rank R (n+k)*pow j*b=rank R (n+k)*b*pow j by grind,
    show w*(pow k*pow j)=w*pow k*pow j by grind] at z
  exact (total _ _).resolve_left (fun u => nlt (mul_rle u _) z)

theorem irrational (a : MartinLof O R) (l : 0<b) : ¬Encodes n b w R := by
  intro e
  let P := fun k i => i*b<w*pow k ∧ w*pow k≤S i*b
  have d : Check (bit O) (fun i => P (lo i) (hi i)) := by
    have h := mulPC (f:=bit O) (kon w) (shiftPC (kon 1) ident.left)
    exact (Check.lt (mulPC ident.right (kon _)) h).both
      (Check.le h (mulPC ident.right.succ (kon _)))
  have p (k) : P k (rank R (n+k)) := ⟨interior a l e _,(e _).2⟩
  obtain ⟨f,g,t⟩ := RR.Internal.choose_check (P:=P) d (fun k => ⟨_,p k⟩)
  have u (i : N M) : f i=rank R (n+i) := by
    apply anti
    · exact (total _ _).resolve_right fun b =>
        nlt (ll (p i).2 (mul_rle (Sle.mpr b) _)) (t i).1
    exact (total _ _).resolve_right fun b =>
      nlt (ll (t i).2 (mul_rle (Sle.mpr b) _)) (p i).1
  apply random_not_le a
  apply rank_read
  apply ((Check.lt ident (kon n)).choose (rankPC (kon (Cyl R n)) ident)
    (g.ap (ident.cut (kon n)))).cong
  intro i
  split
  · rename_i b
    exact (rank_agree ((agreeCyl (sample_mem _)).mono (le_of_lt b))).symm
  rename_i b
  rw [u,restore ((total _ _).resolve_right b)]

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
