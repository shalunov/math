import MartinLR.Grid.Dispatch
import MartinLR.Weighted.Program
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 210000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Issue
open Computes
variable {s : N M}

def factor (k d : N M) := S k * S (S k) * pow d
theorem pos (k d : N M) : 0 < factor k d :=
  mul_pos (mul_pos (ltS.mpr (zle _)) (ltS.mpr (zle _))) (pow_pos _)

def Fits (k d s v : N M) := v*factor k d ≤ pow s ∧ pow s < S v*factor k d

theorem fits (k d s : N M) : ∃ v, Fits k d s v := by
  let P := fun v => pow s < S v * factor k d
  have a : ∃ v, P v := by
    have r : 1 ≤ factor k d := Sle.mpr (pos k d)
    have z := mul_lle (S (pow s)) r
    rw [←mul_eq,times_one] at z
    exact ⟨pow s,tll (next _) z⟩
  obtain ⟨v,b,l⟩ := Machine.least (P:=P) ((Num.const _).lt
    (timesD (Num.norm (V.root M)).s (Num.const _))) a
  refine ⟨v,?_,b⟩
  rcases casesN v with rfl|⟨j,rfl⟩
  · rw [←mul_eq,times0];exact zle _
  exact (total _ _).resolve_right (l j (next _))

/-- Lower dyadic approximation to the weight of a path in tree S k,
    for a leaf interval of absolute depth d. -/
def price (k d s : N M) := (fits k d s).choose
theorem exact_price (k d s : N M) : Fits k d s (price k d s) := (fits _ _ _).choose_spec

theorem maximal (v : Fits k d s x) (l : y * factor k d ≤ pow s) : y ≤ x :=
  (total _ _).resolve_right fun t => nlt (ll (mul_rle (Sle.mpr t) _) l) v.2

theorem growing (k d s : N M) : ev (price k d s) ≤ price k d (S s) := by
  apply maximal (exact_price _ _ _)
  rw [twoS,show ev (price k d s) * factor k d = 2*(price k d s*factor k d) by
    change (price k d s+price k d s)*_ = _;grind]
  exact mul_lle _ (exact_price _ _ _).1

theorem half (l : factor k d ≤ pow s) :
    pow s ≤ 2 * price k d s * factor k d := by
  have u : 1 ≤ price k d s := maximal (exact_price _ _ _) (by rw [←mul_eq,times_comm,times_one];exact l)
  have v : S (price k d s) ≤ 2 * price k d s := by
    rw [succ_add]
    exact ll (add_bound (refl _) u) (Or.inl (by grind))
  exact ll (le_of_lt (exact_price k d s).2) (mul_rle v _)

theorem pricePC {o K B T : Fn M} (a : Computes o K) (b : Computes o B) (c : Computes o T) :
    Computes o (fun z => price (K z) (B z) (T z)) := by
  let P := fun z y => Fits (K z) (B z) (T z) y
  have h : Check o (fun i => P (lo i) (hi i)) := by
    have g := (mulPC (mulPC a.succ a.succ.succ) (powerPC b)).ap ident.left
    have p := (powerPC c).ap ident.left
    exact (Check.le (mulPC ident.right g) p).both (Check.lt p (mulPC ident.right.succ g))
  obtain ⟨f,u,q⟩ := choose_check (P:=P) h (fun z => fits _ _ _)
  refine u.cong (fun i => ?_)
  have p := exact_price (K i) (B i) (T i)
  rcases maximal p (q i).1 with e|e
  · exact e
  exact False.elim (nlt (maximal (q i) p.1) e)

end Schedule.Issue

end MartinLR.Grid
