import MartinLR.Transfer.ChildValues
import MartinLR.Transfer.Exceptional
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

def refreshed (C : Course M) (k : N M) (J : Journal C (join w X) e) (O : Observations Y)
    (c y : N M) (T : Real M) (r : N M) :=
  fill (Cut.mask C.K (S (upper C c y))) T (Energy.point (coins J O k) r)

def level (a : Fn M) (D T : Real M) (k c q m b : N M) :=
  (plan c q).inverse * Grid.block (erased J O a D T k c q) m b

def passes (a : Fn M) (D T : Real M) (k c q m b : N M) :=
  m*(R J k c q*Q J O k) < level J O a D T k c q m b

def amounts (a : Fn M) (T : Real M) (k c q m b w r : N M) :=
  16*level J O a (sample (pred w)) (refreshed C k J O c (a (b*m)) T r) k c q m b

theorem amountsD (h : Inside a) (T : Real M) (k c q m b : N M) :
    Block.Table (amounts J O a T k c q m b) := by
  intro Γ A I Z j r
  let s := fillD (Cut.maskD C.K (S (upper C c (a (b*m))))) (RV.const T)
    (Energy.pointD (coins J O k) r)
  apply timesD (Num.const _)
  apply timesD (Num.const _)
  exact Grid.blockD (F:=fun z => erased J O a (sample (pred (I z)))
    (refreshed C k J O c (a (b*m)) T (Z z)) k c q)
    (erasedVar J O h k c q (sampleD j.pred.up) s.up (Num.norm (V.last A))) (Num.const _) (Num.const _)

theorem reassoc (u v w : N M) : u*v*w = u*(v*w) := by grind

theorem amounts_eq (h : Computes C.o a) (T : Real M) (k c x m b j r : N M)
    (l : ∀ d, d<m → b*m+d < pow (Flow.block c (lo x))) :
    amounts J O a T k c (lo x) m b (S j) r =
      sigma m (fun d => Filtered.sample (coins J O k) C.K (cutOf c) (upper C c (a (b*m)))
        (ξ C c x a (b*m)) (R J k c (lo x)*Q J O k)
        (input J O (sample j) k c (lo x) (b*m)) T d r) := by
  let U := refreshed C k J O c (a (b*m)) T r
  have d : Scalar (input J O (sample j) k c (lo x) (b*m)) := inputD J O (sample j) k c (lo x) (b*m)
  have p : Scalar (Filtered.values (coins J O k) C.K (cutOf c) (ξ C c x a (b*m)) (R J k c (lo x)*Q J O k) (input J O (sample j) k c (lo x) (b*m))) := Filtered.valuesD (coins J O k) C.K (cutOf c) (R J k c (lo x)*Q J O k)
    (ξIn _ _ _ (b*m) h) d
  have q : Inside (fun i => erased J O a (sample j) U k c (lo x) (b*m+i)) :=
    graph_exists (erasedD J O h.1 U k c (lo x) (RV.const _) ((Num.const _).add (Num.norm (V.root M))))
  rw [amounts,pred_s,level,Grid.block,←reassoc,←sum_lmul _ q]
  exact sigma_eq (fnProd (inside_const _) q) (scalar_in p U)
    (fun i s => (inputEq J O _ _ k c x _ i a (l i s)).symm)

def decide (a g : Fn M) (T : Real M) (k c q m b : N M) :=
  Filtered.rule (R J k c q*Q J O k) m g (amounts J O a T k c q m b)

theorem accepts :
    decide J O a g T k c q m z r=S j ↔ g r=S j ∧
    passes J O a (sample j) (refreshed C k J O c (a (z*m)) T r) k c q m z := by
  rw [decide,Filtered.rule_iff,amounts,pred_s,passes,reassoc,show R J k c q*Q J O k*m=m*(R J k c q*Q J O k) by grind]
  have p : (0:N M)<16 := ltS.mpr (zle _)
  exact and_congr_right fun _ => ⟨fun u => (split_lt _ _).resolve_right
    (fun e => nlt (mul_lle _ e) u),mul_llt p⟩

theorem decision (l : Cut.Limit C.K (cutOf c)) (p : Branches J k c x t a)
    (h : Computes C.o a) (v : Active C c x (z*m))
    (b : ∀ d, d<m → z*m+d < pow (Flow.block c (lo x))) (u : Inside g)
    (T : Real M) (w : 0<m) :
    let G := decide J O a g T k c (lo x) m z
    Q J O k < 2*tally (fun r => G r = 0) (Q J O k) ∨
      ∃ j, Q J O k ≤ 4*Block.weight G (Q J O k) j ∧ 2*Block.weight G (Q J O k) j ≤ Q J O k := by
  apply Filtered.decision (V:=fun j => input J O (sample j) k c (lo x) (z*m))
    (x:=T) (β:=cutOf c) (ξ:=upper C c (a (z*m))) (coins J O k) C.order (ξIn _ _ _ (z*m) h)
    (fun j => inputD J O _ _ _ _ _) (fun j i _ => inputWindow J O _ _ _ _ _ _)
    _ _ (mul_pos (pow_pos _) (pow_pos _)) w u (amountsD J O h.1 T k c (lo x) m z)
    (fun j r _ => amounts_eq J O h T k c x m z j r b)
  · intro i _
    unfold ξ
    split <;> exact (picked l _).2.1
  intro i _
  unfold ξ
  split
  · exact ordered J l p v (by assumption) (leP _ _)
  exact .inl rfl

end Book
end Visits
end MartinLR.Transfer

