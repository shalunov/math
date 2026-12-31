import MartinLR.Transfer.Fair
import MartinLR.Transfer.Integral

/-! Discard the last digit of every refined row simultaneously. All words,
row counts, and the operation itself are internal to the same model. -/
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

def head (b m : N M) := flat b m (fun i _ => i)
def extend (b m h t : N M) :=
  flat (volume (b*m) h) (b*m) (fun i j => look t i*b+head b m j)
def next (b m h t : N M) :=
  tab (volume (b*m) (S h)) (extend b m h t)
def shrink (b m h : N M) :=
  look (iter (tab 1 (fun _ => 0)) (next b m) h)

theorem headD (b m : N M) (i : Num A I) :
    Num A (fun z => head b m (I z)) :=
  flatD (V:=fun _ j _ => j) b m (Num.norm (V.last A)).up i

theorem extendD (b m : N M) (h : Num A I) (t : Num A J) (x : Num A K) :
    Num A (fun z => extend b m (I z) (J z) (K z)) := by
  let u := Num.norm (V.last A)
  let v := Num.norm (V.last A.up)
  apply sigmaD (F:=fun z i => sigma (b*m) (fun j =>
    if i*(b*m)+j = K z then look (J z) i*b+head b m j else 0)) (volumeD (Num.const _) h)
  apply sigmaD (A:=A.up) (F:=fun z j => if asN M z.2*(b*m)+j = K z.1 then
    look (J z.1) (asN M z.2)*b+head b m j else 0) (Num.const _)
  exact Num.cond (((timesD u.up (Num.const _)).add v).eq x.up.up)
    ((timesD (t.up.up.look u.up) (Num.const _)).add (headD b m v)) (Num.const _)

theorem nextD (b m : N M) (h : Num A I) (t : Num A J) :
    Num A (fun z => next b m (I z) (J z)) :=
  Num.tab (volumeD (Num.const _) h.s) (extendD b m h.up t.up (Num.norm (V.last A)))

theorem shrinkD (b m : N M) (h : Num A I) (t : Num A J) :
    Num A (fun z => shrink b m (I z) (J z)) :=
  (Num.iter (s:=fun _ => next b m) (Num.const _) h
    (nextD b m (Num.norm (V.last A)).up (Num.norm (V.last A.up)))).look t

theorem shrink_in (b m h : N M) : Inside (shrink b m h) := Lottery.look_in _

theorem size_s (b h : N M) : volume b (S h)=volume b h*b := (volS _ _).trans (times_comm _ _)

theorem head_eq (a : i<b) (c : j<m) : head b m (i*m+j)=i :=
  flat_entry (V:=fun i _ => i) (fun i _ => i) a c

theorem zero (l : i<volume (b*m) 0) : shrink b m 0 i=0 := by
  rw [vol0] at l
  unfold shrink
  rw [iter_zero _ (show Step (next b m) from fun h t => nextD b m h t),
    look_tab (inside_const _) l]

theorem step (l : w<volume (b*m) h) (p : i<b) (q : j<m) :
    shrink b m (S h) (w*(b*m)+(i*m+j)) = shrink b m h w*b+i := by
  have z := index_lt p q
  have a := index_lt l z
  rw [←size_s] at a
  let t := iter (tab 1 (fun _ => (0:N M))) (next b m) h
  have r : Inside (extend b m h t) := graph_exists
    (extendD b m (Num.const h) (Num.const t) (Num.norm (V.root M)))
  unfold shrink
  rw [iter_succ _ (show Step (next b m) from fun h t => nextD b m h t),next,look_tab r a]
  change flat _ _ _ _ = look t w*b+i
  rw [flat_entry (V:=fun i j => look t i*b+head b m j)
    (fun i j => (timesD ((Num.const _).look i) (Num.const _)).add (headD b m j)) l z,
    head_eq p q]

theorem bound (a : w<volume (b*m) h) : shrink b m h w<volume b h := by
  revert w
  apply D.ind (r:=fun h => ∀ w, w<volume (b*m) h → shrink b m h w<volume b h) _ _ _ h
  · let i := (Num.norm (V.root M)).up
    let t := Num.norm (V.last (base M))
    exact D.allN ((t.lt (volumeD (Num.const _) i)).imp
      ((shrinkD b m i t).lt (volumeD (Num.const _) i)))
  · intro i l
    rw [zero l,vol0]
    exact one_pos
  intro h ih w p
  rw [size_s] at p ⊢
  obtain ⟨x,u,y,v,rfl⟩ := decompose p
  obtain ⟨i,c,j,e,rfl⟩ := decompose v
  rw [step u c e]
  exact index_lt (ih _ u) c

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
