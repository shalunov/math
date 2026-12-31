import MartinLR.Transfer.LateCount
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {a b' u q t : N M} {P Q : Fn M} {W' : N M → Fn M}
  {F : Real M → N M}

theorem involutive (u : Inside f) (v : Inside g) (p : ∀ i, i<n → g i<n)
    (q : ∀ i, i<n → g (g i)=i) :
    sigma n (fun i => f (g i))=sigma n f := by
  let H := fun i j => if g i=j then f j else 0
  have d : Block.Table H := fun i j => Num.cond (((FnV.fixed v).call i).eq j)
    ((FnV.fixed u).call j) (Num.const _)
  have a : Inside (fun i => f (g i)) :=
    graph_exists ((FnV.fixed u).call ((FnV.fixed v).call (Num.norm (V.root M))))
  have y : sigma n (fun i => f (g i))=sigma n (fun i => sigma n (H i)) := by
    apply sigma_eq a (Block.Table.sums d n)
    intro i b
    have h : H i=Trials.onlyAt (g i) (f (g i)) := by
      funext j
      unfold H Trials.onlyAt
      split
      next x => rw [x]
      rfl
    rw [h];exact (Trials.single _ (p i b)).symm
  have e := Block.exchange d n n
  change sigma n (fun i => sigma n (H i))=sigma n (fun j => sigma n (fun i => H i j)) at e
  rw [y,e]
  apply sigma_eq (Block.Table.sums (Block.Table.flip d) n) u
  intro j b
  apply Eq.trans _ (Trials.single (f j) (p j b))
  apply sigma_eq (Block.Table.row (Block.Table.flip d) j) (Trials.only_in _ _)
  intro i c
  have z : g i=j ↔ g j=i := ⟨fun w => w ▸ q i c,fun w => w ▸ q j b⟩
  simp only [H,Trials.onlyAt,z]

theorem grouped (n k : N M) (u : Inside f) (v : Block.Table W')
    (a : ∀ i j, i<n → j<k → f (i*k+j)=W' i j) :
    sigma (n*k) f = sigma n (fun i => sigma k (W' i)) := by
  rw [←sum_blocks u]
  apply sigma_eq (Grid.block_in u k) (Block.Table.sums v k)
  intro i l
  have s : Inside (fun j => f (i*k+j)) :=
    graph_exists ((FnV.fixed u).call ((Num.const _).add (Num.norm (V.root M))))
  exact sigma_eq s (Block.Table.row v i) (a i · l ·)

theorem free_average (u : Mesh.Trial.Free (fun _ => True) k n g W') (d : Inside f) :
    sigma k (fun j => sigma n (fun i => f (W' i j))) = n*sigma k f := by
  let H := fun i j => f (W' i j)
  let t := fun p => g (hi (halves k p))*k + W' (lo (halves k p)) (hi (halves k p))
  let F := fun p => f (hi (halves k p))
  have v : Block.Table H := fun i j => (FnV.fixed d).call (u.wr i j)
  have m : Inside t := by
    let p := halvesD k (Num.norm (V.root M))
    exact graph_exists ((timesD ((FnV.fixed u.rd).call p.hi) (Num.const k)).add (u.wr p.lo p.hi))
  have s : Inside F := graph_exists
    ((FnV.fixed d).call (halvesD k (Num.norm (V.root M))).hi)
  have r (i j) (l : j<k) : t (i*k+j)=g j*k + W' i j := by
    simp only [t,halves_eq l,lo_cp,hi_cp]
  have q (p) (a : p<n*k) : t p<n*k ∧ t (t p)=p := by
    obtain ⟨i,c,j,l,rfl⟩ := decompose a
    have e := (u.closed _ _ c l trivial).2
    rw [r _ _ l,r _ _ e,u.written _ _ c l trivial,u.restore _ _ c l trivial]
    exact ⟨index_lt (u.range _ l trivial) e,rfl⟩
  have y := involutive s m (fun _ a => (q _ a).1) (fun _ a => (q _ a).2)
  have h : Inside (fun p => F (t p)) := graph_exists ((FnV.fixed s).call ((FnV.fixed m).call (Num.norm (V.root M))))
  rw [grouped n k h v
    (by intro i j a b; simp only [F,r i j b,halves_eq (u.closed _ _ a b trivial).2,hi_cp,H])] at y
  have z := grouped n k (W':=fun _ => f) s (fun _ i => (FnV.fixed d).call i)
    (by intro i j a b; simp only [F,halves_eq b,hi_cp])
  exact (Block.exchange v n k).symm.trans (y.trans z)

end Register
end MartinLR.Transfer
