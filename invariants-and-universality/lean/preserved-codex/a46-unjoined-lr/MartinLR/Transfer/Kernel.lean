import MartinLR.Transfer.Signed
import RR.ModelEvery

/-! Internally finite kernels for a block of rows. T is total mass.
At a prefix there are n choices. Each input has k T tickets, each
output has k n times the mass of its remaining completions. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}

structure Law (n k T : N M) (f : Fn M) (H : N M → Fn M) : Prop where
  pos : 0 < k
  defined : Block.Table H
  rows : ∀ i, i<n → sigma n (H i) = k*T
  cols : ∀ j, j<n → sigma n (fun i => H i j) = k*n*f j

def read (w i j : N M) := look w (cp i j)

theorem readD (w : N M) : Block.Table (read w) :=
  fun i j => (Num.const _).look (i.cp j)

theorem encode (u : Block.Table H) (n : N M) :
    ∃ w, ∀ i j, i<n → j<n → read w i j = H i j := by
  let f := fun z => H (lo z) (hi z)
  let t := Num.norm (V.root M)
  have d : Inside f := graph_exists (u t.lo t.hi)
  refine ⟨tab (cp n n) f,fun i j a b => ?_⟩
  have e : cp i j < cp n n := cp_lt (llt (monoL _ (le_of_lt a)) (strictR n b))
  rw [read,look_tab d e]
  simp only [f,lo_cp,hi_cp]

theorem congr (p : Law n k T f H) {G : N M → Fn M} (u : Block.Table G)
    (e : ∀ i j, i<n → j<n → G i j = H i j) : Law n k T f G := by
  refine ⟨p.pos,u,?_,?_⟩
  · intro i a
    exact (sigma_eq (u.row i) (Block.Table.row p.defined i) (fun j b => e i j a b)).trans (p.rows i a)
  intro j b
  exact (sigma_eq (Block.Table.row (F:=fun j i => G i j) u.flip j)
    (Block.Table.row (F:=fun j i => H i j) (Block.Table.flip p.defined) j)
    (fun i a => e i j a b)).trans (p.cols j b)

/-- Clear all denominators at one level. The internal induction
works even when their count is not externally finite. -/
theorem clear_den (d : Inside f) (a : ∀ i, i<n → 0<f i) :
    ∃ l g, 0<l ∧ Inside g ∧ ∀ i, i<n → g i*f i=l := by
  let B := fun j l => ∀ i, i<j → ∃ t, t*f i=l
  have p : ∀ j, j ≤ n → ∃ l, 0<l ∧ B j l := by
    apply D.ind (r:=fun j => j≤n → ∃ l, 0<l ∧ B j l)
    · let j := Num.norm (V.root M)
      let l := Num.norm (V.last (base M))
      let i := Num.norm (V.last (base M).up)
      let t := Num.norm (V.last (base M).up.up)
      exact (j.le (Num.const _)).imp (D.exN (((Num.const _).lt l).and
        (D.allN ((i.lt j.up.up).imp (D.exN
          ((timesD t ((FnV.fixed d).call i.up)).eq l.up.up))))))
    · exact fun _ => ⟨1,one_pos,fun i u => (lt0 i u).elim⟩
    intro j ih u
    obtain ⟨l,b,v⟩ := ih (le_of_lt (Sle.mp u))
    refine ⟨l*f j,mul_pos b (a _ (Sle.mp u)),fun i h => ?_⟩
    rcases ltS.mp h with rfl|h
    · exact ⟨l,rfl⟩
    obtain ⟨t,e⟩ := v i h
    exact ⟨t*f j,by grind⟩
  obtain ⟨l,v,w⟩ := p n (refl _)
  obtain ⟨s,b⟩ := (tabulate (F:=fun i t => t*f i=l)
    (fun i t => (timesD t ((FnV.fixed d).call i)).eq (Num.const _)) n).mp w
  exact ⟨l,look s,v,Lottery.look_in _,b⟩

end Kernel
end CDF
end MartinLR.Transfer

