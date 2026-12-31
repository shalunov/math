import Directed.RowTables
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

namespace Tower

def width (r : N M) := order (IU823FO.pred (sequence r))

theorem smaller (r : N M) : 1 < IU823FO.pred (sequence r) := by
  have v := gt_two r
  rcases casesN (sequence r) with a|⟨k,a⟩
  · rw [a] at v;exact (lt0 _ v).elim
  rw [a,pred_s]
  rw [a] at v
  exact ss.mp v

theorem width_pos (r : N M) : 0 < width r := order_pos (smaller r)

theorem size_prod (v : hi r ≤ 1) (i : N M) : size (cell r i) = times (sequence r) (width r) := by
  have h := smaller r
  rw [size_cell v,width]
  rcases casesN (sequence r) with a|⟨k,a⟩
  · rw [a,pred0] at h;exact (lt0 _ h).elim
  rw [a,pred_s] at h ⊢
  exact order_step h

theorem project_at (t : Tower M) (r x : N M) :
    t.table.project (cp r x) = block (width r) x := by
  change coord (cp r x) = _
  rw [coord,lo_cp,hi_cp]
  rfl

theorem block_range (t : Tower M) (h : hi r ≤ 1) (v : i < t.table.size (cell r k)) :
    block (width r) i < sequence r ∧ offset (width r) i < width r := by
  change i < size (cell r k) at v
  rw [size_prod h] at v
  exact unpack_bound (width_pos _) v

theorem active (t : Tower M) (h : hi r ≤ 1) (i x y : N M) :
    t.table.mul (cp (cell r i) (cp 1 (cp x y))) = t.combine (sequence r) x y := by
  change atRow t.program (cell r i) 1 x y = _
  rw [program_at]
  simp only [operate,row,cell,lo_cp,hi_cp,ite_true,ite_eq_left h,ite_eq_right nz]

theorem cyclic (t : Tower M) : Cyclic t.table sequence := by
  constructor
  · intro r i x h v
    rw [project_at]
    exact (t.block_range h v).1
  intro r i x y h v w
  obtain ⟨lx,ux⟩ := t.block_range h v
  obtain ⟨ly,uy⟩ := t.block_range h w
  have c := (t.laws _ (smaller r)).closed ux uy
  have u := split_pack c (cyc (sequence r) (block (width r) x) (block (width r) y))
  simp only [project_at,t.active h]
  rw [comm]
  have e : block (width r) (t.combine (sequence r) x y) =
      cyc (sequence r) (block (width r) x) (block (width r) y) := u.1
  rw [e]
  exact (cyc_spec lx ly).2

theorem moves (t : Tower M) (r : N M) (h : hi r ≤ 1) : Moves t.table r := by
  intro i
  let x := pack (width r) 1 0
  refine ⟨x,?_,?_⟩
  · change x < size (cell r i)
    rw [size_prod h]
    exact packed (seq_prime _).1 (width_pos _)
  rw [project_at,(split_pack (width_pos r) 1).1]
  exact nz

theorem implemented (t : Tower M) :
    ∃ d : Design M, d.prime = sequence ∧ Implementation t.table d :=
  prime_implementation t.cyclic t.moves

end Tower
end Letter

end Product

end Directed
