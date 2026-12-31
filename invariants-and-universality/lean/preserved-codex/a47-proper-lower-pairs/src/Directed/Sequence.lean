import Directed.Ready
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


namespace Design
variable {d : Design M} {I D₀ : M.obj} {s₀ : Seed M} {F : Obs M}

/-- Enumerate the original positions once, using parity in the model. -/
def position (d : Design M) (a : Seed M) (k : N M) :=
  if hi (div2 k) = 0 then leftAt a (lo (div2 k)) else d.rightAt a (lo (div2 k))

theorem even_position (d : Design M) (a : Seed M) (k) :
    d.position a (ev k) = leftAt a k := by
  simp only [position,div_even,hi_cp,lo_cp,ite_true]

theorem odd_position (d : Design M) (a : Seed M) (k) :
    d.position a (S (ev k)) = d.rightAt a k := by
  simp only [position,div_odd,hi_cp,lo_cp,ite_eq_right nz]

theorem position_code (ad : AD M) (d : Design M) (a : Seed M) :
    ∃ G₀, ∀ k, entry M G₀ k = d.position a k := by
  refine real_choice (P:=fun k Y => Y = d.position a k) ad ?_ (fun _ => ⟨_,rfl⟩)
  intro Γ A k x i y
  let r := (FnV.fixed (compDiv (Null M)).1).call i
  let l := RV.const (A:=A) a.label
  let b := RV.const (A:=A) a.base
  exact Representation.eqD y (branchD (r.hi.eq (Num.const _))
    (b.join (permD l (RV.const a.chart) r.lo)) (b.join (permD l (RV.const (d.right a)) r.lo)))

theorem Prepared.every (u : d.Prepared Q I D₀ R Z i) (k) :
    Inverse.ready Q (entry M I i) (rowMask M D₀ i k) (d.position (d.batch I R Z i) k) := by
  rcases parity k with ⟨l,rfl|rfl⟩
  · rw [even_position]
    exact (u l).1
  rw [odd_position]
  exact (u l).2

theorem Good.position_fiber (h : High J P C) (p : TLe C B)
    (q : inFiber J B (join P R) T (entry M I i))
    (w : d.Good J F R (d.batch I R Z i)) (k) :
    inFiber J B (join P R) (join T (Program.readout Z d.bits)) (d.position (d.batch I R Z i) k) := by
  let a := d.batch I R Z i
  have u : TLe P a.base := h.1.trans (p.trans q.1)
  have t := tuple_upper (s₀:=a) w.2.1 w.2.2.1 u q.2.2
  have e : degree (join P R) = degree (join P (d.root a)) :=
    congrArg (fun x => degree (join P x)) w.2.2.1.symm
  rcases parity k with ⟨l,rfl|rfl⟩
  · rw [even_position]
    exact ⟨q.1.trans (join_l _ _),(w.2.2.2.2.1 l).1.trans q.2.1,
      (join_eq_degree (rfl : degree (leftAt a l) = _) e).trans ((Chart.left_upper w.2.1 u l).trans t)⟩
  rw [odd_position]
  exact ⟨q.1.trans (join_l _ _),(w.2.2.2.2.2 l).1.trans q.2.1,
    (join_eq_degree (rfl : degree (d.rightAt a l) = _) e).trans
      (((Classical.choice w.1).right_upper w.2.1 u l).trans t)⟩

theorem Chart.position_join (a : d.Chart s₀) (v : d.Valid s₀) (l : k ≠ t) :
    degree (join (d.position s₀ k) (d.position s₀ t)) = degree s₀.tuple := by
  rcases parity k with ⟨x,rfl|rfl⟩ <;> rcases parity t with ⟨y,rfl|rfl⟩ <;>
    simp only [even_position,odd_position] <;> apply (degree_eq _ _).mpr
  · exact ⟨join_le (left_le _ _) (left_le _ _),
      both_left s₀ (fun e => l (congrArg ev e)) (join_l _ _) (join_r _ _)⟩
  · exact ⟨join_le (left_le _ _) (right_le v _),a.both_sides (join_l _ _) (join_r _ _)⟩
  · exact ⟨join_le (right_le v _) (left_le _ _),a.both_sides (join_r _ _) (join_l _ _)⟩
  exact ⟨join_le (right_le v _) (right_le v _),
    a.both_right (fun e => l (congrArg (fun i => S (ev i)) e)) (join_l _ _) (join_r _ _)⟩
end Design

end Directed
