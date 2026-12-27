import CHDetect

/-! The central test at its physical integer positions, including the
margin divisor and both exact endpoints. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem window_calc {p J U k g v t : ℕ} (hp : 2 ≤ p) (hj : 0 < J) (hu : 0 < U)
    (hk : k = J * (2*p^2*U)) (hv : v < 2*p^2) (ht : t < U) :
    Window.central p J k (t + U*v + 2*p^2*U*g) ↔ p ≤ v ∧ v < 2*p^2-p := by
  have h₁ : k/J = 2*p^2*U := by rw [hk,Nat.mul_div_cancel_left _ hj]
  have h₂ : k/(2*p*J) = p*U := by
    apply Nat.div_eq_of_eq_mul_right (by positivity)
    rw [hk]; ring
  have h₃ : t+U*v < 2*p^2*U := by
    have h := Nat.mul_le_mul_right U hv
    rw [Nat.succ_mul] at h
    rw [Nat.mul_comm U v]; omega
  have h₄ : (t+U*v)/U = v := by rw [Nat.add_mul_div_left _ _ hu,Nat.div_eq_of_lt ht,zero_add]
  simp only [Window.central,h₁,h₂,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₃]
  rw [← Nat.sub_mul,← Nat.le_div_iff_mul_le hu,← not_le,← Nat.le_div_iff_mul_le hu,h₄,not_le]

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

def unit := s.val*s.val*B.L
theorem k_formula : B.k = B.F.grid.J * (2*B.F.grid.p^2*B.unit) := by
  change Twist.blocks n a.q * (B.F.groups.val * (2*B.F.grid.p^2 * (s.val*s.val)) * B.L) =
    Twist.blocks n a.q * B.F.groups.val * (2*B.F.grid.p^2*(s.val*s.val*B.L))
  simp only [Nat.mul_assoc]

theorem divisible : 2*B.F.grid.J*B.F.grid.p^2 ∣ B.k := by
  rw [B.k_formula]
  exact ⟨B.unit,by ring⟩

theorem window (c : B.Cell) (z : B.Time) :
    Window.central B.F.grid.p B.F.grid.J B.k (finProdFinEquiv (c,z)).val ↔
      B.F.grid.middle (B.block c) := by
  obtain ⟨⟨d,g,v,xy⟩,rfl⟩ := B.address.surjective c
  change Window.central _ _ _ (finProdFinEquiv (B.cell d g v xy,z)).val ↔
    B.F.grid.middle (B.block (B.cell d g v xy))
  rw [B.cell_block]
  let t := finProdFinEquiv (finProdFinEquiv xy,z)
  let j := finProdFinEquiv (d,g)
  have he : (finProdFinEquiv (B.cell d g v xy,z)).val =
      t.val + B.unit*v.val + 2*B.F.grid.p^2*B.unit*j.val := by
    change (finProdFinEquiv (finProdFinEquiv (d,finProdFinEquiv (g,
      finProdFinEquiv (v,finProdFinEquiv xy))),z)).val = _
    erw [finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
    simp only [finProdFinEquiv_apply_val,t,j,unit,Stage.N]
    ring
  rw [he]
  exact window_calc B.F.grid.hp B.F.grid.groups_pos
    (Nat.mul_pos (Nat.mul_pos s.property s.property) B.Lpos) B.k_formula v.isLt t.isLt

theorem physical_center (j k : B.Out) :
    (∀ p : Fin B.k, Window.central B.F.grid.p B.F.grid.J B.k p.val →
      B.physical j p = B.physical k p) ↔ trim B.F.grid.wide j = trim B.F.grid.wide k := by
  rw [← B.central_iff]
  constructor
  · intro he c h z
    let p := (finCongr B.columns).symm (finProdFinEquiv (c,z))
    have hh := he p ((B.window c z).mpr h)
    rw [B.ordered,B.ordered] at hh
    simp only [p,apply_symm_apply,B.at_cell] at hh
    exact hh
  · intro he p hp
    rw [B.ordered,B.ordered]
    obtain ⟨⟨c,z⟩,hz⟩ := finProdFinEquiv.surjective (finCongr B.columns p)
    rw [← hz,B.at_cell,B.at_cell]
    apply he
    rw [← B.window c z,hz]
    exact hp

end Bank

end ToralAbC.Nested.Channel
