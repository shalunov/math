import SILabels

/-! The fine rank of a global cell, with the turn removed and with
the physical direction of the corresponding side. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable {n d t L : ℕ} {a b : Fin n} {z z' : Bool} {A : Type} {f : ℕ → A}

def localCell (hd : 0 < d) (x : ℕ) : Fin d := ⟨x % d, Nat.mod_lt _ hd⟩
def stamp (hd : 0 < d) (a : Fin n) (z : Bool) (x : ℕ) :=
  rank a (order z (localCell hd x))

theorem inside_turn (hd : 0 < d) (x i : ℕ) (hi : i < L) :
    (L*x+i) % (d*L) = L*(x%d)+i := by
  have hlt : L*(x%d)+i < d*L := by
    have h := Nat.mul_le_mul_left L (Nat.mod_lt x hd)
    rw [Nat.mul_succ, Nat.mul_comm L d] at h
    omega
  have he : L*x+i = L*(x%d)+i + d*L*(x/d) := by
    calc
      _ = L*(x%d + d*(x/d)) + i := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem cyclic_cells (hd : 0 < d) (hf : Cells 8 t a z f d)
    (x i : ℕ) (hi : i < span 8 (n*d) t) (j : ℕ) (hj : j < span 8 (n*d) t) :
    f ((span 8 (n*d) t*x+i) % (d*span 8 (n*d) t)) = f ((span 8 (n*d) t*x+j) % (d*span 8 (n*d) t)) ↔
      letter 8 (run 8 t (stamp hd a z x).val) i =
      letter 8 (run 8 t (stamp hd a z x).val) j := by
  rw [inside_turn hd x i hi, inside_turn hd x j hj]
  exact hf (localCell hd x) i hi j hj

theorem cell_floor {x u : ℕ} (hL : 0 < L) (he : L*u + x % L = x) : x / L = u := by
  have hh := Nat.div_add_mod x L
  exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_right_cancel (hh.trans he.symm))

theorem sum_local (hd : 0 < d) (hh : a ≠ b ∨ z ≠ z') {x y : ℕ}
    (he : stamp hd a z x = stamp hd b z' y) :
    x % d + y % d + 1 = d := by
  obtain ⟨ha,hc⟩ := rank_inj he
  have hz := hh.resolve_left (not_not.mpr ha)
  have hv := congrArg Fin.val hc
  have hx := Nat.mod_lt x hd
  have hy := Nat.mod_lt y hd
  cases z <;> cases z'
  · exact False.elim (hz rfl)
  · change x % d = d - (y % d + 1) at hv
    omega
  · change d - (x % d + 1) = y % d at hv
    omega
  · exact False.elim (hz rfl)

theorem collision_unique (hd : 0 < d) (hh : a ≠ b ∨ z ≠ z') {x y u v : ℕ}
    (h : stamp hd a z x = stamp hd b z' y)
    (h' : stamp hd a z u = stamp hd b z' v)
    (hx : x ≤ u) (hy : y ≤ v) (ht : x / d = u / d) (ht' : y / d = v / d) :
    x = u ∧ y = v := by
  have hs := sum_local hd hh h
  have hs' := sum_local hd hh h'
  have h1 := Nat.mod_add_div x d
  have h2 := Nat.mod_add_div y d
  rw [ht] at h1
  rw [ht'] at h2
  have h3 := Nat.mod_add_div u d
  have h4 := Nat.mod_add_div v d
  constructor <;> omega
end ToralAbC.Symbolic.DepthTwo
