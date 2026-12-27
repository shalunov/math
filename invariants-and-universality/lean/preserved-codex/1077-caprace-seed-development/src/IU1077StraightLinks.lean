import IU1077StraightTurns
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Ray DihedralGroup

def parity (g : E) : Bool :=
  match δ g with
  | .r _ => false
  | .sr _ => true

@[simp] theorem parity_flip (g i) : parity (flip g i) = !(parity g) := by
  unfold parity flip
  rw [map_mul,a_coords]
  cases δ g <;> rfl

def color : Ray → Bool
  | ab g => parity g
  | ba _ => false
  | bb _ _ => true

variable {d e t r u : Ray}

theorem Adj.color_eq (h : Adj d e) : color e = !(color d) := by
  obtain ⟨_,h⟩ := h
  cases h <;> simp [color]

theorem Adj.ne (h : Adj d e) : d ≠ e := by
  rintro rfl
  have he := h.color_eq
  revert he
  cases color d <;> decide

theorem tri (a₁ : Adj d e) (a₂ : Adj e t) (a₃ : Adj t d) : False := by
  have h := a₃.color_eq
  rw [a₂.color_eq,a₁.color_eq] at h
  revert h
  cases color d <;> decide

theorem pent (a₁ : Adj d e) (a₂ : Adj e t) (a₃ : Adj t r) (a₄ : Adj r u)
    (a₅ : Adj u d) : False := by
  have h := a₅.color_eq
  rw [a₄.color_eq,a₃.color_eq,a₂.color_eq,a₁.color_eq] at h
  revert h
  cases color d <;> decide

theorem from_a {g} (h : Adj (ab g) d) : ∃ i, d = ab (flip g i) := by
  obtain ⟨_,h⟩ := h
  cases h
  exact ⟨_,rfl⟩

theorem from_b {g} (h : Adj (ba g) d) : ∃ i, d = bb i (tag i g) := by
  obtain ⟨_,h⟩ := h
  cases h
  exact ⟨_,rfl⟩

theorem b_meet {g h i j} (he : bb i (tag i g) = bb j (tag j h)) :
    j = i ∧ g⁻¹*h ∈ B i := by
  obtain ⟨rfl,hc⟩ := bb.inj he
  exact ⟨rfl,QuotientGroup.eq.mp (eq_of_heq hc)⟩

theorem b_quad {g h} (a₁ : Adj (ba g) e) (a₂ : Adj (ba h) e)
    (a₃ : Adj (ba h) r) (a₄ : Adj (ba g) r) (hn : ba g ≠ ba h) : e = r := by
  obtain ⟨i,rfl⟩ := from_b a₁
  obtain ⟨j,rfl⟩ := from_b a₄
  obtain ⟨_,hi⟩ := from_b a₂
  obtain ⟨_,hj⟩ := from_b a₃
  have he : g⁻¹*h ≠ 1 := fun k => hn (congrArg ba (inv_mul_eq_one.mp k))
  by_cases hij : i = j
  · rw [hij]
  exact (two_skew (b_meet hi).2 he ((B j).inv_mem (b_meet hj).2)
    (inv_ne_one.mpr he) hij (by rw [mul_inv_cancel,map_one]; exact one_ray)).elim

theorem a_diff (g : E) (i j : Slot) :
    δ (g⁻¹ * flip (flip g i) j) = DihedralGroup.r (offset j-offset i) := by
  rw [flip,flip,mul_assoc,inv_mul_cancel_left,map_mul,a_coords,a_coords,sr_mul_sr]
  rfl

theorem from_c {i c} (h : Adj (bb i c) d) : ∃ g, d = ba g := by
  obtain ⟨_,h⟩ := h
  cases h
  exact ⟨_,rfl⟩

theorem quad (a₁ : Adj d e) (a₂ : Adj e t) (a₃ : Adj t r) (a₄ : Adj r d)
    (hn : d ≠ t) : e = r := by
  cases d with
  | ab g =>
    obtain ⟨i,rfl⟩ := from_a a₁
    obtain ⟨j,rfl⟩ := from_a a₂
    obtain ⟨k,rfl⟩ := from_a a₄.symm
    obtain ⟨l,he⟩ := from_a a₃.symm
    have hk : k ≠ l := by rintro rfl; exact hn (by rw [he,twice])
    have hi : i ≠ j := by rintro rfl; exact hn (by rw [twice])
    have hd := a_diff g i j
    rw [ab.inj he,a_diff] at hd
    have hh := (offsets k l hk).2
    rw [DihedralGroup.r.inj hd,(offsets i j hi).2] at hh
    rw [show i = k from congrArg Prod.fst hh]
  | ba g =>
    obtain ⟨i,rfl⟩ := from_b a₁
    obtain ⟨_,rfl⟩ := from_c a₂
    exact b_quad a₁ a₂.symm a₃ a₄.symm hn
  | bb i c =>
    obtain ⟨_,rfl⟩ := from_c a₁
    obtain ⟨_,rfl⟩ := from_c a₄.symm
    by_contra hne
    exact hn (b_quad a₁.symm a₄ a₃.symm a₂ hne)
end Straight

end
end IU1077.Cap.Development
