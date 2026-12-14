module

public import Exhibit
public import SymFit
public import Translation

/-! Iteration of the spectral lower bound on the subspace incidence graph. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Index
open Module Spectral
variable {F V K E : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [Fintype (GroupOf F V)]
    [Field K] [DecidableEq K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {d m L t b : ℕ}

structure Charts (F K : Type*) [Field F] [Fintype F] [Field K] (D L : ℕ) where
  p : ℕ
  small : p = 2 ∨ p = 3
  prime : CharP F p
  hch : (p:K) ≠ 0
  hcard : (Fintype.card F:K) ≠ 0
  ψ : AddChar F K
  x₀ : F
  hx : ψ x₀ ≠ 1
  many : 4*D ≤ Fintype.card F
  positive : 0 < L
  enough : ∀ t, t < D → (Fintype.card (Fin (2*t+1) → F):ℝ)^2 ≤ Real.exp ((L:ℝ)/36)

namespace Fit
variable (u : Fit F V d K E b)

lemma tiny_displacement (P : Charts F K (d+m) L) (A : Frame F V)
    (ht : t < d+m) (U : Motion (Hnk F t) F V) (hu : Tiny A U)
    {r : ℝ} (hr : ∀ B : Frame F V, B.size = t → r ≤ dim (u.space B)) (M : Hnk F t) :
    loss (u.space A) (act K E (U.move M)).toLinearMap ≤
      12 * Real.sqrt L * (dim (u.space A) - r) := by
  letI := P.prime
  have hn : 2*(2*t+1) ≤ Fintype.card F := by have := P.many; omega
  apply spike_loss P.ψ (u.space A) P.small P.hch P.hcard P.hx hn P.positive (P.enough t ht)
    (asMotion K E U) _ M
  intro z a
  obtain ⟨B,hb,h0,h1⟩ := hu z a
  exact (u.small_move _ h0 h1).trans (sub_le_sub le_rfl (hr B hb))

lemma jump (P : Charts F K (d+m) L) (A : Frame F V)
    (ht : t < d+m) (hs : A.size = t+1) (hd : d ≤ A.size)
    (hn : 2*(d+m) ≤ finrank F V) {r : ℝ}
    (hr : ∀ B : Frame F V, B.size = t → r ≤ dim (u.space B)) :
    (Fintype.card (GroupOf F V) : ℝ) * b ≤
      36 * Real.sqrt L * (dim (u.space A) - r) := by
  obtain ⟨i,hi⟩ := Frame.contains A hd
  obtain ⟨U,W,hu,hw,hc⟩ := exhibit A hs (by omega)
  let X := act K E (U.move (anti F t))
  let Y := act K E (W.move (-anti F t))
  have h := u.large_move hi _ hc
  rw [flipWith,act_trans,act_trans] at h
  have h1 := u.tiny_displacement P A ht U hu hr (anti F t)
  have h2 := u.tiny_displacement P A ht W hw hr (-anti F t)
  have h3 := loss_comp (u.space A) (X.trans Y) X
  have h4 := loss_comp (u.space A) X Y
  apply (h.trans h3).trans
  unfold X Y at *
  linarith

abbrev slope (L : ℕ) : ℝ := 36 * Real.sqrt L

lemma growth (P : Charts F K (d+m) L) (hn : 2*(d+m) ≤ finrank F V)
    (j : ℕ) (hj : j ≤ m) (A : Frame F V) (hs : A.size = d+j) :
    ((Fintype.card (GroupOf F V) : ℝ) * b) * (slope L + j) ≤
      slope L * dim (u.space A) := by
  have hpos : 0 < slope L := by unfold slope; have := P.positive; positivity
  induction j generalizing A with
  | zero =>
    obtain ⟨i,hi⟩ := Frame.contains A (by omega : d ≤ A.size)
    rw [Nat.cast_zero,add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (u.rank_lower hi) hpos.le
  | succ j ih =>
    let w : ℝ := (Fintype.card (GroupOf F V) : ℝ) * b
    let r := (w * (slope L + j)) / slope L
    have he (B : Frame F V) (hB : B.size = d+j) : r ≤ dim (u.space B) := by
      apply (div_le_iff₀ hpos).mpr
      rw [mul_comm (dim _)]
      exact ih (by omega) B hB
    have ht : w ≤ slope L * (dim (u.space A) - r) :=
      u.jump P A (by omega : d+j < d+m) (by omega) (by omega) hn he
    have hv : r * slope L = w * (slope L + j) := div_mul_cancel₀ _ hpos.ne'
    change w * (slope L + _) ≤ _
    rw [Nat.cast_succ]
    linarith

include u in
theorem foreign_bound (P : Charts F K (d+m) L) (hn : 2*(d+m) ≤ finrank F V) :
    (m:ℝ)*b ≤ 36 * Real.sqrt L * ((finrank K E:ℝ) - b) := by
  obtain ⟨A,hA⟩ := Frame.pack (F:=F) (V:=V) (k:=d+m) (by omega)
  have he := u.growth P hn m le_rfl A hA
  have hu := he.trans (mul_le_mul_of_nonneg_left (u.upper A) (by unfold slope;positivity))
  have hc : 0 < (Fintype.card (GroupOf F V):ℝ) := by
    letI : Nonempty (GroupOf F V) := ⟨LinearEquiv.refl F V⟩
    exact_mod_cast Fintype.card_pos (α:=GroupOf F V)
  apply le_of_mul_le_mul_left _ hc
  unfold slope at hu
  linarith

end Fit
end Index
