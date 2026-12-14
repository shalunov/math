module

public import Pencil
public import ColorOrbit
public import Scouting

/-! Hankel characters, signed tests, and displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Spectral
open Finset AddChar
variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [DecidableEq K]
variable {n : ℕ} (ψ : AddChar F K) {x₀ : F}

open CutBridge

def looks (n : ℕ) (z a : F) (i : Fin n → F) := ψ (dot i (spike n z a))

lemma spike_root {p : ℕ} [CharP F p] (z a : F) (i : Fin n → F) :
    looks ψ n z a i ^ p = 1 := char_exp ψ _

lemma good_color_bound {p : ℕ} [CharP F p] (hp : p = 2 ∨ p = 3) (hx : ψ x₀ ≠ 1)
    {i j : Fin n → F} (hij : i ≠ j) {z : F} (hz : z ∈ good i j) :
    4*(Fintype.card F:ℝ) ≤ 3 * ∑ a, color (looks ψ n z a) (ψ x₀) i j := by
  let D := (pencil i j).eval z
  have hd : D ≠ 0 := good_value hij hz
  have he : ∀ a, ψ (a*D) ≠ 1 → looks ψ n z a i ≠ looks ψ n z a j := by
    intro a ha
    rw [looks,looks,ne_eq,char_cancel, test_pencil]
    exact ha
  rcases hp with rfl | rfl
  · apply orbit_two ψ hx _ (fun a => color_nn _ _ _ _) hd
    exact fun a ha => color_two _ _ (char_exp ψ _) hx (spike_root ψ z a) i j (he a ha)
  · apply orbit_three ψ hx _ (fun a => color_nn _ _ _ _) hd
    exact fun a ha => color_three _ _ (char_exp ψ _) hx (spike_root ψ z a) i j (he a ha)

def spike_test (n : ℕ) (θ : F × F × Fin 3) := spike n θ.1 θ.2.1
def spike_leaf (x₀ : F) (θ : F × F × Fin 3) := (ψ x₀)^θ.2.2.val

theorem spike_reliable {p : ℕ} [CharP F p] (hp : p = 2 ∨ p = 3)
    (hx : ψ x₀ ≠ 1) (h : 2*n ≤ Fintype.card F) :
    Reliable (fun θ : F × F × Fin 3 =>
      fibre (fun i => ψ (dot i (spike_test n θ))) (spike_leaf ψ x₀ θ)) := by
  intro i j hij
  have hb := Finset.sum_le_sum (s:=good i j)
    (fun z hz => good_color_bound ψ hp hx hij hz)
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hb
  have hd : (Fintype.card F:ℝ) ≤ 2 * (good i j).card := by
    exact_mod_cast many_good i j h
  have hc : 4*(Fintype.card F:ℝ) * (Fintype.card F:ℝ) ≤
      2 * (3 * ∑ z, ∑ a, color (looks ψ n z a) (ψ x₀) i j) := by
    have hu : (∑ z ∈ good i j, ∑ a, color (looks ψ n z a) (ψ x₀) i j) ≤
        ∑ z, ∑ a, color (looks ψ n z a) (ψ x₀) i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
        Finset.sum_nonneg (fun _ _ => color_nn _ _ _ _)
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (Fintype.card F))]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,Fintype.sum_prod_type,
    spike_test,spike_leaf]
  unfold color looks at hc
  linarith

end Spectral
