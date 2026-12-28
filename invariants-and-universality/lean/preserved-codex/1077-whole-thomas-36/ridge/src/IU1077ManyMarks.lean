import IU1077AxisGate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C δ : ℕ}
    (hh : W.FourPoint δ) (line : W.LinearAxis w C)

def budget (w : G) (C δ R : ℕ) :=
  R + (2*(C+4*δ+1+W.d 1 w) + 2*δ + C) + 2*δ

def reach (w : G) (C δ R : ℕ) :=
  (C+4*δ+1+W.d 1 w) + δ + (W.d 1 w+1) * Nat.card (W.ball (W.budget w C δ R))

include hh line

/-- A long projection of two points almost fixed by b provides
distinct marks on the axis inducing the very same conjugate of b. -/
theorem matching_marks {x y p q b : G} {R : ℕ}
    (hp : W.Closest (zpowers w) x p) (hq : W.Closest (zpowers w) y q)
    (hx : W.d x (b*x) ≤ R) (hy : W.d y (b*y) ≤ R)
    (big : W.reach w C δ R < W.d p q) :
    ∃ z ∈ zpowers w, z ≠ 1 ∧ Commute z b := by
  let K := C+4*δ+1+W.d 1 w
  let B := W.ball (W.budget w C δ R)
  let N := Nat.card B
  let l := W.d 1 w+1
  change K+δ+l*N < W.d p q at big
  have gap := W.projection_gap hh (W.power_gate hh line) hp hq (show K+δ < W.d p q by omega)
  have mark (i : Fin (N+1)) : ∃ r ∈ zpowers w, l*i.val ≤ W.d p r ∧
      W.d p r ≤ l*i.val+W.d 1 w ∧ W.d p r + W.d r q ≤ W.d p q + C :=
    W.axis_sample line hp.1 hq.1 ((Nat.mul_le_mul_left l (Nat.le_of_lt_succ i.isLt)).trans
      (show l*N ≤ W.d p q by omega))
  choose r hr ha hb hc using mark
  have strict {i j : Fin (N+1)} (a : i.val < j.val) : W.d p (r i) < W.d p (r j) := by
    have s := Nat.mul_le_mul_left l a
    rw [Nat.mul_succ] at s
    have := ha j
    have := hb i
    unfold l at *
    omega
  have inj : Injective r := by
    intro i j e
    apply Fin.ext
    by_contra a
    rcases lt_or_gt_of_ne a with t|t
    · exact (strict t).ne (congrArg _ e)
    exact (strict t).ne (congrArg _ e.symm)
  have within (i) : (r i)⁻¹*b*r i ∈ B := by
    change (r i)⁻¹*b*r i ∈ W.ball _
    rw [mul_assoc,← W.d_le]
    apply W.displacement hh hx hy
    have t := W.d_triangle x p (r i)
    have s := W.d_triangle (r i) q y
    rw [W.d_symm q y] at s
    have := hc i
    omega
  let f : Fin (N+1) → B := fun i => ⟨_,within i⟩
  have : Finite B := (W.ball_finite _).to_subtype
  have bad : ¬ Injective f := fun h => by
    have t := Nat.card_le_card_of_injective f h
    rw [Nat.card_fin] at t
    exact Nat.not_succ_le_self N t
  unfold Injective at bad
  push Not at bad
  obtain ⟨i,j,e,ne⟩ := bad
  have eq : (r i)⁻¹*b*r i = (r j)⁻¹*b*r j := congrArg Subtype.val e
  refine ⟨r i*(r j)⁻¹,mul_mem (hr _) (inv_mem (hr _)),fun h => ne (inj (mul_inv_eq_one.mp h)),?_⟩
  calc
    r i*(r j)⁻¹*b = r i*((r j)⁻¹*b*r j)*(r j)⁻¹ := by group
    _ = b*(r i*(r j)⁻¹) := by rw [← eq]; group

end
end IU1077.Alphabet
