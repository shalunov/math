module
public import SKQuadrature

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open Matrix
variable {m : ℕ}

variable {β : ℝ} {c : ℝ → ℝ}
def oddN (m : ℕ) := 2*m+1
def frac (m j : ℕ) : ℝ := (j:ℝ) / (oddN m:ℝ)
def meshValues (β : ℝ) (c : ℝ → ℝ) (m j : ℕ) := c (β * frac m j)

theorem odd_pos (m : ℕ) : 0 < (oddN m:ℝ) := by unfold oddN;positivity

theorem shift_positive (hb : 0 < β) (h : HankelPositive β c) (m : ℕ) {s : ℕ} (hs : s ≤ 1) :
    (momentBlock m (meshValues β c m) s).PosSemidef := by
  let t := fun i : Fin (m+1) => β*((i.val:ℝ)+(s:ℝ)/2) / (oddN m:ℝ)
  have ht (i : Fin (m+1)) : t i ∈ Icc 0 (β/2) := by
    have q := odd_pos m
    have g : (i.val:ℝ)*2+s ≤ (oddN m:ℝ) := by
      exact_mod_cast (show i.val*2+s ≤ oddN m by unfold oddN;omega)
    refine ⟨div_nonneg (by positivity) q.le,(div_le_iff₀ q).mpr ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left g hb.le]
  have e (i j : Fin (m+1)) : momentBlock m (meshValues β c m) s i j = c (t i+t j) := by
    simp only [momentBlock,Matrix.of_apply,meshValues,frac,t,Nat.cast_add]
    congr 1;ring
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    rw [conjTranspose_apply,star_trivial,e,e,add_comm]
  intro a
  simpa only [star_trivial,dotProduct,mulVec,Finset.mul_sum,e,hankel,mul_assoc,
    mul_comm (c _) (a _)] using h _ t a ht

def seed (i : Fin (m+1)) : ℝ := 1 / ((i.val:ℝ)+1)
def seedSeq (m j : ℕ) : ℝ := ∑ i : Fin (m+1), seed i ^ j

theorem seed_strict (m s : ℕ) : (momentBlock m (seedSeq m) s).PosDef := by
  let V := vandermonde (seed (m := m))
  have u : IsUnit V := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j h
    simpa [seed,Fin.ext_iff] using h
  have e : momentBlock m (seedSeq m) s =
      star V * diagonal (fun i => seed i ^ s) * star (star V) := by
    ext i j
    rw [star_star,Matrix.mul_apply,momentBlock,of_apply,seedSeq]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,star_trivial]
    change seed k ^ (i.val+j.val+s) = seed k ^ i.val * seed k ^ s * seed k ^ j.val
    rw [pow_add,pow_add];ring
  rw [e,Matrix.IsUnit.posDef_star_right_conjugate_iff u.star]
  exact PosDef.diagonal fun i => pow_pos (show 0 < seed i by unfold seed;positivity) _

-- REPORTS
end SK
end
end
#check SK.odd_pos
#print axioms SK.odd_pos
#check SK.shift_positive
#print axioms SK.shift_positive
#check SK.seed_strict
#print axioms SK.seed_strict
