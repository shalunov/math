module

public import Minkowski50.Cubic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

open Filter Topology Finset Matrix
namespace Inhomogeneous
noncomputable section
variable {n : ℕ}

def Stable (A : Mat n) : Prop :=
  |A.det| = 1 ∧ ∀ r : ℕ, 1 ≤ r → r < n → ∀ U : Matrix (Fin n) (Fin r) ℝ,
    (∀ i j, ∃ a : ℤ, U i j = a) →
    let G := (A*U)ᵀ * (A*U)
    G.det ≠ 0 → 1 ≤ G.det

/-- Exact matrix form of Shapira–Weiss: the diagonal orbit closure meets stability. -/
def OrbitStability (n : ℕ) : Prop :=
  ∀ A : Mat n, |A.det| = 1 →
  ∃ (B : Mat n) (d : ℕ → Vec n) (U : ℕ → Mat n), Stable B ∧
    (∀ k, (∀ i, 0 < d k i) ∧ (∏ i, d k i) = 1 ∧ ZMat (U k) ∧ |(U k).det| = 1) ∧
    MLim (fun k => diagonal (d k)*A*U k) B

def StableCover (n : ℕ) : Prop :=
  ∀ B : Mat n, Stable B → ∀ b : Vec n,
    (∀ x, ZVec x → (n:ℝ)/4 ≤ ∑ i, (b-B *ᵥ x) i ^ 2) → Cubic B

lemma norm_move (A : Mat n) (hA : |A.det| = 1) (d : Vec n) (U : Mat n)
    (h : (∀ i, 0 < d i) ∧ (∏ i, d i) = 1 ∧ ZMat U ∧ |U.det| = 1) :
    |(diagonal d * A * U).det| = 1 := by
  rw [det_mul, det_mul, det_diagonal, abs_mul, abs_mul, h.2.1, hA, h.2.2.2]
  norm_num

lemma coord_residual (A : Mat n) (ha : |A.det| = 1) (c : Vec n) :
    ∃ z t : Vec n, ZVec z ∧ t ∈ Set.Icc (fun _ => -1/2:Vec n) (fun _ => 1/2:Vec n)
      ∧ c - A *ᵥ z = A *ᵥ t := by
  have hd : A.det ≠ 0 := fun he => by simp [he] at ha
  let a := A⁻¹ *ᵥ c
  let z : Vec n := fun i => round (a i)
  refine ⟨z,a-z,fun i => ⟨round (a i),rfl⟩,?_,?_⟩
  · exact ⟨fun i => by
       change -1/2 ≤ a i - ↑(round (a i))
       simpa [neg_div] using (abs_le.mp (abs_sub_round (a i))).1,
       fun i => (abs_le.mp (abs_sub_round (a i))).2⟩
  · unfold a
    rw [mulVec_sub, mulVec_mulVec, mul_nonsing_inv A (IsUnit.mk0 _ hd), one_mulVec]

lemma limit_contradiction {A : ℕ → Mat n} {B : Mat n} (ha : MLim A B)
    (hdet : ∀ k, |(A k).det| = 1) (hB : Stable B)
    (hc : StableCover n) (c : ℕ → Vec n) : ∃ k, Hit (A k) (c k) := by
  by_contra! hf
  choose z t hz ht he using fun k => coord_residual (A k) (hdet k) (c k)
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_Icc).tendsto_subseq ht
  have ha' : MLim (A ∘ φ) B := fun i j => (ha i j).comp hφ.tendsto_atTop
  have hl : VLim (fun k => A (φ k) *ᵥ t (φ k)) (B *ᵥ v) :=
    ha'.act (x := t ∘ φ) (tendsto_pi_nhds.mp hv)
  have hf' : ∀ k, ¬ Hit (A (φ k)) (A (φ k) *ᵥ t (φ k)) := by
    intro k hk
    rw [← he (φ k)] at hk
    exact hf _ (hit_translate _ _ _ (hz _) hk)
  have hd' : ∀ k, |((A ∘ φ) k).det| = 1 := fun k => hdet _
  have hfar := far_limit ha' hl hd' hf'
  have hcu : Cubic B := by
    apply hc B hB (B *ᵥ v)
    intro x hx
    by_contra! he'
    exact (product_lt_of_sq_lt _ he').not_ge (hfar _ hx)
  obtain ⟨k,hk⟩ := cubic_forces_witness ha' hl hd' hcu
  exact hf' k hk

theorem witness_of_cover (ho : OrbitStability n) (hc : StableCover n)
    (A : Mat n) (ha : |A.det| = 1) (c : Vec n) : Hit A c := by
  obtain ⟨B,d,U,hB,hdu,hlim⟩ := ho A ha
  obtain ⟨k,hk⟩ := limit_contradiction hlim
    (fun k => norm_move _ ha _ _ (hdu k)) hB hc (fun k i => d k i * c i)
  exact row_rescale _ _ _ (fun i => ((hdu k).1 i).ne')
    (hit_move _ _ _ (hdu k).2.2.1 (hdu k).2.2.2 hk)

theorem normalized_to_all (hn : 1 ≤ n)
    (h : ∀ A : Mat n, |A.det| = 1 → ∀ c, Hit A c)
    (A : Mat n) (ha : A.det ≠ 0) (c : Vec n) : Hit A c := by
  let j : Fin n := ⟨0,hn⟩
  let d : Vec n := fun i => if i = j then |A.det|⁻¹ else 1
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    by_cases hi : i=j <;> simp [d,hi,ha]
  have hp : (∏ i, d i) = |A.det|⁻¹ := by simp [d]
  have hA : |(diagonal d * A).det| = 1 := by
    rw [det_mul, det_diagonal, abs_mul, hp, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr ha)]
  exact row_rescale A c d hd (h _ hA _)

/-- Same actual-witness conclusion as the catalogue, restricted to dimension at most 50. -/
theorem product50_of_geometric_inputs (ho : ∀ n, 1 ≤ n → n ≤ 50 → OrbitStability n)
    (hc : ∀ n, 1 ≤ n → n ≤ 50 → StableCover n) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n := by
  intro n hn hn'
  exact normalized_to_all hn (witness_of_cover (ho n hn hn') (hc n hn hn'))

end
end Inhomogeneous
