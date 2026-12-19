module
public import Along10
public import Mathlib.LinearAlgebra.FreeModule.PID
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path
variable {a : ℝ} {n d : ℕ} [Tame]

def linear (b : Row n) (z : Fin n → H a) := ∑ j, (b j : H a) * z j
def power (b : Row n) (z : Fin n → H a) := ∏ j, z j ^ b j

theorem power_nz (b : Row n) {z : Fin n → H a} (h : ∀ i, z i ≠ 0) :
    power b z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (h j)

theorem mon_power (z : Fin n → H a) (i : ExpIndex n) : mon z i = power (asRow i) z := by
  simp [mon,power,asRow]

theorem dlinear (b : Row n) (z : Fin n → H a) :
    ordinary a (linear b z) = ∑ j, b j • ordinary a (z j) := by
  simp only [linear,← zsmul_eq_mul,map_sum,map_zsmul]

theorem dprod {ι : Type} (s : Finset ι) (y v : ι → H a)
    (h : ∀ i, ordinary a (y i) = y i * v i) :
    ordinary a (∏ j ∈ s, y j) = (∏ j ∈ s, y j) * ∑ j ∈ s, v j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Derivation.leibniz,ih,h]
    simp only [smul_eq_mul]; ring

theorem dpower {y w : Fin n → H a} (hy : ∀ i, y i ≠ 0)
    (hd : ∀ i, ordinary a (y i) = y i * ordinary a (w i)) (b : Row n) :
    ordinary a (power b y) = power b y * ordinary a (linear b w) := by
  rw [dlinear]
  apply dprod
  intro i
  rw [Derivation.leibniz_zpow,hd,smul_eq_mul,zsmul_eq_mul,zsmul_eq_mul,zpow_sub₀ (hy i),zpow_one]
  field_simp [hy i]

theorem same_dlog {y z v : H a} (hy : ordinary a y = y * v)
    (hz : ordinary a z = z * v) : ordinary a (y / z) = 0 := by
  rw [Derivation.leibniz_div,hy,hz]
  simp only [smul_eq_mul]; ring

theorem power_constant {y w : Fin n → H a} (hy : ∀ i, y i ≠ 0)
    (hd : ∀ i, ordinary a (y i) = y i * ordinary a (w i)) (b : Row n) :
    ordinary a (linear b w) = 0 ↔ ∃ c : ℂ, power b y = algebraMap ℂ (H a) c := by
  rw [← constants_exact,dpower hy hd,mul_eq_zero]
  simp [power_nz b hy]

def Independent (w : Fin n → H a) :=
  ∀ b : Row n, ordinary a (linear b w) = 0 → b = 0

/-- Only the single-derivation Ax bound for these concrete right germs. -/
def AxAt (a : ℝ) :=
  ∀ (d : ℕ) (w y : Fin d → H a),
    (∀ i, y i ≠ 0) → (∀ i, ordinary a (y i) = y i * ordinary a (w i)) →
    Independent w → (∃ i, ordinary a (w i) ≠ 0) →
    ∃ t : Fin (d+1) → Coord d, AlgebraicIndependent ℂ (fun i => Sum.elim w y (t i))

theorem ax_specialize (ax : DifferentialAx) (a : ℝ) : AxAt a := by
  rintro d w y hy hd hi ⟨i,hn⟩
  exact ax_germ ax (H a) (ordinary a) constants_exact w y hy hd hi i hn

/-- A basis of the image lattice. Its lifts are integral rows, so no
choice of roots or extension of the actual germ field is needed. -/
theorem image_rows (w : Fin n → H a) :
    ∃ d, ∃ b : Fin d → Row n, Independent (fun i => linear (b i) w) ∧
      ∀ z : Row n, ∃ v : Row d, ordinary a (linear z w) =
        ordinary a (linear v (fun i => linear (b i) w)) := by
  classical
  let g := fun i => ordinary a (w i)
  let N := Submodule.span ℤ (range g)
  let : Module.Finite ℤ N := Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_range g))
  let B := Module.finBasis ℤ N
  have h (x : N) : ∃ z : Row n, ordinary a (linear z w) = x.val := by
    obtain ⟨z,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp x.property
    exact ⟨z,(dlinear z w).trans e⟩
  choose b hb using fun i => h (B i)
  have eq (v : Row (Module.finrank ℤ N)) :
      ordinary a (linear v (fun i => linear (b i) w)) = (∑ i, v i • B i : N).val := by
    rw [dlinear]
    simp_rw [hb]
    exact (map_sum N.subtype (fun i => v i • B i) Finset.univ).symm.trans rfl
  refine ⟨_,b,?_,?_⟩
  · intro v hv
    rw [eq] at hv
    exact funext (Fintype.linearIndependent_iff.mp B.linearIndependent v (Subtype.ext hv))
  intro z
  let x : N := ⟨ordinary a (linear z w),by
    rw [dlinear]
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z,rfl⟩⟩
  refine ⟨fun i => B.repr x i,?_⟩
  rw [eq,B.sum_repr]
end EAC.ResultI.Count.HP.Path
end
