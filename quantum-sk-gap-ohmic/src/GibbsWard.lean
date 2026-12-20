module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Piecewise

/-! The finite atomic measure with repeated frequencies coalesced by addition. -/
@[expose] public section
noncomputable section

open MeasureTheory Finset
namespace WardSpectral
variable {α : Type} [Fintype α] (w ω : α → ℝ)

def atoms : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (ω i)

theorem atoms_apply (hw : ∀ i, 0 ≤ w i) (s : Set ℝ) (hs : MeasurableSet s) :
    atoms w ω s = ENNReal.ofReal (∑ i, w i * s.indicator (fun _ => (1 : ℝ)) (ω i)) := by
  classical
  rw [atoms, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro i _
    by_cases h : ω i ∈ s <;> simp [Measure.smul_apply, Measure.dirac_apply' _ hs, h]
  · intro i _
    by_cases h : ω i ∈ s <;> simp [h, hw]

theorem atoms_probability (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    IsProbabilityMeasure (atoms w ω) := by
  constructor
  rw [atoms_apply w ω hw _ MeasurableSet.univ]
  simp [hn]

theorem atoms_integral (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
    ∫ x, f x ∂atoms w ω = ∑ i, w i * f (ω i) := by
  rw [atoms, integral_finsetSum_measure]
  · apply sum_congr rfl
    intro i _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

def band (L H : ℝ) := {x : ℝ | L < |x| ∧ |x| < H}

theorem atoms_band (hw : ∀ i, 0 ≤ w i) (L H : ℝ) :
    (atoms w ω).real (band L H) =
      ∑ i ∈ univ.filter (fun i => L < |ω i| ∧ |ω i| < H), w i := by
  have h : MeasurableSet (band L H) :=
    (measurableSet_lt measurable_const (continuous_abs.measurable)).inter
      (measurableSet_lt (continuous_abs.measurable) measurable_const)
  rw [Measure.real, atoms_apply w ω hw _ h, ENNReal.toReal_ofReal]
  · rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : L < |ω i| ∧ |ω i| < H <;> simp [Set.indicator, band, hi]
  · apply sum_nonneg
    intro i _
    by_cases hi : ω i ∈ band L H <;> simp [hi, hw]

end WardSpectral
end
end

/-! Complex Hermitian spectral calculus. No simplicity assumption on the spectrum. -/
@[expose] public section
noncomputable section
open Matrix Unitary
namespace WardSpectral

abbrev Mat (ι : Type) := Matrix ι ι ℂ
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Columns of U are an orthonormal eigenbasis in the original coordinates. -/
structure Frame (H : Mat ι) where
  U : unitary (Mat ι)
  E : ι → ℝ
  spec : H = conjStarAlgAut ℂ _ U (diagonal fun a => (E a : ℂ))

variable {H : Mat ι}
def canonical (h : H.IsHermitian) : Frame H where
  U := h.eigenvectorUnitary
  E := h.eigenvalues
  spec := h.spectral_theorem

namespace Frame
variable (D : Frame H)

def change := conjStarAlgAut ℂ (Mat ι) D.U
def fc (f : ℝ → ℂ) := D.change (diagonal fun i => f (D.E i))
def entry (Z : Mat ι) := D.change.symm Z

theorem coefficient (Z : Mat ι) (b a : ι) :
    D.entry Z b a =
      ∑ j, star ((D.U : Mat ι) j b) * (Z *ᵥ (fun k => (D.U : Mat ι) k a)) j := by
  change ((star (D.U : Mat ι)) * Z * (D.U : Mat ι)) b a = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

theorem tr_change (A : Mat ι) : trace (D.change A) = trace A := by
  rw [change, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

theorem tr_fc (f : ℝ → ℂ) : trace (D.fc f) = ∑ i, f (D.E i) := by
  rw [fc, tr_change, trace_diagonal]

theorem star_fc (f : ℝ → ℂ) : star (D.fc f) = D.fc (fun x => star (f x)) := by
  unfold fc
  rw [← map_star]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, Ne.symm]

theorem eigen (i : ι) : H *ᵥ (fun j => (D.U : Mat ι) j i) =
    (D.E i : ℂ) • (fun j => (D.U : Mat ι) j i) := by
  have e : H * (D.U : Mat ι) = (D.U : Mat ι) * diagonal (fun a => (D.E a : ℂ)) := by
    conv_lhs => lhs; exact D.spec
    rw [conjStarAlgAut_apply, Matrix.mul_assoc _ (star D.U : Mat ι),
      coe_star_mul_self, mul_one]
  funext j
  change (H * (D.U : Mat ι)) j i = _
  rw [e, mul_diagonal, mul_comm]
  rfl

/-- Intertwining works entry by entry, including the whole block at equal energies. -/
theorem fc_unique (B : Frame H) (f : ℝ → ℂ) : D.fc f = B.fc f := by
  let V := (star D.U : Mat ι) * (B.U : Mat ι)
  have move (g : ℝ → ℂ) (A : Mat ι) :
      D.fc g = A ↔ diagonal (fun i => g (D.E i)) * V =
        (star D.U : Mat ι) * A * (B.U : Mat ι) := by
    have left : (star D.U : Mat ι) * D.fc g * (B.U : Mat ι) =
        diagonal (fun i => g (D.E i)) * V := by
      unfold fc change V
      rw [conjStarAlgAut_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        coe_star_mul_self, one_mul, Matrix.mul_assoc]
    rw [← left]
    constructor
    · exact fun h => congrArg (fun X => (star D.U : Mat ι) * X * (B.U : Mat ι)) h
    intro h
    have undo (X : Mat ι) : (D.U : Mat ι) * ((star D.U : Mat ι) * X * (B.U : Mat ι)) *
        (star B.U : Mat ι) = X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_star_self_of_mem D.U.property, one_mul,
        Matrix.mul_assoc, mul_star_self_of_mem B.U.property, mul_one]
    exact (undo _).symm.trans ((congrArg (fun X => (D.U : Mat ι) * X * (star B.U : Mat ι)) h).trans (undo _))
  have right (g : ℝ → ℂ) : (star D.U : Mat ι) * B.fc g * (B.U : Mat ι) =
      V * diagonal (fun i => g (B.E i)) := by
    unfold V fc change
    rw [conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.mul_assoc _ (star B.U : Mat ι),
      coe_star_mul_self, mul_one, ← Matrix.mul_assoc]
  have eq : D.fc (fun x => x) = B.fc (fun x => x) := D.spec.symm.trans B.spec
  rw [move, right] at eq ⊢
  ext i j
  have hij := congrArg (fun X : Mat ι => X i j) eq
  simp only [diagonal_mul, mul_diagonal] at hij ⊢
  by_cases hz : V i j = 0
  · simp [hz]
  rw [mul_comm (V i j)] at hij
  have e : D.E i = B.E j := Complex.ofReal_injective (mul_right_cancel₀ hz hij)
  rw [e, mul_comm]

def phase (t x : ℝ) := Complex.exp ((-Complex.I * t) * x)

/-- The matrix exponential, in the original coordinates, with the negative time sign. -/
theorem evolution (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) = D.fc (phase t) := by
  let z := -Complex.I * (t : ℂ)
  let v := fun a => (D.E a : ℂ)
  have e : z • H = D.change (diagonal (z • v)) := by
    rw [diagonal_smul, map_smul]
    exact congrArg (z • ·) D.spec
  change NormedSpace.exp (z • H) = _
  rw [e]
  have conj (A : Mat ι) : NormedSpace.exp (D.change A) = D.change (NormedSpace.exp A) :=
    Matrix.exp_units_conj (Unitary.toUnits D.U) A
  rw [conj, Matrix.exp_diagonal]
  unfold fc
  congr 2
  funext i
  rw [Pi.coe_exp, phase, Complex.exp_eq_exp_ℂ]
  rfl

end Frame
end WardSpectral
end
end

/-! Spectral blocks and invariance of two-energy tests under arbitrary frame changes. -/
@[expose] public section
noncomputable section
open Matrix Finset Unitary
open scoped Classical
namespace WardSpectral

def ind (J : Set ℝ) (x : ℝ) : ℂ := if x ∈ J then 1 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Mat ι}
namespace Frame
variable (D : Frame H)

def proj (J : Set ℝ) := D.fc (ind J)

theorem proj_self (J : Set ℝ) : star (D.proj J) = D.proj J := by
  rw [proj, star_fc]
  congr 1
  funext x
  by_cases h : x ∈ J <;> simp [ind, h]

theorem proj_square (J : Set ℝ) : D.proj J * D.proj J = D.proj J := by
  unfold proj fc
  rw [← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  by_cases h : D.E i ∈ J <;> simp [ind, h]

theorem rank_proj (J : Set ℝ) :
    (D.proj J).rank = (univ.filter fun a => D.E a ∈ J).card := by
  unfold proj fc change
  rw [conjStarAlgAut_apply, ← coe_star]
  simp [-isUnit_iff_ne_zero, -coe_star, rank_diagonal, ind, Fintype.card_subtype]

theorem trace_proj (J : Set ℝ) : trace (D.proj J) = ((D.proj J).rank : ℂ) := by
  rw [rank_proj, proj, tr_fc]
  simp [ind]

/-- Test both energies, in the order initial a and final b. -/
def pair (Z : Mat ι) (F : ℝ → ℝ → ℂ) :=
  ∑ a, ∑ b, (↑(‖D.entry Z b a‖ ^ 2) : ℂ) * F (D.E a) (D.E b)

theorem pair_trace (Z : Mat ι) (hz : star Z = Z) (p q : ℝ → ℂ) :
    D.pair Z (fun x y => p x * q y) = trace (D.fc p * Z * D.fc q * Z) := by
  let A := D.entry Z
  have hs : star A = A := by unfold A entry; rw [← map_star, hz]
  have hA : D.change A = Z := D.change.apply_symm_apply Z
  have e : D.fc p * Z * D.fc q * Z =
      D.change (diagonal (fun i => p (D.E i)) * A * diagonal (fun i => q (D.E i)) * A) := by
    simp only [map_mul, hA, fc]
  rw [e, tr_change, pair, trace]
  apply sum_congr rfl
  intro a _
  rw [diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro b _
  have hab : A a b = star (A b a) := by
    exact congrArg (fun M : Mat ι => M a b) hs.symm
  rw [mul_diagonal, diagonal_mul, hab, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]
  change star (A b a) * A b a * _ = _
  ring

/-- Split in the first energy only. Each summand is the trace of two spectral
functions of H separated by Z. The common list contains distinct energies. -/
theorem split_pair (Z : Mat ι) (hz : star Z = Z) (F : ℝ → ℝ → ℂ)
    (s : Finset ℝ) (h : ∀ i, D.E i ∈ s) :
    D.pair Z F = ∑ x ∈ s, trace (D.proj {x} * Z * D.fc (F x) * Z) := by
  simp_rw [proj, ← D.pair_trace Z hz, pair]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single_of_mem (D.E a) (h a)]
  · simp [ind]
  · intro x _ hx
    simp [ind, Ne.symm hx]

theorem pair_unique (B : Frame H) (Z : Mat ι) (hz : star Z = Z) (F : ℝ → ℝ → ℂ) :
    D.pair Z F = B.pair Z F := by
  let s := univ.image D.E ∪ univ.image B.E
  rw [D.split_pair Z hz F s (by intro a; exact mem_union_left _ (mem_image_of_mem _ (mem_univ a))),
      B.split_pair Z hz F s (by intro a; exact mem_union_right _ (mem_image_of_mem _ (mem_univ a)))]
  simp_rw [proj, D.fc_unique B]

/-- Restriction applies only to the first energy. -/
theorem site_phase (J : Set ℝ) (Z : Mat ι) (hz : star Z = Z) (t : ℝ) :
    trace (D.proj J * Z * star (D.fc (phase t)) * Z * D.fc (phase t)) =
      D.pair Z (fun x y => ind J x * Complex.exp (↑(t * (y - x)) * Complex.I)) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    proj, star_fc]
  have h : D.fc (phase t) * D.fc (ind J) = D.fc (fun x => phase t x * ind J x) := by
    unfold fc
    rw [← map_mul, diagonal_mul_diagonal]
  rw [h, ← D.pair_trace Z hz]
  congr 1
  funext x y
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
    Complex.ofReal_mul, Complex.ofReal_sub]
  rw [mul_right_comm, ← Complex.exp_add, mul_comm _ (ind J x)]
  congr 2
  ring

end Frame
end WardSpectral
end
end

/-! Pauli operators, the force on a site, and two commutators. -/
@[expose] public section
noncomputable section
open Matrix Finset WardSpectral
namespace Micro
abbrev Cube (n : ℕ) := Fin n → Bool
variable {n : ℕ} (i : Fin n)

def flip (x : Cube n) : Cube n := fun j => if j = i then !(x j) else x j
@[simp] theorem twice (x : Cube n) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem flips (j : Fin n) (x : Cube n) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

def sign (x : Cube n) : ℂ := if x i then -1 else 1
@[simp] theorem sign_sq (x : Cube n) : sign i x * sign i x = 1 := by
  unfold sign; split <;> simp
@[simp] theorem sign_flip (x : Cube n) : sign i (flip i x) = -sign i x := by
  cases h : x i <;> simp [sign, flip, h]

def X : Mat (Cube n) := Matrix.of fun x y => if flip i x = y then 1 else 0
def Z := diagonal (sign i)
def Y := (-Complex.I) • (Z i * X i)
def K (n : ℕ) := ∑ i : Fin n, X i
def D (d : Cube n → ℝ) : Mat (Cube n) := diagonal fun x => (d x : ℂ)
def ham (d : Cube n → ℝ) (Γ : ℝ) := D d - (Γ : ℂ) • K n

theorem X_left (A : Mat (Cube n)) (x y) : (X i * A) x y = A (flip i x) y := by
  simp [Matrix.mul_apply, X]
theorem X_right (A : Mat (Cube n)) (x y) : (A * X i) x y = A x (flip i y) := by
  have h (z : Cube n) : flip i z = y ↔ z = flip i y :=
    ⟨fun e => by rw [← e, twice], fun e => by rw [e, twice]⟩
  simp [Matrix.mul_apply, X, h]
theorem X_star : star (X i) = X i := by
  ext x y
  rw [Matrix.star_apply]
  have h : flip i y = x ↔ flip i x = y :=
    ⟨fun e => by rw [← e, twice], fun e => by rw [← e, twice]⟩
  simp [X, h]
theorem X_sq : X i * X i = 1 := by
  ext x y; rw [X_left]; simp [X, Matrix.one_apply]
theorem X_comm (j : Fin n) : X i * X j = X j * X i := by
  ext x y; rw [X_left, X_left]; simp [X, flips i j]
theorem Z_star : star (Z i) = Z i := by
  ext x y
  rw [Matrix.star_apply]
  by_cases h : x = y
  · subst y; cases e : x i <;> simp [Z, sign, e]
  · simp [Z, h, Ne.symm h]
theorem Z_sq : Z i * Z i = 1 := by
  simp [Z, diagonal_mul_diagonal]
theorem anti : X i * Z i = -(Z i * X i) := by
  ext x y
  rw [Z, mul_diagonal, Matrix.neg_apply, diagonal_mul]
  by_cases h : flip i x = y
  · subst y; simp [X]
  · simp [X,h]
theorem different (j : Fin n) (h : j ≠ i) : X j * Z i = Z i * X j := by
  ext x y
  rw [Z, mul_diagonal, diagonal_mul]
  by_cases e : flip j x = y
  · subst y; simp [X, sign, flip, Ne.symm h]
  · simp [X,e]
theorem Y_star : star (Y i) = Y i := by
  rw [Y, star_smul, star_mul, X_star, Z_star, anti, Complex.star_def]
  simp
theorem Y_sq : Y i * Y i = 1 := by
  rw [Y, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Z i) (X i) (Z i), anti, mul_neg,
    ← Matrix.mul_assoc, Z_sq, one_mul, neg_mul, X_sq]
  simp

variable (d : Cube n → ℝ) (Γ : ℝ)
theorem hermitian : (ham d Γ).IsHermitian := by
  change star (ham d Γ) = _
  have hd : star (D d) = D d := by
    ext x y
    rw [Matrix.star_apply]
    by_cases e : x = y <;> simp [D, e, Ne.symm]
  rw [ham, star_sub, star_smul, hd, K, star_sum]
  simp only [X_star, Complex.star_def, Complex.conj_ofReal]

def field (x : Cube n) : ℂ := sign i x * ((d x : ℂ) - d (flip i x)) / 2
def B := diagonal (field i d)
theorem other_spins (x : Cube n) : field i d (flip i x) = field i d x := by
  simp only [field, sign_flip, twice]; ring
theorem BX : B i d * X i = X i * B i d := by
  ext x y
  rw [B, diagonal_mul, mul_diagonal]
  by_cases e : flip i x = y
  · subst y; simp [X, other_spins]
  · simp [X,e]
theorem diag_comm (u v : Cube n → ℂ) : diagonal u * diagonal v = diagonal v * diagonal u := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext x; exact mul_comm _ _
theorem force : D d - X i * D d * X i = (2 : ℂ) • (Z i * B i d) := by
  ext x y
  rw [Matrix.sub_apply, X_right, X_left, Matrix.smul_apply, smul_eq_mul, Z, diagonal_mul]
  by_cases h : x = y
  · subst y
    simp only [D, B, diagonal_apply_eq, field]
    have hs := sign_sq i x
    rw [← mul_div_assoc, ← mul_assoc, hs, one_mul]
    ring
  · have hn : flip i x ≠ flip i y := fun e => h (by simpa using congrArg (flip i) e)
    simp [D, B, h, hn]

def bracket {α : Type} [Fintype α] (H A : Mat α) := H * A - A * H
theorem bracket_prod {α : Type} [Fintype α] (H A C : Mat α) :
    bracket H (A*C) = bracket H A * C + A * bracket H C := by
  unfold bracket; noncomm_ring

theorem first : bracket (ham d Γ) (Z i) = (2 * (Γ : ℂ)) • (Z i * X i) := by
  have hK : K n * Z i - Z i * K n = -((2:ℂ) • (Z i * X i)) := by
    rw [K, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib, sum_eq_single i]
    · rw [anti, two_smul]; abel
    · intro j _ e; rw [different i j e, sub_self]
    · simp
  have hd : D d * Z i = Z i * D d := diag_comm _ _
  unfold bracket ham
  rw [sub_mul, mul_sub, hd, smul_mul_assoc, mul_smul_comm,
    sub_sub_sub_cancel_left, ← smul_sub, ← neg_sub, hK, neg_neg, smul_smul, mul_comm (Γ : ℂ)]

theorem ward_op : bracket (ham d Γ) (Z i) = (2 * (Γ : ℂ) * Complex.I) • Y i := by
  rw [first, Y, smul_smul, mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]

theorem first_moment_op : Z i * bracket (ham d Γ) (Z i) = (2 * (Γ : ℂ)) • X i := by
  rw [first, mul_smul_comm, ← Matrix.mul_assoc, Z_sq, one_mul]

def accel := (Γ : ℂ) • Z i + B i d * X i
theorem second : bracket (ham d Γ) (bracket (ham d Γ) (Z i)) =
    (4 * (Γ : ℂ)) • accel i d Γ := by
  have hK : K n * X i = X i * K n := by
    rw [K, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun j _ => X_comm j i
  have hx : bracket (ham d Γ) (X i) = (2:ℂ) • (Z i * B i d * X i) := by
    unfold bracket ham
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hK, sub_sub_sub_cancel_right,
      ← smul_mul_assoc, ← force, sub_mul, Matrix.mul_assoc (X i * D d), X_sq, mul_one]
  rw [first]
  have hs (A : Mat (Cube n)) (z : ℂ) : bracket (ham d Γ) (z • A) =
      z • bracket (ham d Γ) A := by rw [bracket, bracket, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hs, bracket_prod, first, hx, smul_mul_assoc, Matrix.mul_assoc, X_sq, mul_one,
    mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Z_sq, one_mul, accel, smul_add,
    smul_smul, smul_smul, smul_add, smul_smul]
  congr 2 <;> ring

theorem accel_sq : accel i d Γ * accel i d Γ =
    ((Γ : ℂ)^2) • (1 : Mat (Cube n)) + B i d * B i d := by
  have hz : B i d * Z i = Z i * B i d := diag_comm _ _
  have h1 : B i d * X i * Z i = -(Z i * (B i d * X i)) := by
    rw [Matrix.mul_assoc, anti, mul_neg, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]
  have h2 : B i d * X i * (B i d * X i) = B i d * B i d := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (B i d) (X i), ← BX, ← Matrix.mul_assoc,
      Matrix.mul_assoc (B i d * B i d), X_sq, mul_one]
  unfold accel
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Z_sq,
    smul_mul_assoc, mul_smul_comm, h1, h2, smul_neg, sq]
  abel

theorem accel_star : star (accel i d Γ) = accel i d Γ := by
  have hb : star (B i d) = B i d := by
    ext x y
    rw [Matrix.star_apply]
    by_cases e : x = y
    · subst y; cases h : x i <;> simp [B, field, sign, h]
    · simp [B, e, Ne.symm e]
  rw [accel, star_add, star_smul, star_mul, hb, Z_star, X_star, BX, Complex.star_def,
    Complex.conj_ofReal]

end Micro
end
end

/-! Finite normalized density matrices and signed transition probabilities. -/
@[expose] public section
noncomputable section
open Matrix Finset WardSpectral MeasureTheory
namespace Micro
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Mat ι}
    (F : Frame H) (β : ℝ)

def partition := ∑ a, Real.exp (-β * F.E a)
def pop (a : ι) := Real.exp (-β * F.E a) / partition F β
def density (p : ι → ℝ) := F.change (diagonal fun a => (p a : ℂ))
def gibbs := density F (pop F β)
def expect (p : ι → ℝ) (A : Mat ι) := trace (density F p * A)
def gap (k : ι × ι) := F.E k.2 - F.E k.1
def wt (p : ι → ℝ) (A : Mat ι) (k : ι × ι) :=
  p k.1 * ‖F.entry A k.2 k.1‖ ^ 2
def law (p : ι → ℝ) (A : Mat ι) (g : ℝ → ℝ) :=
  atoms (wt F p A) (fun k => g (gap F k))
def energyExp (H : Mat ι) (z : ℂ) := NormedSpace.exp (z • H)
def corr (A : Mat ι) (z : ℂ) :=
  trace (gibbs F β * energyExp H z * A * energyExp H (-z) * A)

theorem exp_diag (z : ℂ) :
    energyExp H z = F.fc (fun x => Complex.exp (z * x)) := by
  let v := fun a => (F.E a : ℂ)
  have e : z • H = F.change (diagonal (z • v)) := by
    rw [diagonal_smul, map_smul]
    exact congrArg (z • ·) F.spec
  rw [energyExp, e]
  have h (A : Mat ι) : NormedSpace.exp (F.change A) = F.change (NormedSpace.exp A) :=
    Matrix.exp_units_conj (Unitary.toUnits F.U) A
  rw [h, Matrix.exp_diagonal]
  unfold Frame.fc
  congr 2
  funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rfl

theorem Z_trace : trace (energyExp H (-(β : ℂ))) = (partition F β : ℂ) := by
  rw [exp_diag F, Frame.tr_fc, partition, Complex.ofReal_sum]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]

theorem gibbs_formula :
    gibbs F β = (trace (energyExp H (-(β : ℂ))))⁻¹ • energyExp H (-(β : ℂ)) := by
  rw [Z_trace F, exp_diag F, gibbs, density, Frame.fc, ← map_smul, ← diagonal_smul]
  congr 2
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, pop, Complex.ofReal_inv, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_neg, div_eq_mul_inv, mul_comm]

theorem density_trace (p : ι → ℝ) : trace (density F p) = ↑(∑ a, p a) := by
  rw [density, F.tr_change, trace_diagonal, Complex.ofReal_sum]

theorem expect_one (p : ι → ℝ) (h : ∑ i, p i = 1) : expect F p 1 = 1 := by
  rw [expect, mul_one, density_trace, h, Complex.ofReal_one]

theorem expect_diag (p : ι → ℝ) (A : Mat ι) :
    expect F p A = ∑ a, (p a : ℂ) * F.entry A a a := by
  have h : density F p * A = F.change (diagonal (fun a => (p a : ℂ)) * F.entry A) := by
    rw [map_mul, Frame.entry, F.change.apply_symm_apply, density]
  rw [expect, h, F.tr_change, trace]
  simp only [diag_apply, diagonal_mul]

theorem expect_product (p : ι → ℝ) (A B : Mat ι) :
    expect F p (star A * B) = ∑ a, ∑ b, (p a : ℂ) *
      (star (F.entry A b a) * F.entry B b a) := by
  rw [expect_diag]
  apply sum_congr rfl
  intro a _
  simp only [Frame.entry, map_mul, map_star, Matrix.mul_apply, Matrix.star_apply, mul_sum]

theorem expect_square (p : ι → ℝ) (A : Mat ι) :
    expect F p (star A * A) = ↑(∑ k, wt F p A k) := by
  rw [expect_product, Fintype.sum_prod_type, Complex.ofReal_sum]
  simp only [Complex.ofReal_sum, wt, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem wt_nonneg {p : ι → ℝ} (hp : ∀ a, 0 ≤ p a) (A : Mat ι) (k : ι × ι) :
    0 ≤ wt F p A k := mul_nonneg (hp _) (sq_nonneg _)

theorem wt_total (p : ι → ℝ) (hp : ∑ i, p i = 1) (A : Mat ι)
    (ha : star A = A) (hu : A*A = 1) : ∑ k, wt F p A k = 1 := by
  apply Complex.ofReal_injective
  rw [← expect_square, ha, hu, expect_one F p hp, Complex.ofReal_one]

theorem test {p : ι → ℝ} (hp : ∀ a, 0 ≤ p a) (A : Mat ι) (g f : ℝ → ℝ) :
    ∫ x, f x ∂law F p A g = ∑ k, wt F p A k * f (g (gap F k)) :=
  atoms_integral _ _ (wt_nonneg F hp A) f

theorem ctest {p : ι → ℝ} (hp : ∀ a, 0 ≤ p a) (A : Mat ι) (g : ℝ → ℝ) (f : ℝ → ℂ) :
    ∫ x, f x ∂law F p A g = ∑ k, (wt F p A k : ℂ) * f (g (gap F k)) := by
  rw [law, atoms, integral_finsetSum_measure]
  · apply sum_congr rfl
    intro k _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (wt_nonneg F hp A k),
      Complex.real_smul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem expansion (A : Mat ι) (ha : star A = A) (z : ℂ) :
    corr F β A z = ∑ k, (wt F (pop F β) A k : ℂ) * Complex.exp (-z * gap F k) := by
  let q := fun x : ℝ => (↑(Real.exp (-β * x) / partition F β) : ℂ)
  have e : gibbs F β = F.fc q := rfl
  rw [corr, e, exp_diag F, exp_diag F]
  have hm : F.fc q * F.fc (fun x => Complex.exp (z * x)) =
      F.fc (fun x => q x * Complex.exp (z * x)) := by
    unfold Frame.fc
    rw [← map_mul, diagonal_mul_diagonal]
  rw [hm, ← F.pair_trace A ha, Frame.pair, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [wt, gap, Complex.ofReal_sub, Complex.ofReal_mul]
  change _ = (q (F.E a) * _) * _
  rw [mul_assoc (q _) (Complex.exp _) _, ← Complex.exp_add,
    show z * (F.E a : ℂ) + -z * F.E b = -z * ((F.E b : ℂ) - F.E a) by ring]
  ring

variable [Nonempty ι]
theorem partition_pos : 0 < partition F β := by
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
theorem pop_pos (a : ι) : 0 < pop F β a := div_pos (Real.exp_pos _) (partition_pos F β)
theorem pop_nn (a : ι) : 0 ≤ pop F β a := (pop_pos F β a).le
theorem pop_sum : ∑ a, pop F β a = 1 := by
  unfold pop
  rw [← Finset.sum_div]
  exact div_self (partition_pos F β).ne'
theorem normalized : trace (gibbs F β) = 1 := by
  rw [gibbs, density_trace, pop_sum, Complex.ofReal_one]
theorem positive (A : Mat ι) :
    0 ≤ (trace (gibbs F β * (star A * A))).re := by
  change 0 ≤ (expect F (pop F β) _).re
  rw [expect_square, Complex.ofReal_re]
  exact sum_nonneg (fun k _ => wt_nonneg F (pop_nn F β) A k)
theorem probability (A : Mat ι) (ha : star A = A) (hu : A*A = 1) (g : ℝ → ℝ) :
    IsProbabilityMeasure (law F (pop F β) A g) :=
  atoms_probability _ _ (wt_nonneg F (pop_nn F β) A) (wt_total F _ (pop_sum F β) A ha hu)


theorem gibbs_factorization : ∃ R : Mat ι, gibbs F β = star R * R := by
  let q := fun i => (↑(Real.sqrt (pop F β i)) : ℂ)
  refine ⟨F.change (diagonal q), ?_⟩
  have hq : star (diagonal q) = diagonal q := by
    ext a b
    by_cases h : a = b
    · subst b; simp [Matrix.star_apply, q]
    · simp [Matrix.star_apply, h, Ne.symm h]
  rw [← map_star, hq, ← map_mul, diagonal_mul_diagonal, gibbs, density]
  congr 2
  funext i
  unfold q
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pop_nn F β i)]

omit [Nonempty ι] in
theorem gibbs_stationary : Commute H (gibbs F β) := by
  change H * gibbs F β = gibbs F β * H
  apply F.change.symm.injective
  change F.change.symm (H * gibbs F β) = F.change.symm (gibbs F β * H)
  have e : F.change.symm H = diagonal fun a => (F.E a : ℂ) :=
    F.change.symm_apply_eq.mpr F.spec
  rw [map_mul, map_mul, e, gibbs, density, F.change.symm_apply_apply,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

end Micro
end
end

/-! Detailed balance by transposition, including distinct states of equal energy. -/
@[expose] public section
noncomputable section
open Matrix Finset WardSpectral MeasureTheory
namespace Micro
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Mat ι}
    (F : Frame H) (β : ℝ) (A : Mat ι)

theorem reverse_gap (k : ι × ι) : gap F k.swap = -gap F k := by
  simp [gap]

theorem balance (ha : star A = A) (k : ι × ι) :
    wt F (pop F β) A k.swap = Real.exp (-β * gap F k) * wt F (pop F β) A k := by
  have hs : star (F.entry A) = F.entry A := by rw [Frame.entry, ← map_star, ha]
  have e : F.entry A k.1 k.2 = star (F.entry A k.2 k.1) :=
    congrArg (fun M : Mat ι => M k.1 k.2) hs.symm
  have hh : Real.exp (-β * F.E k.2) =
      Real.exp (-β * gap F k) * Real.exp (-β * F.E k.1) := by
    rw [← Real.exp_add, gap]; congr 1; ring
  simp only [wt, Prod.fst_swap, Prod.snd_swap, e, norm_star, pop, hh]
  ring

omit [DecidableEq ι] in
theorem swap_sum {R : Type} [AddCommMonoid R] (f : ι × ι → R) :
    ∑ k : ι × ι, f k.swap = ∑ k, f k := (Equiv.prodComm ι ι).sum_comp f

def kms (β : ℝ) (z : ℂ) (x : ℝ) :=
  (Complex.exp (-z * x) + Complex.exp (-((β : ℂ) - z) * x)) /
    (1 + (Real.exp (-β * x) : ℂ))

theorem kernel_zero (z : ℂ) : kms β z 0 = 1 := by norm_num [kms]

theorem fold_sum (ha : star A = A) (f g : ℝ → ℂ)
    (e : ∀ x : ℝ, 0 ≤ x →
      f x + (Real.exp (-β*x) : ℂ) * f (-x) = (1 + (Real.exp (-β*x) : ℂ)) * g x) :
    ∑ k, (wt F (pop F β) A k : ℂ) * f (gap F k) =
      ∑ k, (wt F (pop F β) A k : ℂ) * g |gap F k| := by
  let u := fun k => (wt F (pop F β) A k : ℂ) * f (gap F k)
  let v := fun k => (wt F (pop F β) A k : ℂ) * g |gap F k|
  have eq (k : ι × ι) (h : 0 ≤ gap F k) :
      u k + u k.swap = v k + v k.swap := by
    simp only [u,v,reverse_gap, balance F β A ha, Complex.ofReal_mul, abs_neg, abs_of_nonneg h]
    have hh := congrArg (fun y : ℂ => (wt F (pop F β) A k : ℂ) * y) (e _ h)
    linear_combination hh
  have h (k : ι × ι) : u k + u k.swap = v k + v k.swap := by
    rcases le_total 0 (gap F k) with hk|hk
    · exact eq k hk
    · have h' := eq k.swap (by rw [reverse_gap]; exact neg_nonneg.mpr hk)
      simpa only [Prod.swap_swap, add_comm] using h'
  have tot := sum_congr (s₁ := univ) rfl (fun k _ => h k)
  rw [sum_add_distrib, sum_add_distrib, swap_sum u, swap_sum v, ← two_mul, ← two_mul] at tot
  exact mul_left_cancel₀ two_ne_zero tot

theorem folded_expansion (ha : star A = A) (z : ℂ) :
    corr F β A z = ∑ k, (wt F (pop F β) A k : ℂ) * kms β z |gap F k| := by
  rw [expansion F β A ha]
  apply fold_sum F β A ha (fun x => Complex.exp (-z * x))
  intro x _
  have hd : (1 + (Real.exp (-β*x) : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + Real.exp (-β*x)) ≠ 0)
  unfold kms
  rw [mul_div_cancel₀ _ hd, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 2
  ring

def tilt (β x : ℝ) := x * Real.tanh (β*x/2)

theorem tilt_identity (x : ℝ) :
    x + Real.exp (-β*x) * (-x) = (1 + Real.exp (-β*x)) * tilt β x := by
  have h : Real.exp (-β*x) * Real.exp (β*x/2) = Real.exp (-(β*x/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold tilt
  rw [Real.tanh_eq]
  have hD : 0 < Real.exp (β*x/2) + Real.exp (-(β*x/2)) := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, eq_div_iff hD.ne']
  linear_combination -2 * x * h

theorem folded_first (ha : star A = A) :
    ∑ k, wt F (pop F β) A k * gap F k =
      ∑ k, wt F (pop F β) A k * tilt β |gap F k| := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply fold_sum F β A ha (fun x => (x : ℂ)) (fun x => (tilt β x : ℂ))
  intro x _
  exact_mod_cast tilt_identity β x

theorem complex_deriv (ha : star A = A) :
    HasDerivAt (corr F β A) (-((↑(∑ k, wt F (pop F β) A k * gap F k) : ℂ))) 0 := by
  rw [funext (expansion F β A ha), Complex.ofReal_sum, ← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  have h := (((hasDerivAt_id' (0:ℂ)).neg.mul_const (gap F k : ℂ)).cexp).const_mul
    (wt F (pop F β) A k : ℂ)
  simpa using h

variable [Nonempty ι]
theorem detailed_balance (ha : star A = A) (f : ℝ → ℝ) :
    (∫ x, f (-x) ∂law F (pop F β) A id) =
      ∫ x, Real.exp (-β*x) * f x ∂law F (pop F β) A id := by
  rw [test F (pop_nn F β), test F (pop_nn F β), ← swap_sum]
  apply sum_congr rfl
  intro k _
  simp only [id, reverse_gap, neg_neg, balance F β A ha]
  ring

theorem kms_integral (ha : star A = A) (z : ℂ) :
    corr F β A z = ∫ x, kms β z x ∂law F (pop F β) A abs := by
  rw [ctest F (pop_nn F β)]
  exact folded_expansion F β A ha z

theorem zero_once :
    law F (pop F β) A abs {0} = law F (pop F β) A id {0} := by
  unfold law
  rw [atoms_apply _ _ (wt_nonneg F (pop_nn F β) A) _ (measurableSet_singleton _),
      atoms_apply _ _ (wt_nonneg F (pop_nn F β) A) _ (measurableSet_singleton _)]
  simp [Set.indicator]

end Micro
end
end

/-! Uniform mixtures over the sites as measures on the full frequency line. -/
@[expose] public section
noncomputable section
open Finset WardSpectral MeasureTheory
namespace Micro
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] {H : Mat ι}
  (F : Frame H) (p : ι → ℝ) (A : S → Mat ι) (g : ℝ → ℝ)

def weights (k : S × ι × ι) := wt F p (A k.1) k.2 / Fintype.card S
def mix := atoms (weights F p A) (fun k => g (gap F k.2))

variable {p}
theorem weights_nn (hp : ∀ a, 0 ≤ p a) (k : S × ι × ι) :
    0 ≤ weights F p A k := div_nonneg (wt_nonneg F hp _ _) (by positivity)

theorem mix_test (hp : ∀ a, 0 ≤ p a) (f : ℝ → ℝ) :
    ∫ x, f x ∂mix F p A g = (∑ i, ∫ x, f x ∂law F p (A i) g) / Fintype.card S := by
  rw [mix, atoms_integral _ _ (weights_nn F A hp), Fintype.sum_prod_type, sum_div]
  apply sum_congr rfl
  intro i _
  rw [test F hp, sum_div]
  exact sum_congr rfl fun k _ => by simp only [weights]; ring

theorem mix_ctest (hp : ∀ a, 0 ≤ p a) (f : ℝ → ℂ) :
    ∫ x, f x ∂mix F p A g = (∑ i, ∫ x, f x ∂law F p (A i) g) / (Fintype.card S : ℂ) := by
  rw [mix, atoms, integral_finsetSum_measure]
  · rw [Fintype.sum_prod_type, sum_div]
    apply sum_congr rfl
    intro i _
    rw [ctest F hp, sum_div]
    apply sum_congr rfl
    intro k _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weights_nn F A hp _),
      Complex.real_smul, weights, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem mix_support (hp : ∀ a, 0 ≤ p a) :
    mix F p A abs (Set.Iio 0) = 0 := by
  rw [mix, atoms_apply _ _ (weights_nn F A hp) _ measurableSet_Iio]
  simp [Set.indicator, fun x : ℝ => not_lt.mpr (abs_nonneg x)]

theorem mix_zero (hp : ∀ a, 0 ≤ p a) :
    mix F p A abs {0} = mix F p A id {0} := by
  unfold mix
  rw [atoms_apply _ _ (weights_nn F A hp) _ (measurableSet_singleton _),
      atoms_apply _ _ (weights_nn F A hp) _ (measurableSet_singleton _)]
  simp [Set.indicator]

theorem spectrum_invariant [Nonempty ι] (G : Frame H) (β : ℝ) (ha : ∀ i, star (A i) = A i) :
    mix F (pop F β) A g = mix G (pop G β) A g := by
  have hz : partition F β = partition G β := by
    apply Complex.ofReal_injective
    rw [← Z_trace F β, ← Z_trace G β]
  have pair (f : ℝ → ℝ) (i : S) :
      ∑ k, wt F (pop F β) (A i) k * f (gap F k) =
      ∑ k, wt G (pop G β) (A i) k * f (gap G k) := by
    have h := F.pair_unique G (A i) (ha i) (fun x y =>
      (↑((Real.exp (-β*x) / partition G β) * f (y-x)) : ℂ))
    apply Complex.ofReal_injective
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Frame.pair, wt, gap, pop, hz, Complex.ofReal_sum, Complex.ofReal_mul,
      mul_comm, mul_assoc] at h ⊢
    exact h
  ext s hs
  rw [mix, mix, atoms_apply _ _ (weights_nn F A (pop_nn F β)) s hs,
    atoms_apply _ _ (weights_nn G A (pop_nn G β)) s hs]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [weights, div_mul_eq_mul_div, ← sum_div]
  rw [pair (fun x => s.indicator (fun _ => (1 : ℝ)) (g x)) i]

variable [Nonempty S]
theorem weights_total (ht : ∑ a, p a = 1) (ha : ∀ i, star (A i) = A i)
    (hu : ∀ i, A i * A i = 1) : ∑ k, weights F p A k = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weights, ← sum_div, fun i => wt_total F p ht (A i) (ha i) (hu i),
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by positivity)

theorem mix_prob (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) (ha : ∀ i, star (A i) = A i)
    (hu : ∀ i, A i * A i = 1) : IsProbabilityMeasure (mix F p A g) :=
  atoms_probability _ _ (weights_nn F A hp) (weights_total F A ht ha hu)

end Micro
end
end

/-! Transition identities for arbitrary populations in an energy basis. -/
@[expose] public section
noncomputable section
open Matrix Finset WardSpectral MeasureTheory
namespace Micro
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Mat ι}
    (F : Frame H) (p : ι → ℝ)

theorem entry_bracket (A : Mat ι) (a b : ι) :
    F.entry (bracket H A) b a = (gap F (a,b) : ℂ) * F.entry A b a := by
  have e : F.change.symm H = diagonal fun a => (F.E a : ℂ) :=
    F.change.symm_apply_eq.mpr F.spec
  simp only [bracket, Frame.entry, map_sub, map_mul, e, Matrix.sub_apply,
    diagonal_mul, mul_diagonal, gap, Complex.ofReal_sub]
  ring

theorem wt_bracket (A : Mat ι) (k : ι × ι) :
    wt F p (bracket H A) k = gap F k ^ 2 * wt F p A k := by
  rw [wt, entry_bracket, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, wt]
  ring

theorem wt_scale (A : Mat ι) (z : ℂ) (k : ι × ι) :
    wt F p (z • A) k = ‖z‖ ^ 2 * wt F p A k := by
  rw [wt, Frame.entry, map_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    wt, Frame.entry]
  ring

theorem signed_mean (A : Mat ι) (ha : star A = A) :
    (↑(∑ k, wt F p A k * gap F k) : ℂ) = expect F p (A * bracket H A) := by
  have h := expect_product F p A (bracket H A)
  rw [ha] at h
  rw [h, Fintype.sum_prod_type, Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro b _
  simp only [wt, Complex.ofReal_mul, entry_bracket, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

theorem exp_scale (z : ℂ) (A : Mat ι) : expect F p (z • A) = z * expect F p A := by
  rw [expect, mul_smul_comm, trace_smul, smul_eq_mul, expect]

theorem exp_add (A B : Mat ι) :
    expect F p (A+B) = expect F p A + expect F p B := by
  simp only [expect, mul_add, trace_add]

theorem fourth_square (A : Mat ι) :
    (↑(∑ k, wt F p A k * gap F k ^ 4) : ℂ) =
      expect F p (star (bracket H (bracket H A)) * bracket H (bracket H A)) := by
  rw [expect_square]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [wt_bracket, wt_bracket]
  ring

section Cube
variable {n : ℕ} {d : Cube n → ℝ} {Γ : ℝ} (i : Fin n)
  (V : Frame (ham d Γ)) (r : Cube n → ℝ)

theorem ward_weight (k : Cube n × Cube n) :
    gap V k ^ 2 * wt V r (Z i) k = 4 * Γ ^ 2 * wt V r (Y i) k := by
  rw [← wt_bracket, ward_op, wt_scale]
  have e : (2 * (Γ : ℂ)) = ((2 * Γ : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, Complex.norm_I, mul_one, e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem elastic_Y (hΓ : 0 < Γ) (k : Cube n × Cube n) (h : gap V k = 0) :
    wt V r (Y i) k = 0 := by
  have e := ward_weight i V r k
  rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

theorem ward_test (hr : ∀ a, 0 ≤ r a) (g : ℝ → ℝ) (hg : ∀ x, (g x)^2 = x^2)
    (f : ℝ → ℝ) :
    (∫ x, x^2 * f x ∂law V r (Z i) g) = 4*Γ^2 * ∫ x, f x ∂law V r (Y i) g := by
  rw [test V hr, test V hr, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [hg, ← mul_assoc, mul_comm (wt _ _ _ _) _, ward_weight, mul_assoc]

theorem moment_one :
    (↑(∑ k, wt V r (Z i) k * gap V k) : ℂ) = 2 * (Γ : ℂ) * expect V r (X i) := by
  rw [signed_mean V r (Z i) (Z_star i), first_moment_op, exp_scale]

theorem moment_two (hr : ∑ a, r a = 1) :
    ∑ k, wt V r (Z i) k * |gap V k| ^ 2 = 4 * Γ^2 := by
  simp_rw [sq_abs, mul_comm (wt V r (Z i) _) _, ward_weight]
  rw [← mul_sum, wt_total V r hr _ (Y_star i) (Y_sq i), mul_one]

theorem moment_four (hr : ∑ a, r a = 1) :
    ∑ k, wt V r (Z i) k * |gap V k| ^ 4 =
      16 * Γ^2 * (Γ^2 + (expect V r (B i d * B i d)).re) := by
  have h := fourth_square V r (Z i)
  rw [second, star_smul, accel_star, Complex.star_def, map_mul, Complex.conj_ofReal,
    map_ofNat, smul_mul_assoc, mul_smul_comm, accel_sq, exp_scale, exp_scale, exp_add,
    exp_scale, expect_one V r hr] at h
  have e := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
    Complex.one_im, sq, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at e
  simp_rw [show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x => by rw [show 4 = 2*2 by decide,
    pow_mul, sq_abs, pow_mul]]
  linarith only [e]

end Cube
end Micro
end
end

/-! The global scalar remainder, its integrated bound and the removable value. -/
@[expose] public section
noncomputable section
open Finset WardSpectral MeasureTheory Filter Topology
namespace Micro

theorem scalar_cos (x : ℝ) :
    x^2/2 - x^4/24 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x^2/2 := by
  have h : 0 ≤ |x|/2 := by positivity
  have e := Real.sin_sq_eq_half_sub (|x|/2)
  rw [show 2*(|x|/2) = |x| by ring, Real.cos_abs] at e
  have q : |x|^2/2 - |x|^4/24 ≤ 1 - Real.cos x := by
    nlinarith only [e, mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube h) h,
      sq_nonneg (Real.sin (|x|/2) - |x|/2)]
  rw [sq_abs, show |x| ^ 4 = x ^ 4 by rw [show 4 = 2*2 by decide, pow_mul, sq_abs, pow_mul]] at q
  exact ⟨q, by linarith [@Real.one_sub_sq_div_two_le_cos x]⟩

variable {α : Type} [Fintype α] (p y : α → ℝ)

theorem cosine_error (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {Γ : ℝ} (hΓ : 0 < Γ) (m : (∫ x, x^2 ∂atoms p y) = 4 * Γ^2)
    {t : ℝ} (ht0 : t ≠ 0) :
    0 ≤ 1 - (1 - ∫ x, Real.cos (t*x) ∂atoms p y) / (2*Γ^2*t^2) ∧
    1 - (1 - ∫ x, Real.cos (t*x) ∂atoms p y) / (2*Γ^2*t^2) ≤
      (∫ x, x^4 ∂atoms p y) * t^2 / (48*Γ^2) := by
  simp only [atoms_integral p y hp] at m ⊢
  have a : ∑ i, (p i * (y i)^2 * (t^2/2) - p i * (y i)^4 * (t^4/24)) ≤
      ∑ i, (p i - p i * Real.cos (t*y i)) := by
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (scalar_cos (t*y i)).1 (hp i)]
  have b : ∑ i, (p i - p i * Real.cos (t*y i)) ≤ ∑ i, p i * (y i)^2 * (t^2/2) := by
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (scalar_cos (t*y i)).2 (hp i)]
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ht, m] at a
  rw [sum_sub_distrib, ← sum_mul, ht, m] at b
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith only [b]
  · rw [sub_le_comm, le_div_iff₀ (by positivity)]
    field_simp
    linarith only [a]

theorem tail (hp : ∀ i, 0 ≤ p i) {Ω : ℝ} (hΩ : 0 < Ω) :
    (atoms p y).real {x : ℝ | Ω ≤ |x|} ≤ (∫ x, x^2 ∂atoms p y) / Ω^2 := by
  have m : MeasurableSet {x : ℝ | Ω ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [← integral_indicator_one m, atoms_integral p y hp, atoms_integral p y hp,
    le_div_iff₀ (by positivity), sum_mul]
  apply sum_le_sum
  intro i _
  by_cases hi : Ω ≤ |y i|
  · simp only [Set.indicator, Set.mem_ofPred_eq, hi, if_true, Pi.one_apply, mul_one]
    have b := pow_le_pow_left₀ hΩ.le hi 2
    rw [sq_abs] at b
    exact mul_le_mul_of_nonneg_left b (hp i)
  · simp only [Set.indicator, Set.mem_ofPred_eq, hi, if_false, mul_zero, zero_mul]
    exact mul_nonneg (hp i) (sq_nonneg _)

theorem index_limit {f : ℝ → ℝ} (K : ℝ)
    (h : ∀ t : ℝ, t ≠ 0 → 0 ≤ 1 - f t ∧ 1 - f t ≤ K*t^2) :
    Tendsto f (𝓝[≠] 0) (𝓝 1) := by
  have u : Tendsto (fun t : ℝ => 1 - K*t^2) (𝓝[≠] 0) (𝓝 1) := by
    have v : Continuous (fun t : ℝ => 1 - K*t^2) := by fun_prop
    have H := (v.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_le_comm.mp (h t ht).2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_nonneg.mp (h t ht).1

end Micro
end
end

/-! A stationary state may have coherences inside degenerate energy blocks.
Use the coefficients of its trace expansion directly. -/
@[expose] public section
noncomputable section
open Matrix WardSpectral Finset
namespace Micro
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Mat ι} (F : Frame H) (ρ A : Mat ι)

def coeff (k : ι × ι) := F.entry A k.1 k.2 * F.entry (A * ρ) k.2 k.1

theorem density_coeff (p : ι → ℝ) (ha : star A = A) (k : ι × ι) :
    coeff F (density F p) A k = (wt F p A k : ℂ) := by
  have hs : star (F.entry A) = F.entry A := by rw [Frame.entry, ← map_star, ha]
  have e : F.entry A k.1 k.2 = star (F.entry A k.2 k.1) :=
    congrArg (fun M : Mat ι => M k.1 k.2) hs.symm
  have m : F.entry (A * density F p) = F.entry A * diagonal (fun i => (p i : ℂ)) := by
    rw [Frame.entry, map_mul, density, F.change.symm_apply_apply, Frame.entry]
  rw [coeff, m, mul_diagonal, e, wt, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

theorem trace_coeff (z : ℂ) :
    trace (ρ * energyExp H z * A * energyExp H (-z) * A) =
      ∑ k, coeff F ρ A k * Complex.exp (-z * gap F k) := by
  rw [Matrix.mul_assoc ρ, Matrix.mul_assoc ρ, Matrix.mul_assoc ρ, trace_mul_comm,
    Matrix.mul_assoc _ A ρ, exp_diag F, exp_diag F, Fintype.sum_prod_type]
  have e (M : Mat ι) : trace M = trace (F.entry M) :=
    (congrArg trace (F.change.apply_symm_apply M)).symm.trans (F.tr_change _)
  rw [e, Frame.entry, map_mul, map_mul, map_mul, Frame.fc, Frame.fc,
    F.change.symm_apply_apply, F.change.symm_apply_apply, trace]
  apply sum_congr rfl
  intro a _
  rw [diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro b _
  rw [mul_diagonal, diagonal_mul, coeff, gap, Complex.ofReal_sub,
    show -z * ((F.E b : ℂ) - F.E a) = z * F.E a + -z * F.E b by ring, Complex.exp_add]
  unfold Frame.entry
  ring

theorem stationary_ward {n : ℕ} {d : Cube n → ℝ} {Γ : ℝ}
    (V : Frame (ham d Γ)) (R : Mat (Cube n)) (h : Commute (ham d Γ) R)
    (i : Fin n) (k : Cube n × Cube n) :
    (gap V k : ℂ)^2 * coeff V R (Z i) k = 4 * (Γ : ℂ)^2 * coeff V R (Y i) k := by
  have e := entry_bracket V (Z i) k.2 k.1
  have f := entry_bracket V (Z i * R) k.1 k.2
  have hr : bracket (ham d Γ) R = 0 := sub_eq_zero.mpr h.eq
  rw [bracket_prod, hr, mul_zero, add_zero, ward_op, smul_mul_assoc] at f
  rw [ward_op, show gap V (k.2,k.1) = -gap V k by simp [gap], Complex.ofReal_neg] at e
  simp only [Frame.entry, map_smul, Matrix.smul_apply, smul_eq_mul] at e f
  have eq := congrArg₂ (fun x y : ℂ => x*y) e f
  change _ = -((gap V k : ℂ)) * _ * ((gap V k : ℂ) * _) at eq
  have q : ∀ u v : ℂ, (2 * (Γ:ℂ) * Complex.I * u) * (2 * (Γ:ℂ) * Complex.I * v) =
      -(4 * (Γ:ℂ)^2 * (u*v)) := by
    intro u v
    linear_combination 4 * (Γ:ℂ)^2 * u * v * Complex.I_sq
  rw [q] at eq
  unfold coeff Frame.entry
  linear_combination eq

theorem stationary_signed {n : ℕ} {d : Cube n → ℝ} {Γ : ℝ}
    (V : Frame (ham d Γ)) (R : Mat (Cube n)) (h : Commute (ham d Γ) R)
    (i : Fin n) (f : ℝ → ℂ) :
    ∑ k, (gap V k : ℂ)^2 * coeff V R (Z i) k * f (gap V k) =
      4 * (Γ : ℂ)^2 * ∑ k, coeff V R (Y i) k * f (gap V k) := by
  simp_rw [stationary_ward V R h]
  rw [mul_sum]
  exact sum_congr rfl fun k _ => mul_assoc _ _ _

end Micro
end
end

/-! Site averages at fixed diagonal disorder. All data are constructed from d, Γ and β. -/
@[expose] public section
noncomputable section
open Matrix WardSpectral Finset MeasureTheory Filter Topology
namespace Micro
variable {n : ℕ} (d : Cube n → ℝ) (Γ β : ℝ)

def basis := canonical (hermitian d Γ)
def rho := gibbs (basis d Γ) β
def thermal (A : Mat (Cube n)) := (trace (rho d Γ β * A)).re
def mX := thermal d Γ β (K n) / n
def fieldSq := (∑ i, thermal d Γ β (B i d * B i d)) / n
def C (w : ℂ) := (∑ i, corr (basis d Γ) β (Z i) w) / (n : ℂ)
def siteLaw (A : Fin n → Mat (Cube n)) (g : ℝ → ℝ) :=
  mix (basis d Γ) (pop (basis d Γ) β) A g
abbrev signed (A : Fin n → Mat (Cube n)) := siteLaw d Γ β A id
abbrev folded (A : Fin n → Mat (Cube n)) := siteLaw d Γ β A abs
def M4 := ∫ x, x^4 ∂folded d Γ β Z
def shortIndex (t : ℝ) :=
  (1 - (C d Γ β (t * Complex.I)).re) / (2*Γ^2*t^2)

local notation "V" => basis d Γ
local notation "p₀" => pop (basis d Γ) β

theorem gibbs_trace : trace (rho d Γ β) = 1 := normalized V β

theorem site_balance (A : Fin n → Mat (Cube n)) (ha : ∀ i, star (A i) = A i)
    (f : ℝ → ℝ) :
    (∫ x, f (-x) ∂signed d Γ β A) =
      ∫ x, Real.exp (-β*x) * f x ∂signed d Γ β A := by
  unfold signed siteLaw
  rw [mix_test V _ _ (pop_nn V β), mix_test V _ _ (pop_nn V β)]
  exact congrArg (· / _) (sum_congr rfl fun i _ => detailed_balance V β (A i) (ha i) f)

theorem site_kms (w : ℂ) :
    C d Γ β w = ∫ x, kms β w x ∂folded d Γ β Z := by
  rw [C, folded, siteLaw, mix_ctest V _ _ (pop_nn V β), Fintype.card_fin]
  exact congrArg (· / _) (sum_congr rfl fun i _ => kms_integral V β (Z i) (Z_star i) w)

theorem site_ward (g : ℝ → ℝ) (hg : ∀ x, (g x)^2 = x^2) (f : ℝ → ℝ) :
    (∫ x, x^2 * f x ∂siteLaw d Γ β Z g) = 4*Γ^2 * ∫ x, f x ∂siteLaw d Γ β Y g := by
  unfold siteLaw
  rw [mix_test V _ _ (pop_nn V β), mix_test V _ _ (pop_nn V β)]
  simp_rw [fun i => ward_test i V p₀ (pop_nn V β) g hg f]
  rw [← mul_sum, mul_div_assoc]

theorem signed_ward (f : ℝ → ℝ) :
    (∫ x, x^2 * f x ∂signed d Γ β Z) = 4*Γ^2 * ∫ x, f x ∂signed d Γ β Y :=
  site_ward d Γ β id (fun _ => rfl) f

theorem folded_ward (f : ℝ → ℝ) :
    (∫ x, x^2 * f x ∂folded d Γ β Z) = 4*Γ^2 * ∫ x, f x ∂folded d Γ β Y :=
  site_ward d Γ β abs sq_abs f

theorem no_elastic_Y (hΓ : 0 < Γ) :
    folded d Γ β Y {0} = 0 := by
  rw [folded, siteLaw, mix, atoms_apply _ _ (weights_nn V Y (pop_nn V β)) _
    (measurableSet_singleton _)]
  rw [sum_eq_zero, ENNReal.ofReal_zero]
  intro k _
  by_cases h : gap V k.2 = 0
  · rw [weights, elastic_Y k.1 V p₀ hΓ k.2 h, zero_div, zero_mul]
  · simp [Set.indicator, h]

theorem Z_cosine (t : ℝ) :
    (C d Γ β (t * Complex.I)).re = ∫ x, Real.cos (t*x) ∂folded d Γ β Z := by
  rw [C, folded, siteLaw, mix_test V _ _ (pop_nn V β), Fintype.card_fin,
    Complex.div_natCast_re, Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [expansion V β (Z i) (Z_star i), Complex.re_sum, test V (pop_nn V β)]
  apply sum_congr rfl
  intro k _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show -((t:ℂ) * Complex.I) * (gap V k : ℂ) = (↑(-(t * gap V k)) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rcases le_total 0 (gap V k) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]

theorem site_first (i : Fin n) :
    (↑(∫ x, tilt β x ∂law V p₀ (Z i) abs) : ℂ) = 2 * (Γ : ℂ) * expect V p₀ (X i) := by
  rw [test V (pop_nn V β), ← folded_first V β (Z i) (Z_star i), moment_one]

theorem magnetization :
    (↑(∫ x, tilt β x ∂folded d Γ β Z) : ℂ) =
      2 * (Γ : ℂ) * (trace (rho d Γ β * K n) / (n : ℂ)) := by
  rw [folded, siteLaw, mix_test V _ _ (pop_nn V β), Fintype.card_fin,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [site_first d Γ β]
  rw [← mul_sum, mul_div_assoc, K, Finset.mul_sum, Matrix.trace_sum]
  rfl

theorem first_integral :
    (∫ x, tilt β x ∂folded d Γ β Z) = 2*Γ*mX d Γ β := by
  have e := congrArg Complex.re (magnetization d Γ β)
  rw [Complex.ofReal_re, Complex.mul_re,
    Complex.div_natCast_re] at e
  simpa [mX, thermal, Complex.mul_re, Complex.mul_im] using e

theorem response_deriv :
    HasDerivAt (C d Γ β) (-((∫ x, tilt β x ∂folded d Γ β Z : ℝ) : ℂ)) 0 := by
  rw [folded, siteLaw, mix_test V _ _ (pop_nn V β), Fintype.card_fin,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, ← neg_div,
    ← sum_neg_distrib]
  unfold C
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  rw [test V (pop_nn V β), ← folded_first V β (Z i) (Z_star i)]
  exact complex_deriv V β (Z i) (Z_star i)

theorem right_slope :
    -derivWithin (fun t : ℝ => C d Γ β t) (Set.Ici 0) 0 =
      ((∫ x, tilt β x ∂folded d Γ β Z : ℝ) : ℂ) := by
  have h : HasDerivAt (C d Γ β) (-((∫ x, tilt β x ∂folded d Γ β Z : ℝ) : ℂ)) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact response_deriv d Γ β
  rw [h.comp_ofReal.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _), neg_neg]


theorem site_kms_Ici (w : ℂ) :
    C d Γ β w = ∫ x in Set.Ici 0, kms β w x ∂folded d Γ β Z := by
  rw [site_kms]
  apply integral_eq_setIntegral
  rw [ae_iff]
  have h := mix_support V Z (pop_nn V β)
  simp only [Set.mem_Ici, not_le]
  exact h

theorem balance_atom (A : Fin n → Mat (Cube n)) (ha : ∀ i, star (A i) = A i) (x : ℝ) :
    (signed d Γ β A).real {-x} = Real.exp (-β*x) * (signed d Γ β A).real {x} := by
  have h := site_balance d Γ β A ha (({x} : Set ℝ).indicator 1)
  have e : (fun y : ℝ => ({x} : Set ℝ).indicator (1 : ℝ → ℝ) (-y)) =
      ({-x} : Set ℝ).indicator 1 := by
    funext y
    simp only [Set.indicator, Set.mem_singleton_iff, neg_eq_iff_eq_neg, Pi.one_apply]
  have q : (fun y : ℝ => Real.exp (-β*y) * ({x} : Set ℝ).indicator 1 y) =
      fun y : ℝ => Real.exp (-β*x) * ({x} : Set ℝ).indicator 1 y := by
    funext y
    by_cases hy : y = x <;> simp [Set.indicator, hy]
  rw [e, q, integral_indicator_one (measurableSet_singleton _), integral_const_mul,
    integral_indicator_one (measurableSet_singleton _)] at h
  exact h

variable [NeZero n]
theorem probabilities (g : ℝ → ℝ) :
    IsProbabilityMeasure (siteLaw d Γ β Z g) ∧ IsProbabilityMeasure (siteLaw d Γ β Y g) :=
  ⟨mix_prob V Z g (pop_nn V β) (pop_sum V β) Z_star Z_sq,
   mix_prob V Y g (pop_nn V β) (pop_sum V β) Y_star Y_sq⟩

theorem second_integral (g : ℝ → ℝ) (hg : ∀ x, (g x)^2 = x^2) :
    (∫ x, x^2 ∂siteLaw d Γ β Z g) = 4*Γ^2 := by
  have := (probabilities d Γ β g).2
  simpa using site_ward d Γ β g hg (fun _ => 1)

theorem fourth_integral : M4 d Γ β = 16*Γ^2 * (Γ^2 + fieldSq d Γ β) := by
  rw [M4, folded, siteLaw, mix_test V _ _ (pop_nn V β), Fintype.card_fin]
  simp only [test V (pop_nn V β), fun i => moment_four i V p₀ (pop_sum V β)]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ = 16*Γ^2 * (Γ^2 + (∑ i, (expect V p₀ (B i d * B i d)).re) / n)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  field_simp

theorem mass_bound (g : ℝ → ℝ) (hg : ∀ x, (g x)^2 = x^2) {Ω : ℝ} (hΩ : 0 < Ω) :
    (siteLaw d Γ β Z g).real {x : ℝ | Ω ≤ |x|} ≤ 4*Γ^2 / Ω^2 := by
  rw [← second_integral d Γ β g hg]
  exact tail _ _ (weights_nn V Z (pop_nn V β)) hΩ

theorem cosine_remainder (hΓ : 0 < Γ) {t : ℝ} (ht : t ≠ 0) :
    0 ≤ 1 - shortIndex d Γ β t ∧
    1 - shortIndex d Γ β t ≤ M4 d Γ β * t^2 / (48*Γ^2) := by
  rw [shortIndex, Z_cosine]
  exact cosine_error _ _ (weights_nn V Z (pop_nn V β))
    (weights_total V Z (pop_sum V β) Z_star Z_sq) hΓ (second_integral d Γ β abs sq_abs) ht

theorem short_time (hΓ : 0 < Γ) :
    Tendsto (shortIndex d Γ β) (𝓝[≠] 0) (𝓝 1) := by
  apply index_limit (M4 d Γ β / (48*Γ^2))
  intro t ht
  rw [div_mul_eq_mul_div]
  exact cosine_remainder d Γ β hΓ ht


theorem folded_tail {Ω : ℝ} (hΩ : 0 < Ω) :
    (folded d Γ β Z).real (Set.Ici Ω) ≤ 4*Γ^2 / Ω^2 := by
  have h : IsProbabilityMeasure (folded d Γ β Z) := (probabilities d Γ β abs).1
  have e : Set.Ici Ω ⊆ {x : ℝ | Ω ≤ |x|} := fun x hx => le_trans hx (le_abs_self x)
  exact (measureReal_mono (μ := folded d Γ β Z) e).trans (mass_bound d Γ β abs sq_abs hΩ)

theorem continuous_extension (hΓ : 0 < Γ) :
    ContinuousAt (Function.update (shortIndex d Γ β) 0 1) 0 :=
  continuousAt_update_same.mpr (short_time d Γ β hΓ)

end Micro
end
end

/-! Finite-volume formulation of the Chapter 2 theorem. -/
@[expose] public section
noncomputable section
open WardSpectral Matrix MeasureTheory Filter Topology
namespace Micro
variable {n : ℕ} (d : Cube n → ℝ) (Γ β : ℝ)

/-- All site averages use counting probability on Fin n. Frequency is final minus initial
energy. A signed frequency law is a positive measure on ℝ. -/
structure LocalResponse : Prop where
  unitTrace : trace (rho d Γ β) = 1
  positiveState : ∀ A : Mat (Cube n), 0 ≤ (trace (rho d Γ β * (star A * A))).re
  signedProb : IsProbabilityMeasure (signed d Γ β Z) ∧ IsProbabilityMeasure (signed d Γ β Y)
  foldedProb : IsProbabilityMeasure (folded d Γ β Z) ∧ IsProbabilityMeasure (folded d Γ β Y)
  nonnegative : ∀ A, folded d Γ β A (Set.Iio 0) = 0
  elastic : ∀ A, folded d Γ β A {0} = signed d Γ β A {0}
  inelastic : folded d Γ β Y {0} = 0
  balance : ∀ A : Fin n → Mat (Cube n), (∀ i, star (A i) = A i) → ∀ f : ℝ → ℝ,
    (∫ x, f (-x) ∂signed d Γ β A) = ∫ x, Real.exp (-β*x) * f x ∂signed d Γ β A
  signedWard : ∀ f : ℝ → ℝ,
    (∫ x, x^2 * f x ∂signed d Γ β Z) = 4*Γ^2 * ∫ x, f x ∂signed d Γ β Y
  foldedWard : ∀ f : ℝ → ℝ,
    (∫ x, x^2 * f x ∂folded d Γ β Z) = 4*Γ^2 * ∫ x, f x ∂folded d Γ β Y
  transform : ∀ w : ℂ, C d Γ β w = ∫ x, kms β w x ∂folded d Γ β Z
  second : (∫ x, x^2 ∂folded d Γ β Z) = 4*Γ^2
  first : (∫ x, x * Real.tanh (β*x/2) ∂folded d Γ β Z) = 2*Γ*mX d Γ β
  slope : -derivWithin (fun t : ℝ => C d Γ β t) (Set.Ici 0) 0 =
    ((∫ x, x * Real.tanh (β*x/2) ∂folded d Γ β Z : ℝ) : ℂ)
  fourth : (∫ x, x^4 ∂folded d Γ β Z) = 16*Γ^2 * (Γ^2 + fieldSq d Γ β)
  tail : ∀ Ω : ℝ, 0 < Ω → (folded d Γ β Z).real {x : ℝ | Ω ≤ |x|} ≤ 4*Γ^2 / Ω^2
  cosine : ∀ t : ℝ, (C d Γ β (t * Complex.I)).re = ∫ x, Real.cos (t*x) ∂folded d Γ β Z
  remainder : ∀ t : ℝ, t ≠ 0 → 0 ≤ 1 - shortIndex d Γ β t ∧
    1 - shortIndex d Γ β t ≤ M4 d Γ β * t^2 / (48*Γ^2)
  atZero : Tendsto (shortIndex d Γ β) (𝓝[≠] 0) (𝓝 1)

theorem micro_ward_kms (hn : 0 < n) (hΓ : 0 < Γ) : LocalResponse d Γ β := by
  let : NeZero n := ⟨hn.ne'⟩
  let V := basis d Γ
  exact {
    unitTrace := gibbs_trace d Γ β
    positiveState := positive V β
    signedProb := probabilities d Γ β id
    foldedProb := probabilities d Γ β abs
    nonnegative := fun A => mix_support V A (pop_nn V β)
    elastic := fun A => mix_zero V A (pop_nn V β)
    inelastic := no_elastic_Y d Γ β hΓ
    balance := site_balance d Γ β
    signedWard := signed_ward d Γ β
    foldedWard := folded_ward d Γ β
    transform := site_kms d Γ β
    second := second_integral d Γ β abs sq_abs
    first := first_integral d Γ β
    slope := right_slope d Γ β
    fourth := fourth_integral d Γ β
    tail := fun _ h => mass_bound d Γ β abs sq_abs h
    cosine := Z_cosine d Γ β
    remainder := fun _ h => cosine_remainder d Γ β hΓ h
    atZero := short_time d Γ β hΓ
  }

section Disorder
variable {S : Type} [MeasurableSpace S] (P : Measure S) (Dsample : S → Cube n → ℝ)

theorem disorder_ward (g : ℝ → ℝ) (hg : ∀ x, (g x)^2 = x^2) (f : ℝ → ℝ) :
    (∫ s, (∫ x, x^2 * f x ∂siteLaw (Dsample s) Γ β Z g) ∂P) =
    4*Γ^2 * ∫ s, (∫ x, f x ∂siteLaw (Dsample s) Γ β Y g) ∂P := by
  simp_rw [fun s => site_ward (Dsample s) Γ β g hg f]
  rw [integral_const_mul]

theorem disorder_kms (w : ℂ) :
    (∫ s, C (Dsample s) Γ β w ∂P) =
    ∫ s, (∫ x, kms β w x ∂folded (Dsample s) Γ β Z) ∂P := by
  simp_rw [fun s => site_kms (Dsample s) Γ β w]

theorem disorder_first :
    (∫ s, (∫ x, tilt β x ∂folded (Dsample s) Γ β Z) ∂P) =
    2*Γ * ∫ s, mX (Dsample s) Γ β ∂P := by
  simp_rw [fun s => first_integral (Dsample s) Γ β]
  rw [integral_const_mul]

theorem disorder_slope :
    (∫ s, -derivWithin (fun t : ℝ => C (Dsample s) Γ β t) (Set.Ici 0) 0 ∂P) =
    ∫ s, ((∫ x, tilt β x ∂folded (Dsample s) Γ β Z : ℝ) : ℂ) ∂P := by
  simp_rw [fun s => right_slope (Dsample s) Γ β]

variable [NeZero n] [IsProbabilityMeasure P]

theorem disorder_second :
    (∫ s, (∫ x, x^2 ∂folded (Dsample s) Γ β Z) ∂P) = 4*Γ^2 := by
  simp_rw [fun s => second_integral (Dsample s) Γ β abs sq_abs]
  simp

theorem disorder_fourth (h : Integrable (fun s => fieldSq (Dsample s) Γ β) P) :
    (∫ s, M4 (Dsample s) Γ β ∂P) =
    16*Γ^2 * (Γ^2 + ∫ s, fieldSq (Dsample s) Γ β ∂P) := by
  simp_rw [fun s => fourth_integral (Dsample s) Γ β]
  rw [integral_const_mul, integral_add (integrable_const _) h]
  simp

end Disorder
end Micro
end
end

/-! Declaration and dependency audit. -/
#print Micro.LocalResponse
#check WardSpectral.atoms_apply
#print axioms WardSpectral.atoms_apply
#check WardSpectral.atoms_probability
#print axioms WardSpectral.atoms_probability
#check WardSpectral.atoms_integral
#print axioms WardSpectral.atoms_integral
#check WardSpectral.atoms_band
#print axioms WardSpectral.atoms_band
#check WardSpectral.Frame.coefficient
#print axioms WardSpectral.Frame.coefficient
#check WardSpectral.Frame.tr_change
#print axioms WardSpectral.Frame.tr_change
#check WardSpectral.Frame.tr_fc
#print axioms WardSpectral.Frame.tr_fc
#check WardSpectral.Frame.star_fc
#print axioms WardSpectral.Frame.star_fc
#check WardSpectral.Frame.eigen
#print axioms WardSpectral.Frame.eigen
#check WardSpectral.Frame.fc_unique
#print axioms WardSpectral.Frame.fc_unique
#check WardSpectral.Frame.evolution
#print axioms WardSpectral.Frame.evolution
#check WardSpectral.Frame.proj_self
#print axioms WardSpectral.Frame.proj_self
#check WardSpectral.Frame.proj_square
#print axioms WardSpectral.Frame.proj_square
#check WardSpectral.Frame.rank_proj
#print axioms WardSpectral.Frame.rank_proj
#check WardSpectral.Frame.trace_proj
#print axioms WardSpectral.Frame.trace_proj
#check WardSpectral.Frame.pair_trace
#print axioms WardSpectral.Frame.pair_trace
#check WardSpectral.Frame.split_pair
#print axioms WardSpectral.Frame.split_pair
#check WardSpectral.Frame.pair_unique
#print axioms WardSpectral.Frame.pair_unique
#check WardSpectral.Frame.site_phase
#print axioms WardSpectral.Frame.site_phase
#check Micro.twice
#print axioms Micro.twice
#check Micro.flips
#print axioms Micro.flips
#check Micro.sign_sq
#print axioms Micro.sign_sq
#check Micro.sign_flip
#print axioms Micro.sign_flip
#check Micro.X_left
#print axioms Micro.X_left
#check Micro.X_right
#print axioms Micro.X_right
#check Micro.X_star
#print axioms Micro.X_star
#check Micro.X_sq
#print axioms Micro.X_sq
#check Micro.X_comm
#print axioms Micro.X_comm
#check Micro.Z_star
#print axioms Micro.Z_star
#check Micro.Z_sq
#print axioms Micro.Z_sq
#check Micro.anti
#print axioms Micro.anti
#check Micro.different
#print axioms Micro.different
#check Micro.Y_star
#print axioms Micro.Y_star
#check Micro.Y_sq
#print axioms Micro.Y_sq
#check Micro.hermitian
#print axioms Micro.hermitian
#check Micro.other_spins
#print axioms Micro.other_spins
#check Micro.BX
#print axioms Micro.BX
#check Micro.diag_comm
#print axioms Micro.diag_comm
#check Micro.force
#print axioms Micro.force
#check Micro.bracket_prod
#print axioms Micro.bracket_prod
#check Micro.first
#print axioms Micro.first
#check Micro.ward_op
#print axioms Micro.ward_op
#check Micro.first_moment_op
#print axioms Micro.first_moment_op
#check Micro.second
#print axioms Micro.second
#check Micro.accel_sq
#print axioms Micro.accel_sq
#check Micro.accel_star
#print axioms Micro.accel_star
#check Micro.exp_diag
#print axioms Micro.exp_diag
#check Micro.Z_trace
#print axioms Micro.Z_trace
#check Micro.gibbs_formula
#print axioms Micro.gibbs_formula
#check Micro.density_trace
#print axioms Micro.density_trace
#check Micro.expect_one
#print axioms Micro.expect_one
#check Micro.expect_diag
#print axioms Micro.expect_diag
#check Micro.expect_product
#print axioms Micro.expect_product
#check Micro.expect_square
#print axioms Micro.expect_square
#check Micro.wt_nonneg
#print axioms Micro.wt_nonneg
#check Micro.wt_total
#print axioms Micro.wt_total
#check Micro.test
#print axioms Micro.test
#check Micro.ctest
#print axioms Micro.ctest
#check Micro.expansion
#print axioms Micro.expansion
#check Micro.partition_pos
#print axioms Micro.partition_pos
#check Micro.pop_pos
#print axioms Micro.pop_pos
#check Micro.pop_nn
#print axioms Micro.pop_nn
#check Micro.pop_sum
#print axioms Micro.pop_sum
#check Micro.normalized
#print axioms Micro.normalized
#check Micro.positive
#print axioms Micro.positive
#check Micro.probability
#print axioms Micro.probability
#check Micro.gibbs_factorization
#print axioms Micro.gibbs_factorization
#check Micro.gibbs_stationary
#print axioms Micro.gibbs_stationary
#check Micro.reverse_gap
#print axioms Micro.reverse_gap
#check Micro.balance
#print axioms Micro.balance
#check Micro.swap_sum
#print axioms Micro.swap_sum
#check Micro.kernel_zero
#print axioms Micro.kernel_zero
#check Micro.fold_sum
#print axioms Micro.fold_sum
#check Micro.folded_expansion
#print axioms Micro.folded_expansion
#check Micro.tilt_identity
#print axioms Micro.tilt_identity
#check Micro.folded_first
#print axioms Micro.folded_first
#check Micro.complex_deriv
#print axioms Micro.complex_deriv
#check Micro.detailed_balance
#print axioms Micro.detailed_balance
#check Micro.kms_integral
#print axioms Micro.kms_integral
#check Micro.zero_once
#print axioms Micro.zero_once
#check Micro.weights_nn
#print axioms Micro.weights_nn
#check Micro.mix_test
#print axioms Micro.mix_test
#check Micro.mix_ctest
#print axioms Micro.mix_ctest
#check Micro.mix_support
#print axioms Micro.mix_support
#check Micro.mix_zero
#print axioms Micro.mix_zero
#check Micro.spectrum_invariant
#print axioms Micro.spectrum_invariant
#check Micro.weights_total
#print axioms Micro.weights_total
#check Micro.mix_prob
#print axioms Micro.mix_prob
#check Micro.entry_bracket
#print axioms Micro.entry_bracket
#check Micro.wt_bracket
#print axioms Micro.wt_bracket
#check Micro.wt_scale
#print axioms Micro.wt_scale
#check Micro.signed_mean
#print axioms Micro.signed_mean
#check Micro.exp_scale
#print axioms Micro.exp_scale
#check Micro.exp_add
#print axioms Micro.exp_add
#check Micro.fourth_square
#print axioms Micro.fourth_square
#check Micro.ward_weight
#print axioms Micro.ward_weight
#check Micro.elastic_Y
#print axioms Micro.elastic_Y
#check Micro.ward_test
#print axioms Micro.ward_test
#check Micro.moment_one
#print axioms Micro.moment_one
#check Micro.moment_two
#print axioms Micro.moment_two
#check Micro.moment_four
#print axioms Micro.moment_four
#check Micro.scalar_cos
#print axioms Micro.scalar_cos
#check Micro.cosine_error
#print axioms Micro.cosine_error
#check Micro.tail
#print axioms Micro.tail
#check Micro.index_limit
#print axioms Micro.index_limit
#check Micro.density_coeff
#print axioms Micro.density_coeff
#check Micro.trace_coeff
#print axioms Micro.trace_coeff
#check Micro.stationary_ward
#print axioms Micro.stationary_ward
#check Micro.stationary_signed
#print axioms Micro.stationary_signed
#check Micro.gibbs_trace
#print axioms Micro.gibbs_trace
#check Micro.site_balance
#print axioms Micro.site_balance
#check Micro.site_kms
#print axioms Micro.site_kms
#check Micro.site_ward
#print axioms Micro.site_ward
#check Micro.signed_ward
#print axioms Micro.signed_ward
#check Micro.folded_ward
#print axioms Micro.folded_ward
#check Micro.no_elastic_Y
#print axioms Micro.no_elastic_Y
#check Micro.Z_cosine
#print axioms Micro.Z_cosine
#check Micro.site_first
#print axioms Micro.site_first
#check Micro.magnetization
#print axioms Micro.magnetization
#check Micro.first_integral
#print axioms Micro.first_integral
#check Micro.response_deriv
#print axioms Micro.response_deriv
#check Micro.right_slope
#print axioms Micro.right_slope
#check Micro.site_kms_Ici
#print axioms Micro.site_kms_Ici
#check Micro.balance_atom
#print axioms Micro.balance_atom
#check Micro.probabilities
#print axioms Micro.probabilities
#check Micro.second_integral
#print axioms Micro.second_integral
#check Micro.fourth_integral
#print axioms Micro.fourth_integral
#check Micro.mass_bound
#print axioms Micro.mass_bound
#check Micro.cosine_remainder
#print axioms Micro.cosine_remainder
#check Micro.short_time
#print axioms Micro.short_time
#check Micro.folded_tail
#print axioms Micro.folded_tail
#check Micro.continuous_extension
#print axioms Micro.continuous_extension
#check Micro.micro_ward_kms
#print axioms Micro.micro_ward_kms
#check Micro.disorder_ward
#print axioms Micro.disorder_ward
#check Micro.disorder_kms
#print axioms Micro.disorder_kms
#check Micro.disorder_first
#print axioms Micro.disorder_first
#check Micro.disorder_slope
#print axioms Micro.disorder_slope
#check Micro.disorder_second
#print axioms Micro.disorder_second
#check Micro.disorder_fourth
#print axioms Micro.disorder_fourth
