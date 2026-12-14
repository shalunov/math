module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-! # No finite set reversibly generates tripartite pure-state entanglement -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {U V C E J : Type} [Fintype U] [Fintype V] [Fintype C] [Fintype E] [Fintype J]

abbrev Mat (U V : Type) := Matrix U V ℂ
abbrev Op (U : Type) := Mat U U

def tr (M : Op U) : ℝ := (trace M).re
def hs (X : Mat U C) : ℝ := tr (X * Xᴴ)

end MREGS
end

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS
section Tensor

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C D F G : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

abbrev Ax (A : I → Type) := (i : I) → A i
abbrev Pair (A B : I → Type) := (i : I) → (A i × B i)
def weave (A B : I → Type) : (Ax A × Ax B) ≃ Pair A B where
  toFun x i := (x.1 i, x.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensor of a heterogeneous finite collection of matrices. -/
def kron (X : ∀ i, Mat (A i) (B i)) : Mat (Ax A) (Ax B) :=
  Matrix.of fun x y => ∏ i, X i (x i) (y i)

/-- Tensor of tripartite vectors in AB-by-C coefficient convention. -/
def tk (X : ∀ i, Mat (A i × B i) (C i)) : Mat (Ax A × Ax B) (Ax C) :=
  (kron X).submatrix (weave A B) id

end Tensor

section
variable {A : Type} [DecidableEq A]
/-- Real-coefficient permutation matrices in row-index convention. -/
def pm (f : A → A) : Op A := Matrix.of fun i j => if f i = j then 1 else 0
end

def sw (A : Type) [DecidableEq A] : Op (A × A) := pm Prod.swap
def anti (A : Type) [DecidableEq A] : Op (A × A) := (1/2 : ℝ) • (1 - sw A)
def rD (d : ℕ) : ℝ := (d : ℝ) * (d - 1) / 2
abbrev Dim (d : ℕ) := Fin d × Fin d

/-- Canonical purification. At C, the normalized antisymmetric vectors
indexed by i<j provide the rD d orthonormal Schmidt labels. -/
def omega (d : ℕ) : Op (Dim d) := Real.sqrt (rD d)⁻¹ • anti (Fin d)

abbrev Party (d n : ℕ) := Fin n → Fin d
abbrev Tags (d n : ℕ) := Fin n → Dim d
def target (d n : ℕ) : Mat (Party d n × Party d n) (Tags d n) :=
  tk (fun _ : Fin n => omega d)

section
open Real Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The integer sequences in the two directions need only have the
same limiting exchange rates. -/
def Rates (m : ℕ → I → ℕ) (x : I → ℝ) : Prop :=
  ∀ i, Tendsto (fun n : ℕ => (m n i : ℝ) / n) atTop (𝓝 (x i))

abbrev Site (m : I → ℕ) := Σ i, Fin (m i)
abbrev Registers (m : I → ℕ) (A : I → Type) := (i : Site m) → A i.1

variable {A B C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

/-- The tensor product over all resources, with all registers of
each party grouped. Local operations need not factor across copies. -/
def stock (X : ∀ i, Mat (A i × B i) (C i)) (m : ℕ → I → ℕ) (n : ℕ) :
    Mat (Registers (m n) A × Registers (m n) B) (Registers (m n) C) :=
  tk (fun j : Site (m n) => X j.1)
end

end MREGS
end

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS
open Real Filter
open scoped Topology

section Physical

variable {U V C D J : Type} [Fintype U] [Fintype V] [Fintype C] [Fintype D]
    [Fintype J] [DecidableEq U] [DecidableEq C]

/-- A pure wave function, flattened in the product basis. -/
def ket (X : Mat U C) : Mat (U × C) Unit := Matrix.of fun p _ => X p.1 p.2

/-- The full pure-state density matrix. -/
def dm (X : Mat U C) : Op (U × C) := ket X * (ket X)ᴴ

/-- Normalization of a trace-preserving channel on a physical input space. -/
def TP (K : J → Mat V U) : Prop := (∑ j, (K j)ᴴ * K j) = 1

/-- Channel action on a density matrix. -/
def operate (K : J → Mat V U) (ρ : Op U) : Op V :=
  ∑ j, K j * ρ * (K j)ᴴ

end Physical

section Direct
variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype F] [Fintype G] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Physical, untransposed factors for all three parties. -/
def triK (R : J → Mat F A) (W : J → Mat G B) (H : J → Mat D C) (j : J) :
    Mat ((F × G) × D) ((A × B) × C) :=
  (R j ⊗ₖ W j) ⊗ₖ H j

def ChannelBound (X : Mat (A × B) C) (Y : Mat (F × G) D) (r : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (R : J → Mat F A) (W : J → Mat G B) (H : J → Mat D C),
    TP (triK R W H) → tr (dm Y * operate (triK R W H) (dm X)) ≤ r

end Direct

section Gifts
variable {A B C D F G E L M J : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype F] [Fintype G] [Fintype J] [Fintype E] [Fintype L] [Fintype M]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq E] [DecidableEq L] [DecidableEq M]

/-- The input order is original state, then assistance. Each laboratory
has arbitrary joint access to its original and additional registers. -/
def extendedK (R : J → Mat F (A × E)) (W : J → Mat G (B × L)) (H : J → Mat D (C × M))
    (j : J) : Mat ((F × G) × D) (((A × B) × C) × ((E × L) × M)) :=
  (triK R W H j).submatrix id fun p =>
    (((p.1.1.1,p.2.1.1),(p.1.1.2,p.2.1.2)),(p.1.2,p.2.2))

/-- Squared fidelity with any (possibly mixed, entangled) extra input of
total Hilbert dimension at most b. -/
def AssistedBound (X : Mat (A × B) C) (Y : Mat (F × G) D) (b r : ℝ) : Prop :=
  ∀ (E L M : Type) [Fintype E] [Fintype L] [Fintype M]
    [DecidableEq E] [DecidableEq L] [DecidableEq M],
    (Fintype.card ((E × L) × M) : ℝ) ≤ b →
    ∀ σ : Op ((E × L) × M), σ.PosSemidef → tr σ = 1 →
    ∀ (J : Type) [Fintype J] (R : J → Mat F (A × E)) (W : J → Mat G (B × L))
      (H : J → Mat D (C × M)), TP (extendedK R W H) →
      tr (dm Y * operate (extendedK R W H) (dm X ⊗ₖ σ)) ≤ r

end Gifts

section Robust

variable {A B C D F G : ℕ → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

/-- A single positive exponent works both for fidelity decay and for
the permitted growth of the ancillary Hilbert-space dimension. -/
def RobustDecay (X : ∀ n, Mat (A n × B n) (C n))
    (Y : ∀ n, Mat (F n × G n) (D n)) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
    ChannelBound (X n) (Y n) ((2:ℝ)^(-γ*n)) ∧
    AssistedBound (X n) (Y n) ((2:ℝ)^(γ*n)) ((2:ℝ)^(-γ*n))

end Robust

end MREGS
end

/-! ## Proof of the strong converse -/

set_option linter.unusedSectionVars false

/-! ## 1. Finite-dimensional complex matrices and Hilbert–Schmidt estimates -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {U V C E J : Type} [Fintype U] [Fintype V] [Fintype C] [Fintype E] [Fintype J]

lemma sum_Re (a : U → ℂ) : (∑ x, a x).re = ∑ x, (a x).re :=
  map_sum Complex.reAddGroupHom a Finset.univ

lemma tr_sum (x : J → Op U) : tr (∑ j, x j) = ∑ j, tr (x j) := by
  simp only [tr, trace_sum, sum_Re]

lemma tr_smul (r : ℝ) (X : Op U) : tr (r • X) = r * tr X := by
  simp [tr, trace_smul, Complex.real_smul]

lemma tr_comm (A : Mat U V) (B : Mat V U) : tr (A * B) = tr (B * A) := by
  rw [tr, trace_mul_comm, tr]

lemma tr_cycle (A : Mat U V) (B : Mat V C) (D : Mat C U) :
    tr (A * B * D) = tr (D * A * B) := by rw [tr, trace_mul_cycle, tr]

lemma tr_pos {S : Op U} (hS : S.PosSemidef) : 0 ≤ tr S :=
  (Complex.nonneg_iff.mp hS.trace_nonneg).1

lemma factor {S : Op U} (hS : S.PosSemidef) : ∃ X : Op U, S = Xᴴ * X := by
  classical
  simpa only [Matrix.star_eq_conjTranspose] using
    (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg)

lemma tr_mono {S T : Op U} (h : S ≤ T) : tr S ≤ tr T := by
  have w := tr_pos (Matrix.le_iff.mp h)
  simpa only [tr, trace_sub, Complex.sub_re, sub_nonneg] using w

lemma tr_mul_pos {S T : Op U} (hS : S.PosSemidef) (hT : T.PosSemidef) : 0 ≤ tr (S*T) := by
  obtain ⟨X, rfl⟩ := factor hT
  rw [← Matrix.mul_assoc,tr_cycle,Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact tr_pos (hS.mul_mul_conjTranspose_same X)

lemma tr_mul_mono {S T W : Op U} (h : S ≤ T) (hW : W.PosSemidef) :
    tr (W * S) ≤ tr (W * T) := by
  have p := tr_mul_pos hW (Matrix.le_iff.mp h)
  simpa only [Matrix.mul_sub, tr, trace_sub, Complex.sub_re, sub_nonneg] using p

lemma hs_nonneg (X : Mat U C) : 0 ≤ hs X := tr_pos (posSemidef_self_mul_conjTranspose X)

lemma hs_gram (X : Mat U C) : tr (Xᴴ*X) = hs X := tr_comm _ _

lemma hs_coord (X : Mat U C) : hs X = ∑ p : U × C, ‖X p.1 p.2‖^2 := by
  simp only [hs, tr, trace, diag_apply, mul_apply, conjTranspose_apply, sum_Re,
    Fintype.sum_prod_type, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

lemma hs_cauchy (X : Mat U C) (W : Mat C U) : ‖trace (X*W)‖^2 ≤ hs X * hs W := by
  rw [hs_coord X, hs_coord W]
  have hW : (∑ p : C × U, ‖W p.1 p.2‖^2) = ∑ p : U × C, ‖W p.2 p.1‖^2 := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hW]
  have e : trace (X*W) = ∑ p : U × C, X p.1 p.2 * W p.2 p.1 := by
    simp only [trace, diag_apply, mul_apply, Fintype.sum_prod_type]
  rw [e]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma hs_inner_cauchy (X Y : Mat U C) :
    ‖trace (Yᴴ*X)‖^2 ≤ hs X * hs Y := by
  rw [trace_mul_comm]
  simpa only [hs,conjTranspose_conjTranspose,tr_comm (Yᴴ) Y] using hs_cauchy X Yᴴ

end MREGS
end

/-! ## 2. Kraus completeness, partial transpose and the finite-copy transfer bound -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {U V C E J : Type} [Fintype U] [Fintype V] [Fintype C] [Fintype E] [Fintype J]

variable [DecidableEq U] [DecidableEq V] [DecidableEq C] [DecidableEq E]
lemma hs_adj (X : Mat U C) : hs Xᴴ = hs X := by
  unfold hs
  rw [conjTranspose_conjTranspose,tr_comm]

lemma hs_left (A : Mat V U) (X : Mat U C) :
    hs (A * X) = tr (Aᴴ * A * (X * Xᴴ)) := by
  unfold hs
  rw [conjTranspose_mul, ← Matrix.mul_assoc, tr_cycle]
  simp only [Matrix.mul_assoc]

lemma hs_right (A : Mat V U) (X : Mat U C) :
    hs (A * X) = tr ((X * Xᴴ) * (Aᴴ * A)) := by
  rw [hs_left, tr_comm]

lemma hs_sandwich (A : Mat V U) (X : Mat U C) :
    hs (A * X) = tr (A * (X * Xᴴ) * Aᴴ) := by
  unfold hs
  simp only [conjTranspose_mul, Matrix.mul_assoc]

lemma hs_contract (A : Mat V U) (X : Mat U C) {b : ℝ}
    (ha : Aᴴ * A ≤ b • (1 : Op U)) : hs (A * X) ≤ b * hs X := by
  rw [hs_right]
  apply le_trans (tr_mul_mono ha (posSemidef_self_mul_conjTranspose _))
  rw [Matrix.mul_smul,Matrix.mul_one,tr_smul]; exact le_rfl

lemma hs_contract' (A : Mat V U) (X : Mat U C) {b : ℝ}
    (hx : X * Xᴴ ≤ b • (1 : Op U)) : hs (A * X) ≤ b * hs A := by
  rw [hs_left]
  apply le_trans (tr_mul_mono hx (posSemidef_conjTranspose_mul_self A))
  rw [Matrix.mul_smul,Matrix.mul_one,tr_smul,hs_gram]

lemma hsX (D : Mat V U) (A : Op V) (X : Mat U C) :
    hs (A * (D * X)) = tr (Dᴴ * (Aᴴ * A) * D * (X * Xᴴ)) := by
  rw [← Matrix.mul_assoc, hs_left,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma hsY (Y : Mat V E) (L : Mat C E) (A : Op V) {b : ℝ}
    (hY : Yᴴ * Y ≤ b • (1 : Op E)) (ha : Aᴴ * A ≤ 1) :
    hs (L * Yᴴ * Aᴴ) ≤ b * hs L := by
  have h : Aᴴ * Aᴴᴴ ≤ (1:ℝ) • (1 : Op V) := by simpa using ha
  have h' : Yᴴ * Yᴴᴴ ≤ b • (1 : Op E) := by simpa using hY
  exact le_trans (hs_contract' _ _ h) (by rw [one_mul]; exact hs_contract' _ _ h')

lemma transfer_branch (D : Mat V U) (L : Mat C E) (X : Mat U C) (Y : Mat V E)
    (T : Op V) (hT : T.PosSemidef) (hbT : T ≤ 1)
    {b : ℝ} (hY : Yᴴ * Y ≤ b • (1 : Op E)) {S : Op U}
    (hS : tr (Dᴴ * T * D * (X * Xᴴ)) ≤ tr (Dᴴ * T * D * S)) :
    ‖trace (Yᴴ * T * (D * X) * L)‖^2 ≤ tr (Dᴴ * T * D * S) * (b * hs L) := by
  obtain ⟨A,rfl⟩ := factor hT
  have eq : trace (Yᴴ * (Aᴴ * A) * (D * X) * L) =
      trace (A * (D * X) * (L * Yᴴ * Aᴴ)) := by
    rw [trace_mul_comm (Yᴴ * _ * _) L, trace_mul_comm (A * (D * X))]
    simp only [Matrix.mul_assoc]
  rw [eq]
  have hs' : hs (A * (D * X)) ≤ tr (Dᴴ * (Aᴴ * A) * D * S) := by
    rw [hsX]; exact hS
  exact (hs_cauchy _ _).trans
    (mul_le_mul hs' (hsY Y L A hY hbT) (hs_nonneg _) (le_trans (hs_nonneg _) hs'))

/-- Right-acting branch matrices are the plain transposes of the operators at C.
This is the ordinary Kraus completeness identity, entry by entry. -/
def Complete (D : J → Mat V U) (L : J → Mat C E) : Prop :=
  ∀ u v c d, ∑ j, ((D j)ᴴ * D j) u v * (L j * (L j)ᴴ) c d =
        (1 : Op U) u v * (1 : Op C) c d

lemma Complete.apply {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (X : Mat U C) : ∑ j, ((D j)ᴴ * D j) * X * (L j * (L j)ᴴ) = X := by
  ext u d
  simp only [Matrix.sum_apply, Matrix.mul_apply (M := _ * X), Matrix.mul_apply (N := X), Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  simp_rw [mul_right_comm (_ : ℂ) (X _ _), ← Finset.sum_mul, h u _ _ d]
  simp [Matrix.one_apply]

lemma Complete.hs {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (X : Mat U C) : ∑ j, MREGS.hs (D j * X * L j) = MREGS.hs X := by
  have hh (A : Mat V U) (B : Mat C E) :
      MREGS.hs (A * X * B) = tr (Xᴴ * (Aᴴ * A * X * (B * Bᴴ))) := by
    rw [hs_right,conjTranspose_mul,tr_comm]
    simp only [Matrix.mul_assoc]
  simp_rw [hh]
  rw [← tr_sum, ← Matrix.mul_sum, h.apply, hs_gram]

lemma Complete.compress {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (P : Op C) : ∑ j, (trace (Pᴴ * P * (L j * (L j)ᴴ))) • ((D j)ᴴ * D j) =
      (trace (Pᴴ * P)) • (1 : Op U) := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply,
    Matrix.mul_apply (M := Pᴴ * P), Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  have reorder (a b c : ℂ) : a * b * c = (c * b) * a := by ring
  simp_rw [reorder ((Pᴴ * P) _ _), ← Finset.sum_mul, h u v]
  simp [Matrix.one_apply]

lemma tr_hs (X : Mat U C) : trace (Xᴴ * X) = (hs X : ℂ) := by
  have t := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).2
  apply Complex.ext
  · exact (hs_gram X)
  · exact t.symm

lemma Complete.mass {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (P : Op C) (S : Op U) :
    ∑ j, MREGS.hs (P * L j) * tr ((D j)ᴴ * D j * S) = MREGS.hs P * tr S := by
  have main := h.compress P
  have hh (X : Mat C E) : trace (Pᴴ * P * (X * Xᴴ)) = (MREGS.hs (P * X) : ℂ) := by
    rw [← tr_hs,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  simp_rw [hh,tr_hs P] at main
  have emain := congrArg (fun Z : Op U => tr (Z * S)) main
  simp only [Matrix.sum_mul, Matrix.smul_mul, tr_sum, Matrix.one_mul] at emain
  simpa [tr,trace_smul] using emain

/-- Unnormalized vector of branch amplitudes; its squared Euclidean norm is target fidelity. -/
def amp (D : J → Mat V U) (L : J → Mat C E) (X : Mat U C) (Y : Mat V E) :
    EuclideanSpace ℂ J := WithLp.toLp 2 (fun j => trace (Yᴴ * (D j * X * L j)))

lemma amp_sq (D : J → Mat V U) (L : J → Mat C E) (X : Mat U C) (Y : Mat V E) :
    ‖amp D L X Y‖ ^ 2 = ∑ j, ‖trace (Yᴴ * (D j * X * L j))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

lemma amp_bound {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (X : Mat U C) (Y : Mat V E) :
    ‖amp D L X Y‖^2 ≤ hs X * hs Y := by
  rw [amp_sq]
  apply le_trans (Finset.sum_le_sum (fun j _ => hs_inner_cauchy (D j * X * L j) Y))
  rw [← Finset.sum_mul, h.hs X]

lemma amp_sub_left (D : J → Mat V U) (L : J → Mat C E) (X X' : Mat U C) (Y : Mat V E) :
    amp D L (X-X') Y = amp D L X Y - amp D L X' Y := by
  ext j
  simp [amp, Matrix.mul_sub, Matrix.sub_mul]

lemma amp_sub_right (D : J → Mat V U) (L : J → Mat C E) (X : Mat U C) (Y Y' : Mat V E) :
    amp D L X (Y-Y') = amp D L X Y - amp D L X Y' := by
  ext j
  simp [amp, Matrix.sub_mul]

/-- Squared overlap after compressing the input and applying an output test. -/
theorem transfer_compressed {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (P : Op C) (X : Mat U C) (hP : X * P = X) (Y : Mat V E)
    (T : Op V) (hT : T.PosSemidef) (hbT : T ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hY : Yᴴ * Y ≤ b • (1 : Op E)) (S : Op U)
    (hS : ∀ j, tr ((D j)ᴴ * T * D j * (X * Xᴴ)) ≤ tr ((D j)ᴴ * T * D j * S))
    {p : ℝ} (hp : ∀ j, tr ((D j)ᴴ * T * D j * S) ≤ p * tr ((D j)ᴴ * D j * S)) :
    ‖amp D L X (T*Y)‖^2 ≤ hs P * b * tr S * p := by
  rw [amp_sq]
  have hab (j : J) :
      ‖trace ((T*Y)ᴴ * (D j * X * L j))‖ ^ 2 ≤
      (hs (P * L j) * tr ((D j)ᴴ * D j * S)) * (b*p) := by
    have eh : (T*Y)ᴴ * (D j * X * L j) = Yᴴ * T * (D j * X) * (P * L j) := by
      rw [conjTranspose_mul,hT.isHermitian.eq]
      simp only [← Matrix.mul_assoc]
      simp only [Matrix.mul_assoc _ X P, hP]
    rw [eh]
    apply le_trans (transfer_branch (D j) (P * L j) X Y T hT hbT hY (hS j))
    apply le_trans (mul_le_mul_of_nonneg_right (hp j) (mul_nonneg hb (hs_nonneg _)))
    exact le_of_eq (by ring)
  apply le_trans (Finset.sum_le_sum (fun j _ => hab j))
  rw [← Finset.sum_mul,h.mass P S]
  exact le_of_eq (by ring)

lemma hs_cut {P : Op C} (hp : P.IsHermitian) (hp2 : P * P = P) (X : Mat U C) :
    X * P * (X * P)ᴴ ≤ X * Xᴴ := by
  have h := posSemidef_self_mul_conjTranspose (X * (1 - P))
  rw [Matrix.le_iff]
  have e : X * Xᴴ - X * P * (X * P)ᴴ = X * (1 - P) * (X * (1 - P))ᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hp.eq]
    have id : (1-P) * (1-P) = 1-P := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hp2,sub_self,sub_zero]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc X P P, hp2,
      Matrix.mul_assoc X (1-P) (1-P),id,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  rw [e]; exact h

lemma hs_cut_le {P : Op C} (hp : P.IsHermitian) (hp2 : P * P = P) (X : Mat U C) :
    hs (X * P) ≤ hs X := tr_mono (hs_cut hp hp2 X)

lemma effect_sq {T : Op V} (hT : T.PosSemidef) (hbT : T ≤ 1) : T*T ≤ T := by
    classical
    let A := CFC.sqrt T
    have hc : Aᴴ = A := (CFC.sqrt_nonneg T).posSemidef.isHermitian.eq
    have ha : A * A = T := CFC.sqrt_mul_sqrt_self T hT.nonneg
    have h2 := (Matrix.le_iff.mp hbT).mul_mul_conjTranspose_same A
    have h3 : A*T*A=T*T := by rw [← ha,← Matrix.mul_assoc,Matrix.mul_assoc (A*A) A A]
    rw [hc,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,ha,h3] at h2
    exact Matrix.le_iff.mpr h2

lemma hs_test_loss (T : Op V) (hT : T.PosSemidef) (hbT : T ≤ 1) (Y : Mat V E) :
    hs (Y - T * Y) ≤ hs Y - tr (T * (Y * Yᴴ)) := by
  have ht2 := effect_sq hT hbT
  have ht : (1-T)ᴴ * (1-T) ≤ 1-T := by
    rw [conjTranspose_sub,conjTranspose_one,hT.isHermitian.eq,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul]
    exact sub_le_self _ (sub_nonneg.mpr ht2)
  have h := tr_mul_mono ht (posSemidef_self_mul_conjTranspose Y)
  rw [show Y - T * Y = (1-T)*Y by rw [Matrix.sub_mul,Matrix.one_mul]]
  rw [hs_right]
  apply h.trans
  rw [Matrix.mul_sub,Matrix.mul_one,tr_comm T (Y*Yᴴ)]
  simp [tr,hs]

lemma amp_norm_le {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (X : Mat U C) (Y : Mat V E) {a : ℝ} (ha : hs X * hs Y ≤ a) :
    ‖amp D L X Y‖ ≤ Real.sqrt a := by
  exact (Real.le_sqrt_of_sq_le ((amp_bound h X Y).trans ha))

lemma amp_smooth {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (X X' : Mat U C) (Y Y' Y'' : Mat V E) (hX : hs X ≤ 1) (hY : hs Y'' ≤ 1) :
    ‖amp D L X Y‖ ≤ Real.sqrt (hs (X-X')) + Real.sqrt (hs (Y-Y')) +
      Real.sqrt (hs (Y'-Y'')) + ‖amp D L X' Y''‖ := by
  have e : amp D L X Y = amp D L (X-X') Y'' + amp D L X (Y-Y') +
      amp D L X (Y'-Y'') + amp D L X' Y'' := by
    rw [amp_sub_left, amp_sub_right,amp_sub_right]
    abel
  conv_lhs => rw [e]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ le_rfl
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · exact amp_norm_le h _ _ (mul_le_of_le_one_right (hs_nonneg _) hY)
  · exact amp_norm_le h _ _ (mul_le_of_le_one_left (hs_nonneg _) hX)
  · exact amp_norm_le h _ _ (mul_le_of_le_one_left (hs_nonneg _) hX)

lemma hs_contraction {T : Op V} (hT : T.PosSemidef) (ht : T ≤ 1)
    (Y : Mat V E) : hs (T*Y) ≤ hs Y := by
  have ha : Tᴴ * T ≤ (1 : ℝ) • (1 : Op V) := by
    rw [hT.isHermitian.eq,one_smul]; exact (effect_sq hT ht).trans ht
  simpa using hs_contract T Y ha

lemma transfer_test {D : J → Mat V U} {L : J → Mat C E} (h : Complete D L)
    (X : Mat U C) (Y : Mat V E) (hX : hs X = 1) (hV : hs Y = 1)
    (P : Op C) (hP : P.IsHermitian) (hP2 : P * P = P)
    (Q : Op E) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (T : Op V) (hT : T.PosSemidef) (hbT : T ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hY : (Y*Q)ᴴ * (Y*Q) ≤ b • (1 : Op E)) (S : Op U)
    (hS : ∀ j, tr ((D j)ᴴ * T * D j * (X * Xᴴ)) ≤ tr ((D j)ᴴ * T * D j * S))
    {p : ℝ} (hp : ∀ j, tr ((D j)ᴴ * T * D j * S) ≤ p * tr ((D j)ᴴ * D j * S)) :
    ‖amp D L X Y‖ ≤ Real.sqrt (hs (X-X*P)) + Real.sqrt (1 - tr (T * (Y * Yᴴ))) +
      Real.sqrt (hs (Y-Y*Q)) + Real.sqrt (hs P * b * tr S * p) := by
  have hY' : hs (T * (Y * Q)) ≤ 1 :=
    (hs_contraction hT hbT _).trans ((hs_cut_le hQ hQ2 Y).trans_eq hV)
  apply le_trans (amp_smooth h X (X*P) Y (T*Y) (T*(Y*Q)) hX.le hY')
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · apply Real.sqrt_le_sqrt
    simpa only [hV] using hs_test_loss T hT hbT Y
  · apply Real.sqrt_le_sqrt
    rw [← Matrix.mul_sub]
    exact hs_contraction hT hbT _
  · apply Real.le_sqrt_of_sq_le
    refine transfer_compressed h P (X*P) ?_ (Y*Q) T hT hbT hb hY S ?_ hp
    · rw [Matrix.mul_assoc,hP2]
    · intro j
      exact (tr_mul_mono (hs_cut hP hP2 X) (hT.conjTranspose_mul_mul_same (D j))).trans (hS j)

variable {A B F G : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype G]
/-- Transposition on the B laboratory in the fixed product basis. -/
def pt (S : Op (A × B)) : Op (A × B) :=
  Matrix.of fun i j => S (i.1,j.2) (j.1,i.2)

lemma pt_trace (S T : Op (A × B)) : tr (pt S * pt T) = tr (S*T) := by
  simp only [tr, trace, diag_apply, mul_apply, pt, of_apply, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

lemma pt_pullback (S : Op (F × G)) (R : Mat F A) (W : Mat G B) :
    pt ((R ⊗ₖ W)ᴴ * S * (R ⊗ₖ W)) =
      (R ⊗ₖ W.map star)ᴴ * pt S * (R ⊗ₖ W.map star) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pt, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul,
    conjTranspose_apply,kroneckerMap_apply, Matrix.map_apply, star_mul,star_star]
  apply Finset.sum_congr rfl
  intro f _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f' _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro g' _
  ring

/-- Finite sums of positive products, before normalization. -/
inductive Sep : Op (A × B) → Prop
| prod {S : Op A} {T : Op B} (hS : S.PosSemidef) (hT : T.PosSemidef) : Sep (S ⊗ₖ T)
| add {S T} (hS : Sep S) (hT : Sep T) : Sep (S+T)

lemma Sep.psd {S : Op (A × B)} (h : Sep S) : S.PosSemidef := by
  induction h with
  | prod hs ht => exact hs.kronecker ht
  | add _ _ hs ht => exact hs.add ht

lemma Sep.push {S : Op (A × B)} (h : Sep S) (R : Mat F A) (W : Mat G B) :
    Sep ((R ⊗ₖ W) * S * (R ⊗ₖ W)ᴴ) := by
  induction h with
  | prod hs ht =>
    rw [conjTranspose_kronecker,← mul_kronecker_mul, ← mul_kronecker_mul]
    exact Sep.prod (hs.mul_mul_conjTranspose_same R) (ht.mul_mul_conjTranspose_same W)
  | add _ _ hs ht =>
    rw [Matrix.mul_add,Matrix.add_mul]
    exact Sep.add hs ht

lemma tr_cov (D : Mat V U) (T : Op V) (S : Op U) :
    tr (Dᴴ * T * D * S) = tr (T * (D * S * Dᴴ)) := by
  simp only [Matrix.mul_assoc]
  rw [tr_comm Dᴴ]
  simp only [Matrix.mul_assoc]

lemma tr_input (D : Mat V U) (S : Op U) :
    tr (Dᴴ * D * S) = tr (D * S * Dᴴ) := by
  rw [Matrix.mul_assoc, tr_comm Dᴴ]

def AcceptBound (T : Op (F × G)) (p : ℝ) : Prop :=
  ∀ S : Op (F × G), Sep S → tr (T*S) ≤ p * tr S

lemma trace_bound_sep {S : Op (A × B)} (hs : Sep S) {T : Op (F × G)}
    {p : ℝ} (ht : AcceptBound T p) (R : Mat F A) (W : Mat G B) :
    tr ((R ⊗ₖ W)ᴴ * T * (R ⊗ₖ W) * S) ≤ p * tr ((R ⊗ₖ W)ᴴ * (R ⊗ₖ W) * S) := by
  classical
  have h := ht _ (hs.push R W)
  rw [tr_cov, tr_input]
  exact h

lemma trace_bound_pt {S ρ : Op (A × B)} {T : Op (F × G)}
    (h : pt ρ ≤ pt S) (ht : (pt T).PosSemidef) (R : Mat F A) (W : Mat G B) :
    tr ((R ⊗ₖ W)ᴴ * T * (R ⊗ₖ W) * ρ) ≤ tr ((R ⊗ₖ W)ᴴ * T * (R ⊗ₖ W) * S) := by
  have h1 : (pt ((R ⊗ₖ W)ᴴ * T * (R ⊗ₖ W))).PosSemidef := by
    rw [pt_pullback]
    exact ht.conjTranspose_mul_mul_same _
  simpa only [pt_trace] using tr_mul_mono h h1

variable [DecidableEq A] [DecidableEq B] [DecidableEq F] [DecidableEq G]

/-- The finite-copy test-transfer inequality for an arbitrary trace-preserving
channel with a finite list of product Kraus operators. The entries of L are
transposes of the C-laboratory's Kraus factors. P,Q are orthogonal projections
on the dual input/output C spaces (complex conjugates of the physical ones).
The trace of P is its rank. No normalization is required for the majorant S. -/
theorem separable_transfer (R : J → Mat F A) (W : J → Mat G B) (L : J → Mat C E)
    (h : Complete (fun j => R j ⊗ₖ W j) L)
    (X : Mat (A × B) C) (Y : Mat (F × G) E) (hX : hs X = 1) (hV : hs Y = 1)
    (P : Op C) (hP : P.IsHermitian) (hP2 : P * P = P)
    (Q : Op E) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (T : Op (F × G)) (hT : T.PosSemidef) (hbT : T ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hY : (Y*Q)ᴴ * (Y*Q) ≤ b • (1 : Op E))
    (S : Op (A × B)) (hsS : Sep S)
    (hS : X*Xᴴ ≤ S ∨ pt (X*Xᴴ) ≤ pt S ∧ (pt T).PosSemidef)
    {p : ℝ} (hp : AcceptBound T p) :
    ‖amp (fun j => R j ⊗ₖ W j) L X Y‖ ≤ Real.sqrt (hs (X-X*P)) +
      Real.sqrt (1 - tr (T * (Y * Yᴴ))) + Real.sqrt (hs (Y-Y*Q)) +
      Real.sqrt (tr P * b * tr S * p) := by
  have e : hs P = tr P := by unfold hs; rw [hP.eq,hP2]
  rw [← e]
  apply transfer_test h X Y hX hV P hP hP2 Q hQ hQ2 T hT hbT hb hY S
  · intro j
    rcases hS with h1 | ⟨h1,h2⟩
    · exact tr_mul_mono h1 (hT.conjTranspose_mul_mul_same _)
    · exact trace_bound_pt h1 h2 (R j) (W j)
  · intro j
    exact trace_bound_sep hsS hp (R j) (W j)

/-- No-test variant: it is unnecessary for the input marginal to be separable. -/
theorem pure_split_transfer {D : J → Mat V U} {L : J → Mat C E}
    (h : Complete D L) (X : Mat U C) (Y : Mat V E) (hX : hs X = 1) (hV : hs Y = 1)
    (P : Op C) (hP : P.IsHermitian) (hP2 : P * P = P)
    (Q : Op E) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    {b : ℝ} (hb : 0 ≤ b) (hY : (Y*Q)ᴴ * (Y*Q) ≤ b • (1 : Op E)) :
    ‖amp D L X Y‖ ≤ Real.sqrt (hs (X-X*P)) + Real.sqrt (hs (Y-Y*Q)) +
      Real.sqrt (tr P * b) := by
  have e : hs P = tr P := by unfold hs; rw [hP.eq,hP2]
  have h1 := transfer_test h X Y hX hV P hP hP2 Q hQ hQ2 1
    (Matrix.PosSemidef.one) le_rfl hb hY (X*Xᴴ) (fun _ => le_rfl)
    (p := 1) (by simp)
  have e1 : tr (Y * Yᴴ) = 1 := hV
  have e2 : tr (X * Xᴴ) = 1 := hX
  simpa only [Matrix.one_mul,e,e1,e2,sub_self,Real.sqrt_zero,add_zero,mul_one] using h1

end MREGS
end

/-! ## 3. Grouped products over arbitrary finite families of local registers -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS
section Tensor

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C D F G : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

/-- Tensor of bipartite operators, with each laboratory's registers grouped. -/
def bk (X : ∀ i, Op (A i × B i)) : Op (Ax A × Ax B) :=
  (kron X).submatrix (weave A B) (weave A B)

lemma kron_mul (X : ∀ i, Mat (A i) (B i)) (Y : ∀ i, Mat (B i) (C i)) :
    kron X * kron Y = kron (fun i => X i * Y i) := by
  ext x y
  simp only [kron, of_apply, mul_apply, Finset.prod_mul_distrib, Fintype.prod_sum]

lemma kron_adj (X : ∀ i, Mat (A i) (B i)) :
    (kron X)ᴴ = kron (fun i => (X i)ᴴ) := by
  ext x y
  simp [kron]

lemma kron_one (A : I → Type) [∀ i, DecidableEq (A i)] :
    kron (fun i => (1 : Op (A i))) = 1 := by
  ext x y
  simp only [kron, of_apply, one_apply, Fintype.prod_ite_zero, Finset.prod_const_one]
  simp only [funext_iff]

lemma kron_trace (X : ∀ i, Op (A i)) :
    trace (kron X) = ∏ i, trace (X i) := by
  simp only [trace, diag_apply,kron,of_apply,Fintype.prod_sum]

lemma kron_pos {X : ∀ i, Op (A i)} (h : ∀ i, (X i).PosSemidef) :
    (kron X).PosSemidef := by
  choose V hV using (fun i => factor (h i))
  rw [show X = (fun i => (V i)ᴴ * V i) from funext hV, ← kron_mul, ← kron_adj]
  exact posSemidef_conjTranspose_mul_self _

lemma kron_sum {J : I → Type} [∀ i, Fintype (J i)] (X : ∀ i, J i → Mat (A i) (B i)) :
    kron (fun i => ∑ j, X i j) = ∑ js : Ax J, kron (fun i => X i (js i)) := by
  ext x y
  simp only [kron, of_apply, Matrix.sum_apply,Fintype.prod_sum]

lemma kron_smul (c : I → ℝ) (X : ∀ i, Mat (A i) (B i)) :
    kron (fun i => c i • X i) = (∏ i, c i) • kron X := by
  ext x y
  simp only [kron,of_apply, Matrix.smul_apply, Complex.real_smul,
    Finset.prod_mul_distrib,Complex.ofReal_prod]

lemma gram_left (X : ∀ i, Mat (A i × B i) (C i)) :
    tk X * (tk X)ᴴ = bk (fun i => X i * (X i)ᴴ) := by
  unfold tk bk
  rw [conjTranspose_submatrix]
  erw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl (Ax C)) _, kron_adj, kron_mul]

lemma gram_right (X : ∀ i, Mat (A i × B i) (C i)) :
    (tk X)ᴴ * tk X = kron (fun i => (X i)ᴴ * X i) := by
  unfold tk
  rw [conjTranspose_submatrix,Matrix.submatrix_mul_equiv,kron_adj,kron_mul]
  rfl

lemma pt_bk (X : ∀ i, Op (A i × B i)) : pt (bk X) = bk (fun i => pt (X i)) := rfl

lemma kron_add (X Y : ∀ i, Mat (A i) (B i)) :
    kron (fun i => X i + Y i) =
      ∑ f : I → Bool, kron (fun i => if f i then X i else Y i) := by
  have h := kron_sum (fun i (b : Bool) => if b then X i else Y i)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  exact h

lemma kron_le {X Y : ∀ i, Op (A i)} (hx : ∀ i, (X i).PosSemidef)
    (h : ∀ i, X i ≤ Y i) : kron X ≤ kron Y := by
  have he := kron_add X (fun i => Y i - X i)
  simp only [add_sub_cancel] at he
  rw [he]
  have hh (f : I → Bool) (_hf : f ∈ Finset.univ) :
      0 ≤ kron (fun i => if f i then X i else Y i - X i) := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    apply kron_pos
    intro i
    split
    · exact hx i
    · exact Matrix.le_iff.mp (h i)
  have h' := Finset.single_le_sum hh (Finset.mem_univ (fun _ : I => true))
  simp only [ite_true] at h'
  exact h'

lemma bk_pos {X : ∀ i, Op (A i × B i)} (h : ∀ i, (X i).PosSemidef) : (bk X).PosSemidef :=
  (kron_pos h).submatrix _

lemma bk_le {X Y : ∀ i, Op (A i × B i)} (hx : ∀ i, (X i).PosSemidef)
    (h : ∀ i, X i ≤ Y i) : bk X ≤ bk Y := (Matrix.le_iff.mp (kron_le hx h)).submatrix _

lemma bk_one (A B : I → Type) [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] :
    bk (fun i => (1 : Op (A i × B i))) = 1 := by
  rw [bk,kron_one,Matrix.submatrix_one_equiv]

lemma bk_mul (X Y : ∀ i, Op (A i × B i)) :
    bk X * bk Y = bk (fun i => X i * Y i) := by
  unfold bk
  rw [Matrix.submatrix_mul_equiv,kron_mul]

lemma bk_adj (X : ∀ i, Op (A i × B i)) : (bk X)ᴴ = bk (fun i => (X i)ᴴ) := by
  rw [bk,conjTranspose_submatrix,kron_adj]; rfl

lemma bk_trace (X : ∀ i, Op (A i × B i)) :
    trace (bk X) = ∏ i, trace (X i) := by
  rw [← kron_trace]
  exact (weave A B).sum_comp (fun k => kron X k k)

lemma bk_sum {J : I → Type} [∀ i, Fintype (J i)] (X : ∀ i, J i → Op (A i × B i)) :
    bk (fun i => ∑ j, X i j) = ∑ js : Ax J, bk (fun i => X i (js i)) := by
  unfold bk
  rw [kron_sum]
  ext
  simp only [Matrix.sum_apply,submatrix_apply]

lemma bk_prod (X : ∀ i, Op (A i)) (Y : ∀ i, Op (B i)) :
    bk (fun i => X i ⊗ₖ Y i) = kron X ⊗ₖ kron Y := by
  ext x y
  simp only [bk,kron,submatrix_apply,of_apply,kroneckerMap_apply,Finset.prod_mul_distrib,weave]
  rfl

lemma trace_re_eq {U : Type} [Fintype U] {X : Op U} (h : X.IsHermitian) :
    trace X = (tr X : ℂ) := by
  have hh := congrArg trace h.eq
  rw [trace_conjTranspose,Complex.star_def] at hh
  apply Complex.ext
  · rfl
  · have h' := congrArg Complex.im hh
    simp only [Complex.conj_im] at h'
    rw [Complex.ofReal_im]; linarith

lemma trace_pos_re {U : Type} [Fintype U] {X : Op U} (h : X.PosSemidef) :
    trace X = (tr X : ℂ) := trace_re_eq h.isHermitian

lemma bk_tr {X : ∀ i, Op (A i × B i)} (h : ∀ i, (X i).PosSemidef) :
    tr (bk X) = ∏ i, tr (X i) := by
  unfold tr
  rw [bk_trace]
  simp_rw [fun i => trace_pos_re (h i)]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]
  rfl

lemma tk_norm (X : ∀ i, Mat (A i × B i) (C i)) :
    hs (tk X) = ∏ i, hs (X i) := by
  unfold hs
  rw [gram_left, bk_tr (fun _ => posSemidef_self_mul_conjTranspose _)]

end Tensor

section SepSums
variable {A B U V J : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]
lemma sep_zero : Sep (0 : Op (A × B)) := by
  simpa using (Sep.prod (S := (0 : Op A)) (T := (0 : Op B))
    Matrix.PosSemidef.zero Matrix.PosSemidef.zero)

lemma sep_one : Sep (1 : Op (A × B)) := by
  simpa using (Sep.prod (S := (1 : Op A)) (T := (1 : Op B))
    Matrix.PosSemidef.one Matrix.PosSemidef.one)

lemma Sep.smul {S : Op (A × B)} (h : Sep S) {r : ℝ} (hr : 0 ≤ r) : Sep (r • S) := by
  induction h with
  | prod hs ht =>
    rw [← Matrix.smul_kronecker]
    exact .prod (hs.smul hr) ht
  | add _ _ hu hv => rw [smul_add]; exact .add hu hv

lemma Sep.sum {X : J → Op (A × B)} (h : ∀ j, Sep (X j)) : Sep (∑ j, X j) := by
  classical
  apply Finset.sum_induction X Sep (fun _ _ => Sep.add) sep_zero
  exact fun j _ => h j

lemma Sep.pt_pos {S : Op (A × B)} (h : Sep S) : (pt S).PosSemidef := by
  induction h with
  | prod hs ht => exact hs.kronecker ht.transpose
  | add _ _ hu hv => exact hu.add hv

lemma Sep.exists_sum {S : Op (A × B)} (h : Sep S) :
    ∃ (K : Type) (_ : Fintype K) (P : K → Op A) (Q : K → Op B),
      (∀ k, (P k).PosSemidef) ∧ (∀ k, (Q k).PosSemidef) ∧ S = ∑ k, P k ⊗ₖ Q k := by
  induction h with
  | @prod P Q hP hQ =>
    refine ⟨Unit,inferInstance,fun _ => P, fun _ => Q, fun _ => hP, fun _ => hQ, ?_⟩
    simp
  | add _ _ hu hv =>
    obtain ⟨K,instK,P,Q,hP,hQ,rfl⟩ := hu
    obtain ⟨K',instK',P',Q',hP',hQ',rfl⟩ := hv
    refine ⟨K ⊕ K', inferInstance, Sum.elim P P', Sum.elim Q Q', ?_, ?_, ?_⟩
    · rintro (k|k); exact hP k; exact hP' k
    · rintro (k|k); exact hQ k; exact hQ' k
    · simp [Fintype.sum_sum_type]

end SepSums

section TensorProperties

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C D F G : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

lemma Sep.bk {X : ∀ i, Op (A i × B i)} (h : ∀ i, Sep (X i)) : Sep (MREGS.bk X) := by
  choose K ik P Q hp hq he using fun i => (h i).exists_sum
  rw [show X = (fun i => ∑ k, P i k ⊗ₖ Q i k) from funext he, bk_sum]
  apply Sep.sum
  intro js
  rw [bk_prod]
  exact .prod (kron_pos (fun i => hp i (js i))) (kron_pos (fun i => hq i (js i)))

lemma tr_add {U : Type} [Fintype U] (X Y : Op U) : tr (X + Y) = tr X + tr Y := by
  simp [tr]
lemma tr_sub {U : Type} [Fintype U] (X Y : Op U) : tr (X - Y) = tr X - tr Y := by
  simp [tr]
lemma tr_one (U : Type) [Fintype U] [DecidableEq U] :
    tr (1 : Op U) = Fintype.card U := by simp [tr]
lemma trace_mul_re {U : Type} [Fintype U] {X Y : Op U}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) : trace (X*Y) = (tr (X*Y) : ℂ) := by
  have hh := trace_conjTranspose (X*Y)
  rw [conjTranspose_mul,hx.eq,hy.eq,trace_mul_comm,Complex.star_def] at hh
  apply Complex.ext
  · rfl
  · have h' := congrArg Complex.im hh
    simp only [Complex.conj_im] at h'
    rw [Complex.ofReal_im]; linarith

lemma bk_tr_mul {X Y : ∀ i, Op (A i × B i)} (hx : ∀ i, (X i).IsHermitian)
    (hy : ∀ i, (Y i).IsHermitian) :
    tr (MREGS.bk X * MREGS.bk Y) = ∏ i, tr (X i * Y i) := by
  rw [bk_mul, tr, bk_trace]
  simp_rw [fun i => trace_mul_re (hx i) (hy i)]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]

lemma tr_kron_mul {U V : Type} [Fintype U] [Fintype V] {X Y : Op U} {S T : Op V}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (hs : S.IsHermitian) (ht : T.IsHermitian) :
    tr ((X ⊗ₖ S) * (Y ⊗ₖ T)) = tr (X*Y) * tr (S*T) := by
  rw [← mul_kronecker_mul,tr,trace_kronecker,trace_mul_re hx hy, trace_mul_re hs ht,
    ← Complex.ofReal_mul,Complex.ofReal_re]

lemma tr_kron {U V : Type} [Fintype U] [Fintype V] {X : Op U} {Y : Op V}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    tr (X ⊗ₖ Y) = tr X * tr Y := by
  rw [tr,trace_kronecker,trace_re_eq hx,trace_re_eq hy,← Complex.ofReal_mul,Complex.ofReal_re]

lemma bk_smul (c : I → ℝ) (X : ∀ i, Op (A i × B i)) :
    bk (fun i => c i • X i) = (∏ i, c i) • bk X := by
  rw [bk,kron_smul]; rfl

end TensorProperties

section TensorDominance

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C D F G : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

lemma scale_psd_le {U : Type} [Fintype U] {S : Op U} (h : S.PosSemidef)
    {x y : ℝ} (hxy : x ≤ y) : x • S ≤ y • S := by
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact h.smul (sub_nonneg.mpr hxy)

lemma kron_dom {X Y : ∀ i, Op (A i)}
    (h1 : ∀ i, (Y i + X i).PosSemidef) (h2 : ∀ i, (Y i - X i).PosSemidef) :
    kron X ≤ kron Y := by
  let U := fun i => (1/2 : ℝ) • (Y i + X i)
  let V := fun i => (1/2 : ℝ) • (Y i - X i)
  have e1 : X = fun i => U i + -V i := by
    funext i
    simp only [U,V,← smul_neg,← smul_add,← sub_eq_add_neg]
    rw [add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  have e2 : Y = fun i => U i + V i := by
    funext i
    simp only [U,V,← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  calc
    kron X = kron (fun i => U i + -V i) := congrArg kron e1
    _ ≤ kron (fun i => U i + V i) := by
      rw [kron_add,kron_add]
      apply Finset.sum_le_sum
      intro f _
      let c := fun i => if f i then (1:ℝ) else -1
      let Z := fun i => if f i then U i else V i
      have e : (fun i => if f i then U i else -V i) = fun i => c i • Z i := by
        funext i; cases h : f i <;> simp [c,Z,h]
      have hc : |∏ i, c i| = 1 := by
        rw [Finset.abs_prod]; apply Finset.prod_eq_one
        intro i _; simp [c,apply_ite abs]
      have hz : (kron Z).PosSemidef := by
        apply kron_pos; intro i; unfold Z; split
        · exact (h1 i).smul (by norm_num : (0:ℝ) ≤ 1/2)
        · exact (h2 i).smul (by norm_num : (0:ℝ) ≤ 1/2)
      rw [e,kron_smul]
      simpa only [one_smul] using scale_psd_le hz ((le_abs_self _).trans hc.le)
    _ = kron Y := congrArg kron e2.symm

lemma bk_dom {X Y : ∀ i, Op (A i × B i)}
    (h1 : ∀ i, (Y i + X i).PosSemidef) (h2 : ∀ i, (Y i - X i).PosSemidef) :
    bk X ≤ bk Y := (Matrix.le_iff.mp (kron_dom h1 h2)).submatrix _

end TensorDominance

end MREGS
end

/-! ## 4. Spectral and order lemmas -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

def diagR (p : A → ℝ) : Op A := diagonal (fun i => (p i : ℂ))

lemma diagR_pos {p : A → ℝ} (h : ∀ i, 0 ≤ p i) : (diagR p).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨h i,rfl⟩

lemma diagR_le {p q : A → ℝ} (h : ∀ i, p i ≤ q i) : diagR p ≤ diagR q := by
  apply Matrix.le_iff.mpr
  rw [diagR,diagR,diagonal_sub]
  exact Matrix.posSemidef_diagonal_iff.mpr fun i =>
    sub_nonneg.mpr (Complex.real_le_real.mpr (h i))

lemma diagR_const (A : Type) [DecidableEq A] (c : ℝ) :
    diagR (fun _ : A => c) = c • (1 : Op A) := by
  ext i j
  by_cases h : i = j <;> simp [diagR, one_apply,h]

lemma diagR_tr (p : A → ℝ) : tr (diagR p) = ∑ i, p i := by simp [diagR, tr]

lemma diagR_mul (p q : A → ℝ) : diagR p * diagR q = diagR (fun i => p i * q i) := by
  simp [diagR,diagonal_mul_diagonal]

lemma spec {X : Op A} (h : X.PosSemidef) :
    ∃ (U : Op A) (p : A → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i, 0 ≤ p i) ∧ X = U * diagR p * Uᴴ ∧ tr X = ∑ i, p i := by
  let e := h.isHermitian.eigenvectorUnitary
  refine ⟨e.val, h.isHermitian.eigenvalues, Matrix.mem_unitaryGroup_iff'.mp e.property,
    Matrix.mem_unitaryGroup_iff.mp e.property, h.eigenvalues_nonneg, ?_, ?_⟩
  · exact h.isHermitian.spectral_theorem
  · rw [tr,h.isHermitian.trace_eq_sum_eigenvalues,sum_Re]
    rfl

lemma conj_le {X Y : Op A} (h : X ≤ Y) (Z : Mat B A) :
    Z * X * Zᴴ ≤ Z * Y * Zᴴ := by
  apply Matrix.le_iff.mpr
  simpa only [Matrix.mul_sub,Matrix.sub_mul] using (Matrix.le_iff.mp h).mul_mul_conjTranspose_same Z

lemma le_trace {X : Op A} (h : X.PosSemidef) : X ≤ tr X • (1 : Op A) := by
  obtain ⟨U,p,_,hr,hp,he,ht⟩ := spec h
  have h1 := conj_le (diagR_le (q := fun _ => tr X)
    (fun i => ht ▸ Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i))) U
  rw [diagR_const,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hr,← he] at h1
  exact h1

lemma sum_psd (Z : J → Op A) (h : ∀ j, (Z j).PosSemidef) :
    (∑ j, Z j).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg (fun j _ => (h j).nonneg))

lemma tr_mul_symm {X Y : Op A} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    tr (X*Y)^2 ≤ tr (X*X) * tr (Y*Y) := by
  have hh := hs_cauchy X Y
  rw [trace_mul_re hX hY, Complex.norm_real,Real.norm_eq_abs,sq_abs,hs,hs,hX.eq,hY.eq] at hh
  exact hh

lemma kron_sum_left (X : J → Op A) (Y : Op B) :
    (∑ j, X j) ⊗ₖ Y = ∑ j, X j ⊗ₖ Y := by
  ext
  simp only [kroneckerMap_apply, Matrix.sum_apply,Finset.sum_mul]

lemma kron_sum_right (X : Op A) (Y : J → Op B) :
    X ⊗ₖ (∑ j, Y j) = ∑ j, X ⊗ₖ Y j := by
  ext
  simp only [kroneckerMap_apply, Matrix.sum_apply,Finset.mul_sum]

lemma kron_mono_right {X : Op A} {Y Z : Op B} (hx : X.PosSemidef) (h : Y ≤ Z) :
    X ⊗ₖ Y ≤ X ⊗ₖ Z := by
  apply Matrix.le_iff.mpr
  rw [show X ⊗ₖ Z - X ⊗ₖ Y = X ⊗ₖ (Z - Y) by ext; simp [mul_sub]]
  exact hx.kronecker (Matrix.le_iff.mp h)

lemma rank_one_decomp {X : Op A} (h : X.PosSemidef) :
    ∃ v : A → Mat A Unit, X = ∑ i, v i * (v i)ᴴ := by
  obtain ⟨M,rfl⟩ := factor h
  refine ⟨fun i => Matrix.of fun j _ => star (M i j), ?_⟩
  ext i j
  simp [mul_apply,Matrix.sum_apply]

lemma rank_one_tr (v : Mat A Unit) (P : Op A) (hp : P.IsHermitian) :
    tr (v * vᴴ * P * (v * vᴴ) * P) = tr (v * vᴴ * P) ^ 2 := by
  have h : tr (vᴴ * P * v * (vᴴ * P * v)) = tr (vᴴ * P * v)^2 := by
    let W := vᴴ * P * v
    change tr (W * W) = tr W ^ 2
    have wh : W.IsHermitian := by
      change (vᴴ * P * v)ᴴ = vᴴ * P * v
      rw [conjTranspose_mul,conjTranspose_mul,hp.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
    have hw := congrArg Complex.im (trace_re_eq wh)
    simp only [trace,diag_apply,Fintype.sum_unique,Complex.ofReal_im] at hw
    simp [tr,trace,Matrix.mul_apply,pow_two,Complex.mul_re,hw]
  simp only [Matrix.mul_assoc]
  rw [tr_comm v,tr_comm v]
  simpa only [Matrix.mul_assoc] using h

lemma pm_mul (f : A → A) (X : Mat A B) (i : A) (j : B) :
    (pm f * X) i j = X (f i) j := by
  simp [pm,mul_apply,ite_mul]

lemma pm_mul_pm (f g : A → A) : pm f * pm g = pm (fun x => g (f x)) := by
  ext i j; rw [pm_mul]; rfl

lemma pm_id : pm (fun i : A => i) = 1 := by ext i j; simp [pm,one_apply]

lemma pm_sq (f : A → A) (hf : Function.Involutive f) : pm f * pm f = 1 := by
  rw [pm_mul_pm,show (fun i => f (f i)) = fun i => i from funext hf,pm_id]

lemma pm_h (f : A → A) (hf : Function.Involutive f) : (pm f).IsHermitian := by
  ext i j
  have e : f j = i ↔ f i = j := ⟨fun h => by rw [← h,hf j], fun h => by rw [← h,hf i]⟩
  simp [pm,e]

lemma pm_prod (f : A → A) (g : B → B) :
    pm f ⊗ₖ pm g = pm (fun p : A × B => (f p.1,g p.2)) := by
  ext i j; by_cases h : f i.1 = j.1 <;> simp [pm,Prod.ext_iff,h]

def flipA (x : (A × B) × (A × B)) : (A × B) × (A × B) :=
  ((x.2.1,x.1.2),(x.1.1,x.2.2))

def marginal (W : Op (A × B)) : Op A := Matrix.of fun i j => ∑ b, W (i,b) (j,b)
lemma marginal_pos {W : Op (A × B)} (hw : W.PosSemidef) : (marginal W).PosSemidef := by
  have e : marginal W = ∑ b : B, W.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
    ext; simp [marginal,Matrix.sum_apply]
  rw [e]
  exact sum_psd _ (fun _ => hw.submatrix _)

lemma marginal_trace (W : Op (A × B)) (U : Op A) :
    tr ((U ⊗ₖ (1 : Op B)) * W) = tr (U * marginal W) := by
  simp only [tr,trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,marginal,of_apply,Finset.mul_sum]
  exact congrArg Complex.re (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

lemma swap_trace (W : Op (A × B)) :
    tr (pm flipA * (W ⊗ₖ W)) = tr (marginal W * marginal W) := by
  simp only [tr,trace,diag_apply, pm_mul]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, flipA, marginal, Matrix.mul_apply, of_apply,
    Finset.sum_mul,Finset.mul_sum]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [mul_comm]

def PureBound (P : Op (A × B)) (b : ℝ) : Prop :=
  ∀ W : Op (A × B), W.PosSemidef → P * W * P = W →
    tr (pm flipA * (W ⊗ₖ W)) ≤ b^2 * tr W ^ 2

lemma PureBound.rankOne {P : Op (A × B)} {b : ℝ} (h : PureBound P b)
    (hp : P.IsHermitian) (hp2 : P*P = P) (hb : 0 ≤ b) (u : Mat A Unit) (v : Mat B Unit) :
    tr (P * ((u * uᴴ) ⊗ₖ (v * vᴴ))) ≤ b * tr ((u * uᴴ) ⊗ₖ (v * vᴴ)) := by
  let U := u * uᴴ
  let V := v * vᴴ
  let X := U ⊗ₖ V
  let W := P * X * P
  have hu : U.PosSemidef := posSemidef_self_mul_conjTranspose _
  have hv : V.PosSemidef := posSemidef_self_mul_conjTranspose _
  have hx : X.PosSemidef := hu.kronecker hv
  have hw : W.PosSemidef := by
    simpa only [hp.eq] using hx.mul_mul_conjTranspose_same P
  have hwp : P * W * P = W := by
    unfold W; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp2,Matrix.mul_assoc (P*X),hp2]
  have t := h W hw hwp
  rw [swap_trace] at t
  have tw : tr W = tr (P * X) := by unfold W; rw [tr_cycle,hp2]
  have hun : tr (U * U) = tr U ^ 2 := by
    simpa only [Matrix.mul_one] using rank_one_tr u 1 Matrix.isHermitian_one
  have h1 := tr_mul_symm hu.isHermitian (marginal_pos hw).isHermitian
  rw [hun] at h1
  have h2 : tr (U * marginal W) ≤ tr U * b * tr W := by
    have z := h1.trans (mul_le_mul_of_nonneg_left t (sq_nonneg _))
    rw [← mul_pow, ← mul_pow, ← mul_assoc] at z
    exact le_of_sq_le_sq z (mul_nonneg (mul_nonneg (tr_pos hu) hb) (tr_pos hw))
  have h3 : tr (X * W) ≤ tr V * tr (U * marginal W) := by
    have l := tr_mul_mono (kron_mono_right hu (le_trace hv)) hw
    rwa [tr_comm W,Matrix.kronecker_smul, Matrix.mul_smul,tr_smul,tr_comm W,marginal_trace] at l
  have hxv : X = (u ⊗ₖ v) * (u ⊗ₖ v)ᴴ := by rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  have h4 : tr (X * W) = tr W ^ 2 := by
    let e : Unit × Unit ≃ Unit := Equiv.prodPUnit _
    let z := (u ⊗ₖ v).submatrix id e.symm
    have he : X = z * zᴴ := by
      rw [hxv]; unfold z
      rw [conjTranspose_submatrix,submatrix_mul_equiv]; rfl
    rw [tw,tr_comm P]
    unfold W
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,rank_one_tr z P hp]
  rw [h4] at h3
  change tr (P * X) ≤ b * tr X
  rw [← tw]
  rcases (tr_pos hw).eq_or_lt with e|ht
  · rw [← e]; exact mul_nonneg hb (tr_pos hx)
  have l := h3.trans (mul_le_mul_of_nonneg_left h2 (tr_pos hv))
  apply le_of_mul_le_mul_right _ ht
  rw [show tr X = tr U * tr V from tr_kron hu.isHermitian hv.isHermitian]
  rw [pow_two] at l
  exact l.trans_eq (by ring)

theorem PureBound.accept {P : Op (A × B)} {b : ℝ} (h : PureBound P b)
    (hp : P.IsHermitian) (hp2 : P*P = P) (hb : 0 ≤ b) : AcceptBound P b := by
  intro S hs
  induction hs with
  | prod hu hv =>
    obtain ⟨u,rfl⟩ := rank_one_decomp hu
    obtain ⟨v,rfl⟩ := rank_one_decomp hv
    simp only [kron_sum_left,kron_sum_right,tr_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => h.rankOne hp hp2 hb (u j) (v i)
  | add _ _ h1 h2 =>
    rw [Matrix.mul_add,tr_add,tr_add,mul_add]
    exact add_le_add h1 h2

lemma tr_sub_eq (e : A ≃ B) (X : Op B) : tr (X.submatrix e e) = tr X := by
  apply congrArg Complex.re
  exact e.sum_comp (fun i => X i i)

lemma tr_sub_mul (e : A ≃ B) (X Y : Op B) :
    tr (X.submatrix e e * Y.submatrix e e) = tr (X * Y) := by
  rw [Matrix.submatrix_mul_equiv,tr_sub_eq]

lemma pm_sub (e : A ≃ B) (f : A → A) (g : B → B) (h : ∀ i, e (f i) = g (e i)) :
    pm f = (pm g).submatrix e e := by
  ext i j; simp [pm,← h]

lemma tr_sub_mul_pm (e : A ≃ B) (X : Op A) (f : A → A) (g : B → B) (h : ∀ i, e (f i) = g (e i)) :
    tr (pm f * X) = tr (pm g * X.submatrix e.symm e.symm) := by
  rw [pm_sub e f g h]
  rw [← tr_sub_eq e (pm g * X.submatrix e.symm e.symm),← Matrix.submatrix_mul_equiv _ _ e e e]
  simp [Matrix.submatrix_submatrix]

end MREGS
end

/-! ## 5. Antisymmetric subspaces and the swap-test bound -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

lemma hproj_pos {P : Op A} (hp : P.IsHermitian) (hp2 : P * P = P) : P.PosSemidef := by
  simpa only [hp.eq,hp2] using posSemidef_self_mul_conjTranspose P

lemma hproj_le {P : Op A} (hp : P.IsHermitian) (hp2 : P * P = P) : P ≤ 1 := by
  apply Matrix.le_iff.mpr
  apply hproj_pos
  · exact Matrix.isHermitian_one.sub hp
  · rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul, Matrix.one_mul, hp2,sub_self,sub_zero]

lemma sw_h : (sw A).IsHermitian := pm_h _ fun _ => rfl

lemma sw_sq : sw A * sw A = 1 := pm_sq _ fun _ => rfl

lemma sw_tr : tr (sw A) = Fintype.card A := by
  simp only [sw,tr,trace,diag_apply,Fintype.sum_prod_type]
  simp [pm,Prod.ext_iff,eq_comm]

lemma anti_h : (anti A).IsHermitian := by
  change (anti A)ᴴ = _
  rw [anti,conjTranspose_smul,star_trivial,conjTranspose_sub,conjTranspose_one,sw_h.eq]

lemma anti_sq : anti A * anti A = anti A := by
  rw [anti,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.one_mul,sw_sq]
  module

lemma anti_pos : (anti A).PosSemidef := hproj_pos anti_h anti_sq
lemma anti_le : anti A ≤ 1 := hproj_le anti_h anti_sq
lemma anti_sw : anti A * sw A = -anti A := by
  rw [anti,Matrix.smul_mul, Matrix.sub_mul,Matrix.one_mul,sw_sq]
  module

lemma sw_anti : sw A * anti A = -anti A := by
  rw [anti,Matrix.mul_smul, Matrix.mul_sub,Matrix.mul_one,sw_sq]
  module

lemma anti_tr : tr (anti A) = (Fintype.card A:ℝ) * (Fintype.card A - 1) / 2 := by
  rw [anti,tr_smul,tr_sub,tr_one,sw_tr,Fintype.card_prod,Nat.cast_mul]; ring

abbrev Four (A : Type) := (A × A) × (A × A)
def H (A : Type) [DecidableEq A] : Op (Four A) := pm flipA
def S (A : Type) [DecidableEq A] : Op (Four A) := sw A ⊗ₖ 1
def R (A : Type) [DecidableEq A] : Op (Four A) := anti A ⊗ₖ 1
def K (A : Type) [Fintype A] [DecidableEq A] : Op (Four A) := R A * H A * R A

lemma H_h : (H A).IsHermitian := pm_h _ fun _ => rfl
lemma H_sq : H A * H A = 1 := pm_sq _ fun _ => rfl

lemma S_pm : S A = pm (fun x : Four A => ((x.1.2,x.1.1),x.2)) := by
  rw [S,sw,← pm_id,pm_prod]; rfl

lemma braid : H A * S A * H A = S A * H A * S A := by
  rw [H,S_pm,pm_mul_pm,pm_mul_pm,pm_mul_pm,pm_mul_pm]; rfl

lemma R_S : R A * S A = -R A := by
  rw [R,S,← mul_kronecker_mul,anti_sw,Matrix.one_mul]
  ext; simp
lemma S_R : S A * R A = -R A := by
  rw [R,S,← mul_kronecker_mul,sw_anti,Matrix.one_mul]
  ext; simp
lemma R_sq : R A * R A = R A := by rw [R,← mul_kronecker_mul,anti_sq,Matrix.one_mul]
lemma R_h : (R A).IsHermitian := by
  change (R A)ᴴ = _
  rw [R,conjTranspose_kronecker,anti_h.eq,conjTranspose_one]

lemma R_def : R A = (1/2:ℝ) • (1 - S A) := by
  rw [R,anti,Matrix.smul_kronecker,S]
  congr 1
  rw [sub_eq_add_neg,add_kronecker,one_kronecker_one]
  ext; simp [sub_eq_add_neg]

lemma K_h : (K A).IsHermitian := by
  change (K A)ᴴ = _
  rw [K,conjTranspose_mul,conjTranspose_mul,R_h.eq,H_h.eq,Matrix.mul_assoc]

lemma K_R : K A * R A = K A := by rw [K, Matrix.mul_assoc (R A * H A),R_sq]
lemma R_K : R A * K A = K A := by rw [K, ← Matrix.mul_assoc, ← Matrix.mul_assoc,R_sq]

/-- On the antisymmetric sector of the first pair, the compressed
one-system swap has eigenvalues in {−1, 1/2}. -/
lemma K_sq : K A * K A = (1/2:ℝ) • (R A - K A) := by
  have h : H A * R A * H A = (1/2:ℝ) • (1 - S A * H A * S A) := by
    rw [R_def,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      H_sq, braid]
  calc
    _ = R A * (H A * R A * H A) * R A := by
      rw [K, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (R A * H A), R_sq]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h,Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
        R_sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R_S, Matrix.mul_assoc _ (S A), S_R,
        Matrix.neg_mul, neg_mul_neg, K]

def shift (A : Type) [Fintype A] [DecidableEq A] : Op (Four A) :=
  K A + (1/4:ℝ) • R A

lemma shift_h : (shift A).IsHermitian := by
  change (shift A)ᴴ = _
  rw [shift,conjTranspose_add,conjTranspose_smul,star_trivial,K_h.eq,R_h.eq]

lemma shift_sq : shift A * shift A = (9/16:ℝ) • R A := by
  unfold shift
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,K_sq,R_K,K_R,R_sq]
  module

lemma shift_R : shift A * R A = shift A := by
  rw [shift, Matrix.add_mul, K_R,Matrix.smul_mul, R_sq]
lemma R_shift : R A * shift A = shift A := by
  rw [shift, Matrix.mul_add, R_K,Matrix.mul_smul, R_sq]

lemma half_power_pos {X : Op A} (h : X.IsHermitian)
    (h2 : X * X = (3/2:ℝ) • X) : X.PosSemidef := by
  have hs := (posSemidef_self_mul_conjTranspose X).smul (by norm_num : (0:ℝ) ≤ 2/3)
  rw [h.eq, h2, smul_smul, show (2/3:ℝ)*(3/2)=1 by norm_num,one_smul] at hs
  exact hs

lemma shift_plus : ((3/4:ℝ) • R A + shift A).PosSemidef := by
  apply half_power_pos
  · change (_ + shift A)ᴴ = _
    rw [conjTranspose_add,conjTranspose_smul,star_trivial,R_h.eq,shift_h.eq]
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      R_sq,shift_R,R_shift,shift_sq]
    module

lemma shift_minus : ((3/4:ℝ) • R A - shift A).PosSemidef := by
  apply half_power_pos
  · change (_ - shift A)ᴴ = _
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,R_h.eq,shift_h.eq]
  · simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      R_sq,shift_R,R_shift,shift_sq]
    module

lemma partial_swap_nonneg {W : Op A} (h : W.PosSemidef)
    (e : A ≃ B × C) (f : A × A → A × A)
    (hf : ∀ x, (e.prodCongr e) (f x) = flipA ((e.prodCongr e) x)) :
    0 ≤ tr (pm f * (W ⊗ₖ W)) := by
  rw [tr_sub_mul_pm _ _ _ _ hf]
  let V := W.submatrix e.symm e.symm
  change 0 ≤ tr (pm flipA * (V ⊗ₖ V))
  rw [swap_trace]
  exact tr_mul_pos (marginal_pos (h.submatrix _)) (marginal_pos (h.submatrix _))

section Many
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Lab (I A : Type) := (I → A) × (I → A)
abbrev Dup (I A : Type) := Lab I A × Lab I A

def flipSome (f : I → Bool) (x : Dup I A) : Dup I A :=
  ((fun i => if f i then x.2.1 i else x.1.1 i,x.1.2),
   (fun i => if f i then x.1.1 i else x.2.1 i,x.2.2))

def pick (A : Type) (f : I → Bool) : Lab I A ≃
    ({i // f i = true} → A) × ({i // ¬ f i = true} → A) × (I → A) :=
  ((Equiv.piEquivPiSubtypeProd (fun i => f i = true) (fun _ => A)).prodCongr
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

lemma flipSome_pos (f : I → Bool) {W : Op (Lab I A)} (h : W.PosSemidef) :
    0 ≤ tr (pm (flipSome f) * (W ⊗ₖ W)) := by
  apply partial_swap_nonneg h (pick A f)
  intro x
  apply Prod.ext
  · apply Prod.ext
    · funext i
      exact ite_eq_left i.property
    · apply Prod.ext
      · funext i; exact ite_eq_right i.property
      · rfl
  · apply Prod.ext
    · funext i; exact ite_eq_left i.property
    · apply Prod.ext
      · funext i; exact ite_eq_right i.property
      · rfl

def doubles (I A : Type) : Dup I A ≃ (I → Four A) where
  toFun x i := ((x.1.1 i,x.1.2 i),(x.2.1 i,x.2.2 i))
  invFun f := ((fun i => (f i).1.1, fun i => (f i).1.2),
    (fun i => (f i).2.1, fun i => (f i).2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def manyAnti (I A : Type) [Fintype I] [DecidableEq A] : Op (Lab I A) :=
  bk (fun _ : I => anti A)

lemma manyAnti_h : (manyAnti I A).IsHermitian := by
  change (manyAnti I A)ᴴ = _
  rw [manyAnti,bk_adj]; simp_rw [anti_h.eq]

lemma manyAnti_sq : manyAnti I A * manyAnti I A = manyAnti I A := by
  rw [manyAnti,bk_mul]; simp_rw [anti_sq]

lemma manyAnti_pos : (manyAnti I A).PosSemidef := hproj_pos manyAnti_h manyAnti_sq
lemma manyAnti_le : manyAnti I A ≤ 1 := hproj_le manyAnti_h manyAnti_sq

lemma manyR :
    (kron (fun _ : I => R A)).submatrix (doubles I A) (doubles I A) =
      manyAnti I A ⊗ₖ (1 : Op (Lab I A)) := by
  have e : bk (fun _ : I => (1 : Op (A × A))) = (1 : Op (Lab I A)) :=
    bk_one (fun _ => A) (fun _ => A)
  rw [← e]
  ext i j
  simp only [R,manyAnti,bk,kron,submatrix_apply,of_apply,kroneckerMap_apply,Finset.prod_mul_distrib]
  rfl

lemma kron_pm (f : I → A → A) :
    kron (fun i => pm (f i)) = pm (fun x : I → A => fun i => f i (x i)) := by
  ext x y
  simp only [pm,kron,of_apply,Fintype.prod_ite_zero,Finset.prod_const_one]
  simp only [funext_iff]

def selectH (A : Type) [DecidableEq A] (b : Bool) : Op (Four A) :=
  if b then H A else 1

lemma manyFlip (f : I → Bool) :
    (kron (fun i => selectH A (f i))).submatrix (doubles I A) (doubles I A) =
      pm (flipSome f) := by
  have e : (fun i => selectH A (f i)) =
      (fun i => pm (fun x : Four A => if f i then flipA x else x)) := by
    funext i
    cases h : f i <;> simp [selectH,H,pm_id]
  rw [e,kron_pm]
  symm; apply pm_sub
  intro x; funext i
  cases h : f i <;> simp [flipSome,doubles,flipA,h]

def restrictH (A : Type) [Fintype A] [DecidableEq A] (b : Bool) : Op (Four A) :=
  if b then K A else (1/4:ℝ) • R A

def weight (b : Bool) : ℝ := if b then 1 else 1/4

lemma restrict_eq (b : Bool) :
    restrictH A b = weight b • (R A * selectH A b * R A) := by
  cases b <;> simp [restrictH,selectH,K,weight,R_sq]

def pull (X : Op (I → Four A)) : Op (Dup I A) :=
  X.submatrix (doubles I A) (doubles I A)

lemma pull_mul (X Y : Op (I → Four A)) : pull (X*Y) = pull X * pull Y :=
  (Matrix.submatrix_mul_equiv ..).symm

lemma pull_le {X Y : Op (I → Four A)} (h : X ≤ Y) : pull X ≤ pull Y :=
  (Matrix.le_iff.mp h).submatrix _

lemma pull_smul (c : ℝ) (X : Op (I → Four A)) : pull (c • X) = c • pull X := rfl
lemma pull_sum (X : J → Op (I → Four A)) :
    pull (∑ j, X j) = ∑ j, pull (X j) := by ext; simp [pull,Matrix.sum_apply]

def RR (I A : Type) [Fintype I] [DecidableEq I] [DecidableEq A] : Op (Dup I A) :=
  manyAnti I A ⊗ₖ (1 : Op (Lab I A))

lemma restrictH_prod (f : I → Bool) :
    pull (kron (fun i => restrictH A (f i))) =
      (∏ i, weight (f i)) • (RR I A * pm (flipSome f) * RR I A) := by
  simp_rw [restrict_eq]
  rw [kron_smul,← kron_mul,← kron_mul,pull_smul,pull_mul,pull_mul]
  unfold pull RR
  rw [manyR,manyFlip]

lemma RR_sandwich {W : Op (Lab I A)} (hwp : manyAnti I A * W * manyAnti I A = W) :
    RR I A * (W ⊗ₖ W) * RR I A = W ⊗ₖ W := by
  rw [RR,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul, Matrix.mul_one,hwp]

lemma RR_trace {W : Op (Lab I A)} (hw : W.PosSemidef)
    (hwp : manyAnti I A * W * manyAnti I A = W) :
    tr (RR I A * (W ⊗ₖ W)) = tr W ^ 2 := by
  have h : manyAnti I A * W = W := by
    calc
      _ = manyAnti I A * (manyAnti I A * W * manyAnti I A) := by rw [hwp]
      _ = W := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,manyAnti_sq,hwp]
  rw [RR,← mul_kronecker_mul,Matrix.one_mul,h,tr_kron hw.isHermitian hw.isHermitian,pow_two]

lemma pull_ineq :
    pull (kron (fun _ : I => shift A)) ≤ ((3/4:ℝ) ^ Fintype.card I) • RR I A := by
  have h := pull_le (kron_dom (X := fun _ : I => shift A)
    (Y := fun _ => (3/4:ℝ) • R A) (fun _ => shift_plus) (fun _ => shift_minus))
  rw [kron_smul,pull_smul,Finset.prod_const,Finset.card_univ] at h
  unfold pull at h
  rw [manyR] at h
  exact h

lemma partial_moment {W : Op (Lab I A)}
    (hwp : manyAnti I A * W * manyAnti I A = W) (f : I → Bool) :
    tr (pull (kron (fun i => restrictH A (f i))) * (W ⊗ₖ W)) =
      (∏ i, weight (f i)) * tr (pm (flipSome f) * (W ⊗ₖ W)) := by
  rw [restrictH_prod,Matrix.smul_mul,tr_smul]
  congr 1
  rw [Matrix.mul_assoc _ (RR I A),Matrix.mul_assoc,
      tr_comm (RR I A), Matrix.mul_assoc]
  rw [RR_sandwich hwp]

lemma lower_purity {W : Op (Lab I A)} (hw : W.PosSemidef)
    (hwp : manyAnti I A * W * manyAnti I A = W) :
    tr (pm flipA * (W ⊗ₖ W)) ≤ tr (pull (kron (fun _ : I => shift A)) * (W ⊗ₖ W)) := by
  unfold shift
  rw [kron_add,pull_sum,Finset.sum_mul,tr_sum]
  have pos (f : I → Bool) (_hf : f ∈ Finset.univ) :
      0 ≤ tr (pull (kron (fun i => restrictH A (f i))) * (W ⊗ₖ W)) := by
    rw [partial_moment hwp]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => by unfold weight; split <;> norm_num)
      (flipSome_pos _ hw)
  have l := Finset.single_le_sum pos (Finset.mem_univ (fun _ : I => true))
  rw [partial_moment hwp] at l
  have e : (flipSome (fun _ : I => true) : Dup I A → Dup I A) = flipA := by
    funext x
    simp [flipSome,flipA]
  rw [e] at l
  simp only [show weight true = 1 from rfl,Finset.prod_const_one,one_mul] at l
  exact l

def theta : ℝ := Real.sqrt (3/4)
lemma theta_pos : 0 < theta := Real.sqrt_pos.mpr (by norm_num)
lemma theta_lt : theta < 1 := by
  unfold theta; exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by norm_num)

/-- A swap-test version of the Christandl–Schuch–Winter estimate. -/
theorem manyAnti_purity : PureBound (manyAnti I A) (theta ^ Fintype.card I) := by
  intro W hw hwp
  have l := tr_mul_mono pull_ineq (hw.kronecker hw)
  rw [tr_comm (W ⊗ₖ W),tr_comm (W ⊗ₖ W),Matrix.smul_mul,tr_smul,RR_trace hw hwp] at l
  rw [pow_right_comm,theta,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)]
  exact (lower_purity hw hwp).trans l

/-- Arbitrary correlations among copies within each lab are allowed. -/
theorem anti_overlap : AcceptBound (manyAnti I A) (theta ^ Fintype.card I) :=
  manyAnti_purity.accept manyAnti_h manyAnti_sq (pow_nonneg theta_pos.le _)

end Many

end MREGS
end

/-! ## 6. A separable PPT majorant for the antisymmetric marginal -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

abbrev Phase := Bool × Bool
def phase : Phase → ℂ
  | (false,false) => 1
  | (false,true)  => Complex.I
  | (true,false)  => -1
  | (true,true)   => -Complex.I

def tick : Phase ≃ Phase where
  toFun k := (xor k.1 k.2, !k.2)
  invFun k := (xor k.1 (!k.2), !k.2)
  left_inv := by rintro ⟨_|_,_|_⟩ <;> rfl
  right_inv := by rintro ⟨_|_,_|_⟩ <;> rfl

lemma phase_tick (k : Phase) : phase (tick k) = Complex.I * phase k := by
  rcases k with ⟨_|_,_|_⟩ <;> simp [tick,phase,Complex.I_mul_I]

lemma phase_unit (k : Phase) : phase k * star (phase k) = 1 := by
  rcases k with ⟨_|_,_|_⟩ <;> simp [phase,Complex.I_mul_I]

def twist (a : A) : (A → Phase) ≃ (A → Phase) :=
  Equiv.piCongrRight (fun i => if a = i then tick else Equiv.refl Phase)

lemma twist_at (z : A → Phase) (a : A) : phase (twist a z a) = Complex.I * phase (z a) := by
  rw [show twist a z a = tick (z a) by simp [twist],phase_tick]

lemma twist_not (z : A → Phase) {a b : A} (h : a ≠ b) : twist a z b = z b := by
  simp [twist,h]

def pairAmp (x y u v : A) (z : A → Phase) :=
    phase (z x) * phase (z y) * (star (phase (z u)) * star (phase (z v)))

def phaseSum (x y u v : A) := ∑ z : A → Phase, pairAmp x y u v z

lemma phase_zero {x y u v : A} (hx : x ≠ u) (hy : x ≠ v) :
    phaseSum x y u v = 0 := by
  let r := if x = y then (-1 : ℂ) else Complex.I
  have e (z : A → Phase) : pairAmp x y u v (twist x z) = r * pairAmp x y u v z := by
    unfold pairAmp
    rw [twist_not z hx,twist_not z hy, twist_at]
    by_cases h : x = y
    · subst y; rw [twist_at]; simp only [r,ite_true]
      rw [mul_mul_mul_comm Complex.I,Complex.I_mul_I]; ring
    · rw [twist_not z h]; simp only [r,h,ite_false]; ring
  have t : r * phaseSum x y u v = phaseSum x y u v := by
    rw [phaseSum,Finset.mul_sum]
    simp_rw [← e]
    exact (twist x).sum_comp _
  have rne : r ≠ 1 := by
    unfold r; split
    · norm_num
    · intro h; have := congrArg Complex.re h; simp at this
  exact (mul_eq_zero.mp (show (r - 1)*phaseSum x y u v = 0 by
    rw [sub_mul,t,one_mul, sub_self])).resolve_left (sub_ne_zero.mpr rne)

lemma phase_swap (x y u v : A) : phaseSum x y u v = phaseSum y x u v := by
  apply Finset.sum_congr rfl
  intro z _
  unfold pairAmp
  ring

lemma phase_flip (x y u v : A) : phaseSum x y u v = phaseSum x y v u := by
  apply Finset.sum_congr rfl
  intro z _
  unfold pairAmp
  ring

lemma phase_adj (x y u v : A) : phaseSum x y u v = star (phaseSum u v x y) := by
  simp only [phaseSum,pairAmp,star_sum,star_mul,star_star]
  apply Finset.sum_congr rfl
  intro z _; ring

lemma phase_match (x y v : A) :
    phaseSum x y x v = if y = v then (Fintype.card (A → Phase) : ℂ) else 0 := by
  split
  next h =>
    subst v
    have e (z : A → Phase) : pairAmp x y x y z = 1 := by
      rw [pairAmp, mul_mul_mul_comm,phase_unit,phase_unit,one_mul]
    simp [phaseSum,e]
  next h =>
    by_cases h1 : y = x
    · subst y
      rw [phase_adj,phase_swap,phase_zero (Ne.symm h) (Ne.symm h),star_zero]
    · rw [phase_swap,phase_zero h1 h]

lemma phase_sum (x y u v : A) :
    phaseSum x y u v =
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (Fintype.card (A → Phase) : ℂ) else 0 := by
  by_cases h : x = u
  · subst u
    rw [phase_match]
    by_cases h1 : y = v
    · simp [h1]
    · have hn : ¬ (x = v ∧ y = x) := fun t => h1 (t.2.trans t.1)
      simp [h1,hn]
  by_cases h1 : x = v
  · subst v; rw [phase_flip,phase_match]; simp [h]
  · rw [phase_zero h h1]; simp [h,h1]

def pure (u : A → ℂ) : Op A := vecMulVec u (star u)
lemma pure_psd (u : A → ℂ) : (pure u).PosSemidef := posSemidef_vecMulVec_self_star u

def phaseAvg (A : Type) [Fintype A] [DecidableEq A] : Op (A × A) :=
  (Fintype.card (A → Phase) : ℝ)⁻¹ • ∑ z : A → Phase,
    pure (phase ∘ z) ⊗ₖ pure (phase ∘ z)

lemma phaseAvg_sep : Sep (phaseAvg A) :=
  (Sep.sum (fun _ => Sep.prod (pure_psd _) (pure_psd _))).smul (by positivity)

lemma phaseAvg_eval (x y u v : A) :
    phaseAvg A (x,y) (u,v) =
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0 := by
  have he : (∑ z : A → Phase, (pure (phase ∘ z) ⊗ₖ pure (phase ∘ z)) (x,y) (u,v)) =
      phaseSum x y u v := by
    apply Finset.sum_congr rfl
    intro z _
    simp only [pure,vecMulVec_apply,kroneckerMap_apply,Pi.star_apply,Function.comp_apply,pairAmp]
    ring
  rw [phaseAvg,Matrix.smul_apply,Matrix.sum_apply,he,Complex.real_smul,phase_sum]
  split <;> simp

def basis1 (i : A) : Op A := pure (fun x => if i = x then 1 else 0)
lemma basis1_psd (i : A) : (basis1 i).PosSemidef := pure_psd _

lemma diag_pair_eval (x y u v : A) :
    (∑ i : A, basis1 i ⊗ₖ basis1 i) (x,y) (u,v) =
      if x = y ∧ x = u ∧ x = v then 1 else 0 := by
  simp only [Matrix.sum_apply,basis1,kroneckerMap_apply,pure,vecMulVec_apply,Pi.star_apply,
    apply_ite star,star_one,star_zero,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split_ifs <;> grind

lemma sep_plus_swap : Sep (1 + sw A) := by
  have h : 1 + sw A = phaseAvg A + ∑ i : A, basis1 i ⊗ₖ basis1 i := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [Matrix.add_apply,one_apply,sw,pm,of_apply,Prod.swap_prod_mk, Prod.mk.injEq,
      phaseAvg_eval,diag_pair_eval]
    split_ifs <;> grind
  rw [h]
  exact .add phaseAvg_sep (Sep.sum fun i => .prod (basis1_psd i) (basis1_psd i))

lemma pt_one : pt (1 : Op (A × B)) = 1 := by
  ext i j; simp [pt,one_apply,Prod.ext_iff,eq_comm]

lemma pt_add (X Y : Op (A × B)) : pt (X + Y) = pt X + pt Y := rfl
lemma pt_sub (X Y : Op (A × B)) : pt (X - Y) = pt X - pt Y := rfl
lemma pt_smul (r : ℝ) (X : Op (A × B)) : pt (r • X) = r • pt X := rfl

lemma pt_swap_pos : (pt (sw A)).PosSemidef := by
  have h : pt (sw A) = pure (fun x : A × A => if x.1 = x.2 then 1 else 0) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [pt,sw,pm,pure,vecMulVec_apply,Prod.ext_iff,eq_comm,ite_and]
  rw [h]; exact pure_psd _

lemma pt_trace_eq (X : Op (A × B)) : tr (pt X) = tr X := rfl
lemma pt_swap_le : pt (sw A) ≤ (Fintype.card A:ℝ) • (1 : Op (A × A)) := by
  have h := le_trace (pt_swap_pos (A := A))
  rw [pt_trace_eq,sw_tr] at h
  exact h

lemma rD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < rD d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold rD
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

def alpha (d : ℕ) : Op (Dim d) := (rD d)⁻¹ • anti (Fin d)
def majorant (d : ℕ) : Op (Dim d) :=
  (rD d)⁻¹ • ((1/2:ℝ) • (1 + (1 - 2/(d:ℝ)) • sw (Fin d)))

lemma anti_rank (d : ℕ) : tr (anti (Fin d)) = rD d := by
  rw [anti_tr,Fintype.card_fin,rD]

lemma alpha_pos {d : ℕ} (hd : 2 ≤ d) : (alpha d).PosSemidef :=
  anti_pos.smul (inv_nonneg.mpr (rD_pos hd).le)

lemma alpha_trace {d : ℕ} (hd : 2 ≤ d) : tr (alpha d) = 1 := by
  rw [alpha,tr_smul,anti_rank,inv_mul_cancel₀ (rD_pos hd).ne']

lemma majorant_sep {d : ℕ} (hd : 2 ≤ d) : Sep (majorant d) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have h1 : 0 ≤ 1 - 2/(d:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr h)
  unfold majorant
  apply Sep.smul _ (inv_nonneg.mpr (rD_pos hd).le)
  apply Sep.smul _ (by norm_num)
  rw [show 1 + (1 - 2/(d:ℝ)) • sw (Fin d) =
    (2/(d:ℝ)) • (1 : Op (Dim d)) + (1 - 2/(d:ℝ)) • (1 + sw (Fin d)) by module]
  exact .add (sep_one.smul (by positivity)) (sep_plus_swap.smul h1)

lemma majorant_tr {d : ℕ} (hd : 2 ≤ d) : tr (majorant d) = 1 + 2/(d:ℝ) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have hp1 : (0 : ℝ) < d - 1 := by linarith
  rw [majorant,tr_smul,tr_smul,tr_add,tr_one,tr_smul,sw_tr,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,rD]
  field_simp
  ring

lemma majorant_plus {d : ℕ} (hd : 2 ≤ d) :
    (pt (majorant d) + pt (alpha d)).PosSemidef := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have h1 := pt_swap_le (A := Fin d)
  rw [Fintype.card_fin] at h1
  have h2 := (Matrix.le_iff.mp h1).smul (inv_nonneg.mpr hp.le)
  rw [smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at h2
  convert h2.smul (inv_nonneg.mpr (rD_pos hd).le) using 1
  rw [majorant,alpha,anti,pt_smul,pt_smul, pt_add,pt_smul,pt_smul,pt_smul,pt_sub,
      pt_one,div_eq_mul_inv]
  module

lemma majorant_minus {d : ℕ} (hd : 2 ≤ d) :
    (pt (majorant d) - pt (alpha d)).PosSemidef := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have h1 : 0 ≤ 1 - 1/(d:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have h2 := (pt_swap_pos (A := Fin d)).smul h1
  convert h2.smul (inv_nonneg.mpr (rD_pos hd).le) using 1
  rw [majorant,alpha,anti,pt_smul,pt_smul, pt_add,pt_smul,pt_smul,pt_smul,pt_sub]
  simp only [div_eq_mul_inv]
  module

lemma omega_purifies {d : ℕ} (hd : 2 ≤ d) : omega d * (omega d)ᴴ = alpha d := by
  rw [omega,conjTranspose_smul,star_trivial,anti_h.eq,Matrix.smul_mul,Matrix.mul_smul,
      anti_sq, smul_smul,← pow_two,Real.sq_sqrt (inv_nonneg.mpr (rD_pos hd).le),alpha]

lemma omega_norm {d : ℕ} (hd : 2 ≤ d) : hs (omega d) = 1 := by
  rw [hs,omega_purifies hd,alpha_trace hd]

lemma omega_right {d : ℕ} (hd : 2 ≤ d) : (omega d)ᴴ * omega d = alpha d := by
  rw [show (omega d)ᴴ = omega d by rw [omega,conjTranspose_smul,star_trivial,anti_h.eq]]
  simpa only [omega,conjTranspose_smul,star_trivial,anti_h.eq] using omega_purifies hd

def majorantN (d n : ℕ) : Op (Party d n × Party d n) :=
  bk (fun _ : Fin n => majorant d)
def globalTest (d n : ℕ) : Op (Party d n × Party d n) := manyAnti (Fin n) (Fin d)

lemma target_norm {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : hs (target d n) = 1 := by
  rw [target,tk_norm]; simp [omega_norm hd]

lemma target_gram {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    target d n * (target d n)ᴴ = bk (fun _ : Fin n => alpha d) := by
  rw [target,gram_left]; simp_rw [omega_purifies hd]

lemma globalTest_exact {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    tr (globalTest d n * (target d n * (target d n)ᴴ)) = 1 := by
  have h := target_norm hd n
  rw [hs,target_gram hd] at h
  rw [globalTest,manyAnti,target_gram hd,bk_mul]
  simpa only [alpha, Matrix.mul_smul,anti_sq] using h

lemma globalTest_bound (d n : ℕ) : AcceptBound (globalTest d n) (theta^n) := by
  simpa only [Fintype.card_fin,globalTest] using! (anti_overlap (I := Fin n) (A := Fin d))

lemma target_ppt {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    pt (target d n * (target d n)ᴴ) ≤ pt (majorantN d n) := by
  rw [target_gram hd,majorantN,pt_bk,pt_bk]
  exact bk_dom (fun _ => majorant_plus hd) (fun _ => majorant_minus hd)

lemma majorantN_sep {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Sep (majorantN d n) := Sep.bk (fun _ => majorant_sep hd)

lemma majorantN_trace {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    tr (majorantN d n) = (1 + 2/(d:ℝ))^n := by
  rw [majorantN,bk_tr (fun _ => (majorant_sep hd).psd)]
  simp [majorant_tr hd]

end MREGS
end

/-! ## 7. Separation and single-copy testing -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

lemma hs_dom {X : Op A} (hx : X.IsHermitian) {r : ℝ} (hr : 0 < r)
    (h : hs X ≤ r^2) : X ≤ r • (1 : Op A) := by
  have hz := (le_trace (posSemidef_self_mul_conjTranspose X)).trans
    (scale_psd_le Matrix.PosSemidef.one h)
  rw [hx.eq] at hz
  have h1 := (Matrix.le_iff.mp hz).add
    (posSemidef_self_mul_conjTranspose (X - r • (1 : Op A)))
  have e : r^2 • (1 : Op A) - X * X + (X - r • 1) * (X - r • 1)ᴴ =
      (2*r) • (r • (1 : Op A) - X) := by
    simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,hx.eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
    module
  rw [e] at h1
  have h2 := h1.smul (inv_nonneg.mpr (by positivity : 0 ≤ 2*r))
  rw [smul_smul,inv_mul_cancel₀ (by positivity : 2*r ≠ 0),one_smul] at h2
  exact Matrix.le_iff.mpr h2

lemma bounded_herm {X : Op A} (hx : X.IsHermitian) :
    ∃ a : ℝ, 0 < a ∧ (a • (1 : Op A) - X).PosSemidef ∧ (a • (1 : Op A) + X).PosSemidef := by
  let a := hs X + 1
  have ha : 0 < a := by unfold a; linarith [hs_nonneg X]
  have hh : hs X ≤ a^2 := by unfold a; nlinarith [hs_nonneg X,sq_nonneg (hs X)]
  refine ⟨a,ha,Matrix.le_iff.mp (hs_dom hx ha hh),?_⟩
  have h1 := Matrix.le_iff.mp (hs_dom hx.neg ha (by simpa [hs] using hh))
  rwa [sub_neg_eq_add] at h1

/-- The identity is an order unit in the cone of separable operators. -/
def InteriorDirection (X : Op (A × B)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Sep (a • (1 : Op (A × B)) - X) ∧ Sep (a • (1 : Op (A × B)) + X)

lemma interior_zero : InteriorDirection (0 : Op (A × B)) := by
  refine ⟨1,one_pos,?_,?_⟩ <;> simpa using (sep_one (A := A) (B := B))

lemma InteriorDirection.add {X Y : Op (A × B)} (hx : InteriorDirection X)
    (hy : InteriorDirection Y) : InteriorDirection (X+Y) := by
  obtain ⟨a,ha,h1,h2⟩ := hx
  obtain ⟨b,hb,h3,h4⟩ := hy
  refine ⟨a+b,add_pos ha hb,?_,?_⟩
  · convert h1.add h3 using 1; module
  · convert h2.add h4 using 1; module

lemma InteriorDirection.sum {X : J → Op (A × B)} (h : ∀ i, InteriorDirection (X i)) :
    InteriorDirection (∑ i, X i) :=
  Finset.sum_induction _ _ (fun _ _ => InteriorDirection.add) interior_zero (fun i _ => h i)

lemma InteriorDirection.half {X : Op (A × B)} (h : InteriorDirection X) :
    InteriorDirection ((1/2:ℝ) • X) := by
  obtain ⟨a,ha,h1,h2⟩ := h
  refine ⟨a/2, by positivity, ?_, ?_⟩
  · convert h1.smul (by norm_num : (0:ℝ) ≤ 1/2) using 1; module
  · convert h2.smul (by norm_num : (0:ℝ) ≤ 1/2) using 1; module

lemma kron_sub_left (X Y : Op A) (W : Op B) :
    (X-Y) ⊗ₖ W = X ⊗ₖ W - Y ⊗ₖ W := by ext; simp [sub_mul]
lemma kron_sub_right (X : Op A) (W Z : Op B) :
    X ⊗ₖ (W-Z) = X ⊗ₖ W - X ⊗ₖ Z := by ext; simp [mul_sub]

lemma interior_product {X : Op A} {Y : Op B} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    InteriorDirection (X ⊗ₖ Y) := by
  obtain ⟨a,ha,h1,h2⟩ := bounded_herm hx
  obtain ⟨b,hb,h3,h4⟩ := bounded_herm hy
  refine ⟨a*b,mul_pos ha hb,?_,?_⟩
  · convert ((Sep.prod h1 h4).add (Sep.prod h2 h3)).smul (by norm_num : (0:ℝ) ≤ 1/2) using 1
    simp only [kron_sub_left,kron_sub_right,add_kronecker,kronecker_add,
      smul_kronecker,kronecker_smul,one_kronecker_one]
    module
  · convert ((Sep.prod h1 h3).add (Sep.prod h2 h4)).smul (by norm_num : (0:ℝ) ≤ 1/2) using 1
    simp only [kron_sub_left,kron_sub_right,add_kronecker,kronecker_add,
      smul_kronecker,kronecker_smul,one_kronecker_one]
    module

def herm (X : Op A) := X + Xᴴ
lemma herm_h (X : Op A) : (herm X).IsHermitian := by
  change (herm X)ᴴ = _
  rw [herm,conjTranspose_add,conjTranspose_conjTranspose,add_comm]

lemma herm_kron (X : Op A) (Y : Op B) : InteriorDirection (herm (X ⊗ₖ Y)) := by
  have h := (interior_product (herm_h X) (herm_h Y)).add
    (interior_product (herm_h (Complex.I • X)) (herm_h (-Complex.I • Y)))
  convert h.half using 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [herm,conjTranspose_kronecker, Matrix.add_apply,Matrix.smul_apply,
    kroneckerMap_apply,conjTranspose_apply,Complex.real_smul,smul_eq_mul,star_mul,star_neg,
    Complex.star_def,Complex.conj_I,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma interior_herm (X : Op (A × B)) : InteriorDirection (herm X) := by
  have e : herm X = ∑ i, ∑ j, herm (single i j (X i j)) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [herm,conjTranspose_sum,Finset.sum_add_distrib]
  rw [e]
  apply InteriorDirection.sum
  rintro ⟨i,j⟩
  apply InteriorDirection.sum
  rintro ⟨k,l⟩
  simpa only [single_kronecker_single,mul_one] using
    herm_kron (single i k (X (i,j) (k,l))) (single j l 1)

def dualTrace (f : Op A →L[ℝ] ℝ) : Op A := Matrix.of fun i j =>
  (f (single j i 1) : ℂ) - (f (single j i Complex.I) : ℂ) * Complex.I

lemma dual_single (f : Op A →L[ℝ] ℝ) (i j : A) (z : ℂ) :
    tr (dualTrace f * single i j z) = f (single i j z) := by
  have e : single i j z =
      z.re • (single i j 1 : Op A) + z.im • (single i j Complex.I : Op A) := by
    rw [smul_single,smul_single,← single_add,Complex.real_smul,Complex.real_smul,
      mul_one,Complex.re_add_im]
  conv_rhs => rw [e,map_add,map_smul,map_smul]
  rw [tr,trace_mul_comm,trace_single_mul]
  simp [dualTrace,Complex.mul_re,Complex.mul_im]

lemma dual_trace (f : Op A →L[ℝ] ℝ) (X : Op A) : tr (dualTrace f * X) = f X := by
  rw [matrix_eq_sum_single X]
  simp only [Finset.mul_sum,tr_sum,map_sum,dual_single]

lemma tr_adjoint (X : Op A) : tr Xᴴ = tr X := by
  simp [tr]

lemma dual_herm (f : Op A →L[ℝ] ℝ) {X : Op A} (h : X.IsHermitian) :
    tr (herm (dualTrace f) * X) = 2 * f X := by
  rw [herm,Matrix.add_mul,tr_add,← tr_adjoint ((dualTrace f)ᴴ * X),conjTranspose_mul,
    h.eq,conjTranspose_conjTranspose,tr_comm X,dual_trace,two_mul]

def sepCone (A B : Type) [Fintype A] [Fintype B] := {X : Op (A × B) | Sep X}

lemma sepConvex : Convex ℝ (sepCone A B) := by
  intro X hX Y hY a b ha hb _
  exact Sep.add ((show Sep X from hX).smul ha) ((show Sep Y from hY).smul hb)

lemma closedSeparation {X : Op (A × B)} (h : X ∉ closure (sepCone A B)) :
    ∃ f : Op (A × B) →L[ℝ] ℝ, f X < 0 ∧ ∀ S, Sep S → 0 ≤ f S := by
  open scoped Matrix.Norms.Frobenius in
    let : LocallyConvexSpace ℝ (Op (A × B)) :=
      NormedSpace.toLocallyConvexSpace (E := Op (A × B))
  obtain ⟨f,u,h1,h2⟩ := geometric_hahn_banach_point_closed sepConvex.closure isClosed_closure h
  have h3 := h2 0 (subset_closure (show (0 : Op (A × B)) ∈ sepCone A B from sep_zero))
  rw [map_zero] at h3
  refine ⟨f,h1.trans h3,?_⟩
  intro S hS
  by_contra! hs
  have t := h2 _ (subset_closure (show (u/f S) • S ∈ sepCone A B from
    hS.smul (div_pos_of_neg_of_neg h3 hs).le))
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hs.ne] at t
  exact (lt_irrefl _ t)

/-- A two-outcome test with separable effects. Its success probability on
the designated state exceeds 1/2, the bound on all separable states. -/
structure Witness (X : Op (A × B)) (M : Op (A × B)) : Prop where
  yes : Sep M
  no : Sep (1-M)
  good : 1/2 < tr (M * X)
  sound : AcceptBound M (1/2)

lemma has_witness {X : Op (A × B)} (hx : X.PosSemidef) (ht : tr X = 1)
    (h : X ∉ closure (sepCone A B)) : ∃ M, Witness X M := by
  obtain ⟨f,hn,hf⟩ := closedSeparation h
  obtain ⟨a,ha,hp,hm⟩ := interior_herm (dualTrace f)
  let M := (2*a)⁻¹ • (a • (1 : Op (A × B)) - herm (dualTrace f))
  have h1 : 0 < 2*a := by positivity
  have e {Y : Op (A × B)} (hy : Y.IsHermitian) :
      tr (M * Y) = (a * tr Y - 2 * f Y) / (2*a) := by
    unfold M
    rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,tr_smul,tr_sub,
       tr_smul,dual_herm f hy,div_eq_inv_mul]
  refine ⟨M,hp.smul (inv_nonneg.mpr h1.le),?_,?_,?_⟩
  · convert hm.smul (inv_nonneg.mpr h1.le) using 1
    unfold M
    rw [sub_eq_iff_eq_add,← smul_add]
    rw [show a • (1 : Op (A × B)) + herm (dualTrace f) +
          (a • 1 - herm (dualTrace f)) = (2*a) • (1 : Op (A × B)) by module]
    rw [smul_smul,inv_mul_cancel₀ h1.ne',one_smul]
  · rw [e hx.isHermitian,ht,lt_div_iff₀ h1]; linarith
  · intro S hs
    rw [e hs.psd.isHermitian,div_le_iff₀ h1]; linarith [hf S hs]

lemma approximate_majorant {X : Op (A × B)} (hx : X.PosSemidef) (ht : tr X = 1)
    (h : X ∈ closure (sepCone A B)) {ε : ℝ} (he : 0 < ε) :
    ∃ S, Sep S ∧ X ≤ S ∧ tr S ≤ 1 + ε := by
  let c := (Fintype.card (A × B) : ℝ)
  let r := ε / (c + 1)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hr : 0 < r := by unfold r; positivity
  have hr' : r * (c + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have ht' : Continuous (fun Y : Op (A × B) => tr Y) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hd : Continuous (fun Y : Op (A × B) => X - Y) := continuous_const.sub continuous_id
  have hn : Continuous (fun Y : Op (A × B) => hs (X-Y)) :=
    ht'.comp (hd.matrix_mul hd.matrix_conjTranspose)
  have ho := (isOpen_lt ht' (continuous_const (y := 1+r))).inter
    (isOpen_lt hn (continuous_const (y := r^2)))
  obtain ⟨Y,⟨hy',hb⟩,hy⟩ := (mem_closure_iff.mp h) _ ho
    (by constructor; exact ht.trans_lt (lt_add_of_pos_right _ hr); simp [hs,tr,hr])
  change tr Y < 1+r at hy'
  change hs (X-Y) < r^2 at hb
  change Sep Y at hy
  refine ⟨Y + r • 1, hy.add (sep_one.smul hr.le), ?_, ?_⟩
  · rw [add_comm]
    exact sub_le_iff_le_add.mp (hs_dom (hx.isHermitian.sub hy.psd.isHermitian) hr hb.le)
  · rw [tr_add,tr_smul,tr_one]
    change tr Y + r*c ≤ 1+ε
    linarith

end MREGS
end

/-! ## 8. Product effects on states correlated inside the laboratories -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

lemma Sep.cut {S : Op (A × B)} (hs : Sep S) (g : C → A) (h : D → B) :
    Sep (S.submatrix (Prod.map g h) (Prod.map g h)) := by
  induction hs with
  | prod hp hq => exact .prod (hp.submatrix g) (hq.submatrix h)
  | add _ _ h1 h2 => exact .add h1 h2

lemma Sep.reindex {S : Op (A × B)} (hs : Sep S) (g : C ≃ A) (h : D ≃ B) :
    Sep (S.submatrix (g.prodCongr h) (g.prodCongr h)) := hs.cut g h

lemma AcceptBound.reindex {T : Op (A × B)} {q : ℝ} (hp : AcceptBound T q)
    (g : C ≃ A) (h : D ≃ B) :
    AcceptBound (T.submatrix (g.prodCongr h) (g.prodCongr h)) q := by
  intro S hs
  have l := hp _ (hs.reindex g.symm h.symm)
  rw [tr_sub_eq] at l
  rw [← tr_sub_eq (g.prodCongr h) (T * _),← Matrix.submatrix_mul_equiv _ _ _ (g.prodCongr h) _] at l
  simp only [Matrix.submatrix_submatrix,← Equiv.prodCongr_symm,
    Equiv.symm_comp_self,Matrix.submatrix_id_id] at l
  exact l

def box (X : Op (A × B)) (Y : Op (C × D)) : Op ((A × C) × (B × D)) :=
  (X ⊗ₖ Y).submatrix (Equiv.prodProdProdComm A C B D) (Equiv.prodProdProdComm A C B D)

lemma box_eval (X : Op (A × B)) (Y : Op (C × D)) (i j : (A × C) × (B × D)) :
    box X Y i j = X (i.1.1,i.2.1) (j.1.1,j.2.1) * Y (i.1.2,i.2.2) (j.1.2,j.2.2) := rfl

lemma box_add (X : Op (A × B)) (Y Z : Op (C × D)) :
    box X (Y+Z) = box X Y + box X Z := by ext; simp [box_eval,mul_add]
lemma box_sum (X : Op (A × B)) (Y : J → Op (C × D)) :
    box X (∑ j, Y j) = ∑ j, box X (Y j) := by ext; simp [box_eval,Matrix.sum_apply,Finset.mul_sum]
lemma box_one :
    box (1 : Op (A × B)) (1 : Op (C × D)) = 1 := by
  rw [box,one_kronecker_one, Matrix.submatrix_one_equiv]

def squeeze (A : Type) [DecidableEq A] (u : Mat C Unit) : Mat A (A × C) :=
  Matrix.of fun i j => if j.1 = i then star (u j.2 ()) else 0

lemma squeeze_apply (u : Mat C Unit) (v : Mat D Unit)
    (i : A × B) (j : (A × C) × (B × D)) :
    (squeeze A u ⊗ₖ squeeze B v) i j = if (j.1.1,j.2.1) = i
      then star (u j.1.2 ()) * star (v j.2.2 ()) else 0 := by
  simp [kroneckerMap_apply,squeeze,Prod.ext_iff]
  split_ifs <;> simp_all

lemma squeeze_mul (X : Op (A × B)) (u : Mat C Unit) (v : Mat D Unit)
    (i : A × B) (j : (A × C) × (B × D)) :
    (X * (squeeze A u ⊗ₖ squeeze B v)) i j =
      X i (j.1.1,j.2.1) * (star (u j.1.2 ()) * star (v j.2.2 ())) := by
  simp only [Matrix.mul_apply,squeeze_apply,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

lemma box_rank_one (X : Op (A × B)) (u : Mat C Unit) (v : Mat D Unit) :
    box X ((u*uᴴ) ⊗ₖ (v*vᴴ)) =
      (squeeze A u ⊗ₖ squeeze B v)ᴴ * X * (squeeze A u ⊗ₖ squeeze B v) := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [box_eval,Matrix.mul_apply]
  simp only [squeeze_mul,conjTranspose_apply,squeeze_apply,apply_ite star,star_mul,star_star,
    star_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [Matrix.mul_apply,kroneckerMap_apply]
  ring

lemma box_trace_bound {X : Op (A × B)} {q : ℝ} (hx : AcceptBound X q)
    {Y : Op (C × D)} (hy : Sep Y) {S : Op ((A × C) × (B × D))} (hs : Sep S) :
    tr (box X Y * S) ≤ q * tr (box (1 : Op (A × B)) Y * S) := by
  induction hy with
  | prod hu hv =>
    obtain ⟨u,rfl⟩ := rank_one_decomp hu
    obtain ⟨v,rfl⟩ := rank_one_decomp hv
    simp only [kron_sum_left,kron_sum_right,box_sum,Finset.sum_mul,tr_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    rw [box_rank_one,box_rank_one,Matrix.mul_one]
    exact trace_bound_sep hs hx _ _
  | add _ _ h1 h2 =>
    rw [box_add,box_add,Matrix.add_mul,Matrix.add_mul,tr_add,tr_add,mul_add]
    exact add_le_add h1 h2

theorem AcceptBound.box {X : Op (A × B)} {Y : Op (C × D)} {p q : ℝ}
    (hx : AcceptBound X p) (hy : AcceptBound Y q) (hp : 0 ≤ p) (hy' : Sep Y) :
    AcceptBound (MREGS.box X Y) (p*q) := by
  intro S hs
  have hb := box_trace_bound hy (sep_one (A := A) (B := B))
    (hs.reindex (Equiv.prodComm C A) (Equiv.prodComm D B))
  rw [box_one,Matrix.one_mul,tr_sub_eq] at hb
  let e := (Equiv.prodComm A C).prodCongr (Equiv.prodComm B D)
  have he : MREGS.box (1 : Op (A × B)) Y =
      (MREGS.box Y (1 : Op (A × B))).submatrix e e := by
    ext i j; rw [box_eval,submatrix_apply,box_eval,mul_comm]; rfl
  have h0 : tr (MREGS.box (1 : Op (A × B)) Y * S) ≤ q * tr S := by
    rw [he, ← tr_sub_eq e.symm (_ * S), ← submatrix_mul_equiv _ _ _ e.symm _]
    rw [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
    exact hb
  exact (box_trace_bound hx hy' hs).trans
    ((mul_le_mul_of_nonneg_left h0 hp).trans_eq (mul_assoc p q _).symm)

section Product

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C D F G : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

lemma prod_point {M : Type} [CommMonoid M] (i : I) (f : I → M) :
    (∏ j, f j) = f i * ∏ j : {j // j ≠ i}, f j.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j = i)]
  congr 1
  simp
  exact congrArg f (default : {j // j = i}).property

lemma box_split (i : I) (X : ∀ j, Op (A j × B j)) :
    bk X = (box (X i) (bk (fun j : {j // j ≠ i} => X j.val))).submatrix
      ((Equiv.piSplitAt i A).prodCongr (Equiv.piSplitAt i B))
      ((Equiv.piSplitAt i A).prodCongr (Equiv.piSplitAt i B)) := by
  ext x y
  rw [submatrix_apply,box_eval]
  unfold bk kron
  rw [submatrix_apply,of_apply,prod_point i]
  rfl

lemma AcceptBound.bk {X : ∀ i, Op (A i × B i)} {p : I → ℝ} (hx : ∀ i, AcceptBound (X i) (p i))
    (hs : ∀ i, Sep (X i)) (hp : ∀ i, 0 ≤ p i) :
    AcceptBound (MREGS.bk X) (∏ i, p i) := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl e =>
      have ex : X = (fun i => 1) := funext (fun i => isEmptyElim i)
      rw [ex,bk_one,Fintype.prod_empty]
      intro S _
      simp
    | inr e =>
      obtain ⟨i⟩ := e
      have lt : Fintype.card {j // j ≠ i} < n :=
        hn ▸ Fintype.card_subtype_lt (x := i) (p := fun j => j ≠ i) (not_not.mpr rfl)
      have hy := ih _ lt (I := {j // j ≠ i})
        (A := fun j => A j.val) (B := fun j => B j.val)
        (X := fun j => X j.val) (p := fun j => p j.val)
        (fun j => hx j.val) (fun j => hs j.val) (fun j => hp j.val) rfl
      rw [prod_point i p,box_split i]
      exact ((hx i).box hy (hp i) (Sep.bk (fun j => hs j.val))).reindex _ _

end Product

end MREGS
end

/-! ## 9. Exponentially reliable tests for catalogues -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

def weighted (M : Bool → Op A) (w : Bool → ℝ) := ∑ b, w b • M b

/-- A likelihood-ratio test specified by two opposite moment bounds.
On separable inputs the weight has mean at most q. On the target,
the reciprocal weight has mean at most q. -/
structure Trial (X : Op (A × B)) where
  M : Bool → Op (A × B)
  w : Bool → ℝ
  q : ℝ
  sep : ∀ b, Sep (M b)
  complete : ∑ b, M b = 1
  wt : ∀ b, 0 < w b
  qpos : 0 < q
  qle : q ≤ 1
  sound : AcceptBound (weighted M w) q
  hit : tr (weighted M (fun b => (w b)⁻¹) * X) ≤ q

lemma weighted_sep {M : Bool → Op (A × B)} (h : ∀ b, Sep (M b)) {w : Bool → ℝ}
    (hw : ∀ b, 0 < w b) : Sep (weighted M w) :=
  Sep.sum (fun b => (h b).smul (hw b).le)

def idle (X : Op (A × B)) (ht : tr X = 1) : Trial X where
  M b := if b then 1 else 0
  w _ := 1
  q := 1
  sep := by rintro (_|_); exact sep_zero; exact sep_one
  complete := by simp
  wt _ := one_pos
  qpos := one_pos
  qle := le_rfl
  sound := by intro S _; simp [weighted]
  hit := by simp [weighted,ht]

lemma tr_effect_le {X Y : Op A} (hx : X.PosSemidef) (ht : tr X = 1) (hy : Y ≤ 1) :
    tr (Y * X) ≤ 1 := by
  rw [tr_comm]
  exact (tr_mul_mono hy hx).trans_eq (by rw [Matrix.mul_one,ht])

def trialWt (t : ℝ) (b : Bool) : ℝ := if b then 1 + t else 1 - t - t^2

def trialMeasure (M : Op A) (b : Bool) : Op A := if b then M else 1 - M

lemma trial_mean (M : Op A) (w : Bool → ℝ) (X : Op A) :
    tr (weighted (trialMeasure M) w * X) =
      w true * tr (M*X) + w false * (tr X - tr (M*X)) := by
  simp [weighted,trialMeasure,Matrix.add_mul,tr_add,tr_smul,
    Matrix.sub_mul,tr_sub]

lemma trial_wt_pos {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/4) : ∀ b, 0 < trialWt t b := by
  rintro (_|_) <;> simp [trialWt] <;> nlinarith
lemma trial_q_pos {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/4) : 0 < 1 - t^2/2 := by
  nlinarith

lemma trial_hit_num {t p : ℝ} (ht : 0 < t) (hb : t ≤ 1/4) (hp : p = 1/2 + 2*t) :
    (trialWt t true)⁻¹ * p + (trialWt t false)⁻¹ * (1-p) ≤ 1 - t^2/2 := by
  have h0 : 0 < 1 + t := by positivity
  have h1 : 0 < 1 - t - t^2 := trial_wt_pos ht hb false
  rw [hp]
  change (1+t)⁻¹ * _ + (1-t-t^2)⁻¹ * _ ≤ _
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma trial_sound_num {t p s : ℝ} (ht : 0 < t) (hp : p ≤ 1/2 * s) :
    trialWt t true * p + trialWt t false * (s - p) ≤ (1 - t^2/2)*s := by
  change (1+t) * p + (1-t-t^2) * (s-p) ≤ _
  linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*t+t^2 by positivity)]

lemma trial_of_witness {X M : Op (A × B)} (hx : X.PosSemidef) (ht : tr X = 1)
    (h : Witness X M) : ∃ z : Trial X, z.q < 1 := by
  let t := (tr (M*X)-1/2)/2
  have h1 : 0 < t := by unfold t; linarith [h.good]
  have h2 : t ≤ 1/4 := by
    unfold t; linarith [tr_effect_le hx ht (Matrix.le_iff.mpr h.no.psd)]
  refine ⟨⟨trialMeasure M,trialWt t,1-t^2/2,?_,?_,trial_wt_pos h1 h2,
    trial_q_pos h1 h2,by linarith [sq_nonneg t],?_,?_⟩,?_⟩
  · rintro (_|_); exact h.no; exact h.yes
  · simp [trialMeasure]
  · intro S hs; rw [trial_mean]; exact trial_sound_num h1 (h.sound S hs)
  · rw [trial_mean,ht]
    exact trial_hit_num h1 h2 (by unfold t; ring)
  · change 1-t^2/2 < 1; nlinarith

lemma accept_mono {X Y : Op (A × B)} {p : ℝ} (h : X ≤ Y) (hY : AcceptBound Y p) :
    AcceptBound X p := by
  intro S hs
  have l := tr_mul_mono h hs.psd
  rw [tr_comm S,tr_comm S] at l
  exact l.trans (hY S hs)

lemma weight_ineq {w : ℝ} (hw : 0 < w) : 1 - min 1 w ≤ w⁻¹ := by
  rcases le_total 1 w with h|h
  · rw [min_eq_left h,sub_self]; exact inv_nonneg.mpr hw.le
  · rw [min_eq_right h]
    exact (sub_le_self 1 hw.le).trans (one_le_inv₀ hw |>.mpr h)

section Independent

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C D F G : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

variable {X : ∀ i, Op (A i × B i)}
def testAtom (z : ∀ i, Trial (X i)) (f : I → Bool) := bk fun i => (z i).M (f i)
def testWeight (z : ∀ i, Trial (X i)) (f : I → Bool) := ∏ i, (z i).w (f i)
def testRate (z : ∀ i, Trial (X i)) := ∏ i, (z i).q
def jointTest (z : ∀ i, Trial (X i)) :=
  ∑ f : I → Bool, min 1 (testWeight z f) • testAtom z f

lemma atom_sep (z : ∀ i, Trial (X i)) (f : I → Bool) :
    Sep (testAtom z f) := Sep.bk fun i => (z i).sep (f i)
lemma weight_pos (z : ∀ i, Trial (X i)) (f : I → Bool) :
    0 < testWeight z f := Finset.prod_pos fun i _ => (z i).wt (f i)
lemma rate_pos (z : ∀ i, Trial (X i)) : 0 < testRate z :=
  Finset.prod_pos fun i _ => (z i).qpos

lemma test_complete (z : ∀ i, Trial (X i)) :
    ∑ f : I → Bool, testAtom z f = 1 := by
  unfold testAtom
  rw [← bk_sum (fun i => (z i).M)]
  simp_rw [fun i => (z i).complete]
  exact bk_one A B

lemma jointTest_sep (z : ∀ i, Trial (X i)) : Sep (jointTest z) := by
  apply Sep.sum; intro f
  exact (atom_sep z f).smul (le_min zero_le_one (weight_pos z f).le)

lemma jointTest_le (z : ∀ i, Trial (X i)) : jointTest z ≤ 1 := by
  refine le_trans ?_ (test_complete z).le
  apply Finset.sum_le_sum
  intro f _
  simpa only [one_smul] using scale_psd_le (atom_sep z f).psd (min_le_left 1 (testWeight z f))

lemma weighted_all (z : ∀ i, Trial (X i)) (w : I → Bool → ℝ) :
    bk (fun i => weighted (z i).M (w i)) =
      ∑ f : I → Bool, (∏ i, w i (f i)) • testAtom z f := by
  unfold weighted
  rw [bk_sum]; simp_rw [bk_smul]
  rfl

lemma jointTest_sound (z : ∀ i, Trial (X i)) :
    AcceptBound (jointTest z) (testRate z) := by
  have h := AcceptBound.bk (fun i => (z i).sound)
    (fun i => weighted_sep (z i).sep (z i).wt) (fun i => (z i).qpos.le)
  refine accept_mono ?_ h
  rw [weighted_all]
  exact Finset.sum_le_sum fun f _ => scale_psd_le (atom_sep z f).psd
    (min_le_right 1 (testWeight z f))

lemma jointTest_hit (z : ∀ i, Trial (X i)) (hx : ∀ i, (X i).PosSemidef) :
    tr ((1 - jointTest z) * bk X) ≤ testRate z := by
  let R := fun i => weighted (z i).M (fun b => ((z i).w b)⁻¹)
  have hr (i : I) : (R i).PosSemidef :=
    (weighted_sep (z i).sep (fun b => inv_pos.mpr ((z i).wt b))).psd
  have h1 : 1 - jointTest z ≤ bk R := by
    unfold R jointTest
    rw [← test_complete z,← Finset.sum_sub_distrib,weighted_all]
    apply Finset.sum_le_sum
    intro f _
    rw [Finset.prod_inv_distrib]
    have l := scale_psd_le (atom_sep z f).psd (weight_ineq (weight_pos z f))
    rw [sub_smul,one_smul] at l
    exact l
  have h2 := tr_mul_mono h1 (bk_pos hx)
  rw [tr_comm (bk X),tr_comm (bk X),bk_tr_mul
    (fun i => (hr i).isHermitian) (fun i => (hx i).isHermitian)] at h2
  exact h2.trans (Finset.prod_le_prod₀
    (fun i _ => tr_mul_pos (hr i) (hx i)) (fun i _ => (z i).hit))

theorem test_amplification (z : ∀ i, Trial (X i)) (hx : ∀ i, (X i).PosSemidef)
    (ht : ∀ i, tr (X i) = 1) :
    ∃ T : Op (Ax A × Ax B), T.PosSemidef ∧ T ≤ 1 ∧ (pt T).PosSemidef ∧
      AcceptBound T (∏ i, (z i).q) ∧ 1 - tr (T * bk X) ≤ ∏ i, (z i).q := by
  refine ⟨jointTest z,(jointTest_sep z).psd, jointTest_le z,(jointTest_sep z).pt_pos,
      jointTest_sound z,?_⟩
  have l := jointTest_hit z hx
  rwa [Matrix.sub_mul,Matrix.one_mul,tr_sub,bk_tr hx,
    show (∏ i, tr (X i)) = 1 from Finset.prod_eq_one fun i _ => ht i] at l

end Independent

/-- For each fixed marginal, the unrestricted formation cost is bounded by
a state-dependent finite multiple of the local testing exponent. -/
structure Budget (X : Op (A × B)) where
  z : Trial X
  c : ℝ
  cpos : 0 ≤ c
  cost : ∀ ε : ℝ, 0 < ε → ∃ S, Sep S ∧ X ≤ S ∧ tr S ≤ Real.exp (c * (-Real.log z.q) + ε)

lemma budget_exists {X : Op (A × B)} (hx : X.PosSemidef) (ht : tr X = 1) :
    Nonempty (Budget X) := by
  by_cases h : X ∈ closure (sepCone A B)
  · refine ⟨⟨idle X ht,0,le_rfl,?_⟩⟩
    intro ε he
    obtain ⟨S,hs,h1,h2⟩ := approximate_majorant hx ht h he
    refine ⟨S,hs,h1,h2.trans ?_⟩
    rw [zero_mul,zero_add,add_comm]
    exact Real.add_one_le_exp _
  · obtain ⟨M,hm⟩ := has_witness hx ht h
    obtain ⟨z,hz⟩ := trial_of_witness hx ht hm
    have l := neg_pos.mpr (Real.log_neg z.qpos hz)
    let n := (Fintype.card (A × B) : ℝ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    refine ⟨⟨z,n / (- Real.log z.q), div_nonneg hn l.le,?_⟩⟩
    intro ε he
    have hle := le_trace hx
    rw [ht,one_smul] at hle
    refine ⟨1,sep_one,hle,?_⟩
    rw [tr_one,div_mul_cancel₀ _ l.ne']
    exact le_trans (show n ≤ n + ε + 1 by linarith) (Real.add_one_le_exp _)

def exponent {X : Op (A × B)} (z : Budget X) : ℝ := -Real.log z.z.q
lemma exponent_nonneg {X : Op (A × B)} (z : Budget X) : 0 ≤ exponent z :=
  neg_nonneg.mpr (Real.log_nonpos z.z.qpos.le z.z.qle)
lemma exp_exponent {X : Op (A × B)} (z : Budget X) :
    Real.exp (-exponent z) = z.z.q := by rw [exponent,neg_neg,Real.exp_log z.z.qpos]

end MREGS
end

/-! ## 10. Concentration for independent finite Schmidt laws -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

open Real
def info (p : ℝ) := -Real.log p
def ent (p : A → ℝ) := ∑ i, p i * info (p i)
def moment (p : A → ℝ) (s t : ℝ) := ∑ i, p i * exp (t * (info (p i) - s))

lemma exp_quad {x y : ℝ} (h : |x| ≤ y) (h1 : y ≤ 1) :
    exp x ≤ 1 + x + y^2 := by
  have l := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans h1))).2
  have r := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at r; linarith

lemma moment_single {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {B : ℝ} (hb : ∀ i, |info (p i) - ent p| ≤ B)
    {t : ℝ} (h : |t| *B ≤ 1) :
    moment p (ent p) t ≤ exp (t^2 * B^2) := by
  have hh (i : A) : |t * (info (p i) - ent p)| ≤ |t| * B := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg t)
  calc
    _ ≤ ∑ i, p i * (1+t*(info (p i)-ent p)+(|t| *B)^2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (exp_quad (hh i) h) (hp i))
    _ = t^2 * B^2 + 1 := by
      simp only [mul_add,mul_one,mul_pow,sq_abs,Finset.sum_add_distrib,
        ← Finset.sum_mul,mul_left_comm (p _) t,← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,ht]
      unfold ent
      ring
    _ ≤ _ := Real.add_one_le_exp _

section Joint

variable {I : Type} [Fintype I] [DecidableEq I]
    {U V W D F G : I → Type}
    [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

def sample (p : ∀ i, U i → ℝ) (x : Ax U) := ∏ i, p i (x i)
def jointMean (p : ∀ i, U i → ℝ) := ∑ i, ent (p i)

lemma sample_sum {p : ∀ i, U i → ℝ} (h : ∀ i, ∑ a, p i a = 1) :
    ∑ x, sample p x = 1 := by
  unfold sample
  rw [← Fintype.prod_sum p]
  exact Finset.prod_eq_one (fun i _ => h i)

lemma moment_joint (p : ∀ i, U i → ℝ) (t : ℝ) :
    moment (sample p) (jointMean p) t = ∏ i, moment (p i) (ent (p i)) t := by
  unfold moment
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold sample jointMean
  rw [Finset.prod_mul_distrib]
  by_cases h : ∏ i, p i (x i) = 0
  · rw [h,zero_mul,zero_mul]
  · unfold info
    rw [Real.log_prod (Finset.prod_ne_zero_iff.mp h),← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum,Real.exp_sum]

lemma joint_bound {p : ∀ i, U i → ℝ} (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ a, p i a = 1)
    {B : ℝ} (hb : ∀ i a, |info (p i a) - ent (p i)| ≤ B) {t : ℝ} (h : |t| *B ≤ 1) :
    moment (sample p) (jointMean p) t ≤ exp (Fintype.card I * (t^2 * B^2)) := by
  rw [moment_joint,Real.exp_nat_mul]
  have l : (∏ i, moment (p i) (ent (p i)) t) ≤ ∏ _i : I, exp (t^2*B^2) :=
    Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg (hp i x) (Real.exp_pos _).le)
      (fun i _ => moment_single (hp i) (ht i) (hb i) h)
  simpa using l

end Joint

/-- Keep a Schmidt coefficient iff its surprisal is between l and u.
The positive lower bound on the probability excludes zero modes. -/
def keep (l u p : ℝ) : ℝ :=
  if exp (-u) ≤ p ∧ p ≤ exp (-l) then 1 else 0

lemma keep_bit (l u p : ℝ) : keep l u p = 0 ∨ keep l u p = 1 := by
  unfold keep; split <;> simp

lemma keep_mass {p : ℝ} (hp : 0 ≤ p) (l u : ℝ) : keep l u p ≤ exp u * p := by
  unfold keep
  split
  next h =>
    calc
      1 = exp u * exp (-u) := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos _).le
  next => exact mul_nonneg (Real.exp_pos _).le hp

lemma keep_rank {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (l u : ℝ) : (∑ i, keep l u (p i)) ≤ exp u := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => keep_mass (hp i) l u)
  rwa [← Finset.mul_sum,h,mul_one] at ht

lemma keep_peak (p l u : ℝ) : keep l u p * p * keep l u p ≤ exp (-l) := by
  unfold keep
  split
  next h => simpa using h.2
  next => simpa using (Real.exp_pos (-l)).le

lemma keep_error {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (l u s : ℝ) :
    p * (1 - keep l u p) ≤
      exp (t*(s-u)) * (p * exp (t*(info p-s))) +
      exp (t*(l-s)) * (p * exp ((-t)*(info p-s))) := by
  rcases hp.eq_or_lt with e|h
  · subst p; simp
  have h1 : exp (t*(s-u)) * (p * exp (t*(info p-s))) = p * exp (t*(info p-u)) := by
    rw [mul_left_comm,← Real.exp_add]; congr 2; ring
  have h2 : exp (t*(l-s)) * (p * exp ((-t)*(info p-s))) = p * exp (t*(l-info p)) := by
    rw [mul_left_comm,← Real.exp_add]; congr 2; ring
  rw [h1,h2,← mul_add]
  apply mul_le_mul_of_nonneg_left _ h.le
  unfold keep
  split
  · rw [sub_self]; positivity
  next hn =>
    rw [sub_zero]
    by_cases hpu : exp (-u) ≤ p
    · have hg := (Real.lt_log_iff_exp_lt h).mpr (lt_of_not_ge (fun e => hn ⟨hpu,e⟩))
      have he : 0 ≤ t*(l-info p) := mul_nonneg ht.le (by unfold info; linarith)
      exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.one_le_exp he)
    · have hg := (Real.log_lt_iff_lt_exp h).mpr (lt_of_not_ge hpu)
      have he : 0 ≤ t*(info p-u) := mul_nonneg ht.le (by unfold info; linarith)
      exact le_add_of_le_of_nonneg (Real.one_le_exp he) (Real.exp_pos _).le

lemma keep_error_sum {p : A → ℝ} {t : ℝ} (hp : ∀ i, 0 ≤ p i) (ht : 0 < t) (l u s : ℝ) :
    (∑ i, p i * (1 - keep l u (p i))) ≤
      exp (t*(s-u)) * moment p s t + exp (t*(l-s)) * moment p s (-t) := by
  unfold moment
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => keep_error (hp i) ht l u s)

lemma tilt_exists {B D δ : ℝ} (hB : 0 < B) (hD : 0 < D) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t*B ≤ 1 ∧ D*(t^2*B^2) ≤ t*δ/4 := by
  let t := min (1/B) (δ/(4*D*B^2))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,(le_div_iff₀ hB).mp (min_le_left _ _),?_⟩
  have h : t * (4*D*B^2) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_left h ht.le]

lemma tilt_piece {s t n δ k D B m : ℝ} (ht : 0 < t) (hn : 0 ≤ n)
    (hm : m ≤ exp (k * (t^2 * B^2))) (hk : k ≤ n * D)
    (hb : D*(t^2*B^2) ≤ t*δ/4) (hs : s ≤ -(n*δ/2)) :
    exp (t*s) * m ≤ exp (-(t*δ/4)*n) := by
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hs ht.le,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ t^2*B^2 by positivity),
    mul_le_mul_of_nonneg_left hb hn]

section Concentration
variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

lemma concentrate {p : ∀ i, U i → ℝ} (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ a, p i a = 1)
    {B : ℝ} (hb : ∀ i a, |info (p i a) - ent (p i)| ≤ B)
    {s t δ D : ℝ} {n : ℕ} (ht0 : 0 < t) (h1 : t*B ≤ 1)
    (h2 : D*(t^2*B^2) ≤ t*δ/4) (hk : (Fintype.card I : ℝ) ≤ n*D)
    (hl : n*(s-δ/2) ≤ jointMean p) (hu : jointMean p ≤ n*(s+δ/2)) :
    (∑ x, sample p x * (1 - keep (n*(s-δ)) (n*(s+δ)) (sample p x))) ≤
      2 * exp (-(t*δ/4)*n) := by
  have hj : ∀ x, 0 ≤ sample p x := fun x => Finset.prod_nonneg fun i _ => hp i (x i)
  have m1 := joint_bound hp ht hb (t := t) (by rwa [abs_of_pos ht0])
  have m2 := joint_bound hp ht hb (t := -t) (by rwa [abs_neg,abs_of_pos ht0])
  rw [neg_sq] at m2
  refine (keep_error_sum hj ht0 _ _ (jointMean p)).trans ?_
  rw [two_mul]
  exact add_le_add (tilt_piece ht0 (Nat.cast_nonneg n) m1 hk h2 (by linarith))
    (tilt_piece ht0 (Nat.cast_nonneg n) m2 hk h2 (by linarith))
end Concentration

end MREGS
end

/-! ## 11. Typical spectral projections -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

open Real
def inBasis (U : Op C) (p : C → ℝ) := U * diagR p * Uᴴ

lemma inBasis_h (U : Op C) (p : C → ℝ) : (inBasis U p).IsHermitian := by
  have h : (diagR p)ᴴ = diagR p := by
    ext i j; by_cases e : i = j <;> simp [diagR,e,Ne.symm]
  change (inBasis U p)ᴴ = _
  rw [inBasis,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      h,Matrix.mul_assoc]

lemma inBasis_mul {U : Op C} (h : Uᴴ * U = 1) (p q : C → ℝ) :
    inBasis U p * inBasis U q = inBasis U (fun i => p i * q i) := by
  unfold inBasis
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,h,Matrix.one_mul,← Matrix.mul_assoc (diagR p),diagR_mul]

lemma inBasis_one {U : Op C} (h : U * Uᴴ = 1) (r : ℝ) :
    inBasis U (fun _ => r) = r • (1 : Op C) := by
  rw [inBasis,diagR_const,Matrix.mul_smul, Matrix.mul_one,Matrix.smul_mul,h]

lemma inBasis_trace {U : Op C} (h : Uᴴ * U = 1) (p : C → ℝ) :
    tr (inBasis U p) = ∑ i, p i := by
  rw [inBasis,tr_cycle,h,Matrix.one_mul,diagR_tr]

lemma inBasis_sub {U : Op C} (h : U * Uᴴ = 1) (p : C → ℝ) :
    1 - inBasis U p = inBasis U (fun i => 1 - p i) := by
  conv_lhs => lhs; rw [← one_smul ℝ (1 : Op C),← inBasis_one h]
  unfold inBasis diagR
  rw [← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
  simp only [Complex.ofReal_sub]

lemma inBasis_le {U : Op C} (h : U * Uᴴ = 1) {p : C → ℝ} {c : ℝ} (hp : ∀ i, p i ≤ c) :
    inBasis U p ≤ c • (1 : Op C) := by
  rw [← inBasis_one h]
  exact conj_le (diagR_le hp) U

structure Spectrum (X : Mat A C) where
  U : Op C
  p : C → ℝ
  un : Uᴴ * U = 1
  un' : U * Uᴴ = 1
  nonneg : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  diag : Xᴴ * X = inBasis U p

lemma spectrum_exists {X : Mat A C} (hx : hs X = 1) : Nonempty (Spectrum X) := by
  obtain ⟨U,p,h1,h2,h3,h4,h5⟩ := spec (posSemidef_conjTranspose_mul_self X)
  refine ⟨⟨U,p,h1,h2,h3,?_,h4⟩⟩
  rw [← h5,hs_gram,hx]

def spectralCut {X : Mat A C} (S : Spectrum X) (l u : ℝ) :=
  inBasis S.U (fun i => keep l u (S.p i))

lemma spectralCut_h {X : Mat A C} (S : Spectrum X) (l u : ℝ) :
    (spectralCut S l u).IsHermitian := inBasis_h _ _

lemma spectralCut_sq {X : Mat A C} (S : Spectrum X) (l u : ℝ) :
    spectralCut S l u * spectralCut S l u = spectralCut S l u := by
  rw [spectralCut,inBasis_mul S.un]
  congr 1; funext i
  rcases keep_bit l u (S.p i) with h|h <;> simp [h]

lemma spectralCut_rank {X : Mat A C} (S : Spectrum X) (l u : ℝ) :
    tr (spectralCut S l u) ≤ exp u := by
  rw [spectralCut,inBasis_trace S.un]
  exact keep_rank S.nonneg S.mass l u

lemma spectralCut_peak {X : Mat A C} (S : Spectrum X) (l u : ℝ) :
    (X * spectralCut S l u)ᴴ * (X * spectralCut S l u) ≤ exp (-l) • (1 : Op C) := by
  rw [conjTranspose_mul,(spectralCut_h S l u).eq,← Matrix.mul_assoc,
     Matrix.mul_assoc _ Xᴴ X,S.diag,spectralCut,inBasis_mul S.un,inBasis_mul S.un]
  exact inBasis_le S.un' (fun i => keep_peak _ _ _)

lemma spectralCut_error {X : Mat A C} (S : Spectrum X) (l u : ℝ) :
    hs (X - X * spectralCut S l u) = ∑ i, S.p i * (1 - keep l u (S.p i)) := by
  let P := spectralCut S l u
  have he : (1-P)*(1-P)ᴴ = 1-P := by
    have h : Pᴴ = P := (spectralCut_h S l u).eq
    have h' : P*P = P := spectralCut_sq S l u
    rw [conjTranspose_sub,conjTranspose_one,h,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      Matrix.one_mul,h',sub_self,sub_zero]
  rw [show X-X*P = X*(1-P) by rw [Matrix.mul_sub,Matrix.mul_one],hs_right,he,tr_comm,
    S.diag]
  unfold P spectralCut
  rw [inBasis_sub S.un',inBasis_mul S.un,inBasis_trace S.un]

/-- A pair of exponential spectral bounds and an exponentially small
squared norm loss for the C-register projection. -/
def Typical (X : Mat A C) (n : ℕ) (s δ κ : ℝ) : Prop :=
  ∃ P : Op C, P.IsHermitian ∧ P*P = P ∧ tr P ≤ exp (n*(s+δ)) ∧
    (X*P)ᴴ * (X*P) ≤ exp (-(n*(s-δ))) • (1 : Op C) ∧ hs (X-X*P) ≤ 2*exp (-κ*n)

section Multi

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C D F G : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (D i)] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (G i)]

lemma kron_diag (p : ∀ i, C i → ℝ) :
    kron (fun i => diagR (p i)) = diagR (sample p) := by
  ext x y
  simp only [kron,Matrix.of_apply,diagR,diagonal_apply,Fintype.prod_ite_zero,sample,
    Complex.ofReal_prod,funext_iff]

variable {X : ∀ i, Mat (A i × B i) (C i)}
def Spectrum.tensor (E : ∀ i, Spectrum (X i)) : Spectrum (tk X) where
  U := kron (fun i => (E i).U)
  p := sample (fun i => (E i).p)
  un := by rw [kron_adj,kron_mul]; simp_rw [fun i => (E i).un]; exact kron_one C
  un' := by rw [kron_adj,kron_mul]; simp_rw [fun i => (E i).un']; exact kron_one C
  nonneg x := Finset.prod_nonneg (fun i _ => (E i).nonneg (x i))
  mass := sample_sum (fun i => (E i).mass)
  diag := by
    rw [gram_right,inBasis,← kron_diag,kron_adj,kron_mul,kron_mul]
    simp_rw [fun i => (E i).diag]; rfl

theorem typical_tensor (E : ∀ i, Spectrum (X i))
    {b : ℝ} (hb : ∀ i a, |info ((E i).p a) - ent (E i).p| ≤ b)
    {s t δ d : ℝ} {n : ℕ} (ht0 : 0 < t) (h1 : t*b ≤ 1)
    (h2 : d*(t^2*b^2) ≤ t*δ/4) (hk : (Fintype.card I : ℝ) ≤ n*d)
    (hl : n*(s-δ/2) ≤ ∑ i, ent (E i).p) (hu : (∑ i, ent (E i).p) ≤ n*(s+δ/2)) :
    Typical (tk X) n s δ (t*δ/4) := by
  let W := Spectrum.tensor E
  let l : ℝ := n*(s-δ)
  let u : ℝ := n*(s+δ)
  refine ⟨spectralCut W l u,spectralCut_h W l u,spectralCut_sq W l u,spectralCut_rank W l u,
    spectralCut_peak W l u,?_⟩
  rw [spectralCut_error]
  exact concentrate (fun i => (E i).nonneg) (fun i => (E i).mass)
    hb ht0 h1 h2 hk hl hu

end Multi

end MREGS
end

/-! ## 12. Exponential bounds for sequences of conversions -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype F] [Fintype G] [Fintype J] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G]

open Real Filter
open scoped Topology
/-- Physical channel convention: A and B are arbitrary local Kraus
factors, L is the plain transpose of the C factor. For a pure target the
squared fidelity is the sum of squared branch amplitudes. -/
def FidelityBound (X : Mat (A × B) C) (Y : Mat (F × G) D) (r : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (R : J → Mat F A) (W : J → Mat G B) (L : J → Mat C D),
    Complete (fun j => R j ⊗ₖ W j) L →
      (∑ j, ‖trace (Yᴴ * ((R j ⊗ₖ W j) * X * L j))‖ ^ 2) ≤ r

/-- With d ≥ 0 the no-test inequality already gives the desired budget.
Otherwise the pair of operators certified below is required. -/
def Comparison (X : Mat (A × B) C) (Y : Mat (F × G) D) (n : ℕ) (d η : ℝ) : Prop :=
  0 ≤ d ∨
    ∃ (S : Op (A × B)) (T : Op (F × G)) (p : ℝ), Sep S ∧ T.PosSemidef ∧ T ≤ 1 ∧
      (X*Xᴴ ≤ S ∨ pt (X*Xᴴ) ≤ pt S ∧ (pt T).PosSemidef) ∧ AcceptBound T p ∧
      tr S * p ≤ exp (n*d) ∧ 1 - tr (T * (Y*Yᴴ)) ≤ 2 * exp (-η*n)

lemma exp_err {a b : ℝ} (h : a ≤ b) (n : ℕ) :
    2 * exp (-b*n) ≤ 2 * exp (-a*n) :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg n))) (by norm_num)

lemma exp_prod {x s δ v d γ : ℝ} {n : ℕ} (hx : x ≤ exp (n*(s+δ)))
    (h : s + δ - (v-δ) + d ≤ -γ) :
    x * exp (-(n*(v-δ))) * exp (n*d) ≤ 2 * exp (-γ*n) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add]
  calc
    _ ≤ exp (-γ*n) := Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h hn])
    _ ≤ _ := by linarith [Real.exp_pos (-γ*n)]

lemma four_sq {v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) (h : v ≤ 4*Real.sqrt (2*r)) :
    v^2 ≤ 32*r := by
  have l := pow_le_pow_left₀ hv h 2
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*r)] at l
  linarith

theorem finite_bound {X : Mat (A × B) C} {Y : Mat (F × G) D} (hx : hs X = 1) (hy : hs Y = 1)
    {n : ℕ} {s v δ d η κ ι γ : ℝ}
    (hu : Typical X n s δ κ) (hw : Typical Y n v δ ι)
    (hc : Comparison X Y n d η) (hγ : γ ≤ κ) (hγ' : γ ≤ ι) (hγ'' : γ ≤ η)
    (hl : s + δ - (v-δ) + d ≤ -γ) :
    FidelityBound X Y (32 * exp (-γ*n)) := by
  intro J _ R W L h
  obtain ⟨P,hp,hp2,hpr,_,he⟩ := hu
  obtain ⟨Q,hq,hq2,_,hqLam,hf⟩ := hw
  rw [← amp_sq (fun j => R j ⊗ₖ W j) L X Y]
  apply four_sq (norm_nonneg _) (Real.exp_pos _).le
  have lx := Real.sqrt_le_sqrt (he.trans (exp_err hγ n))
  have ly := Real.sqrt_le_sqrt (hf.trans (exp_err hγ' n))
  have lp := exp_prod hpr hl
  have hp0 := tr_pos (hproj_pos hp hp2)
  rcases hc with h0|⟨S,T,p,hS,hT,hT',hs,ha,hb,ht⟩
  · have bnd := pure_split_transfer h X Y hx hy P hp hp2 Q hq hq2
      (Real.exp_pos _).le hqLam
    have b0 := one_le_exp (mul_nonneg (Nat.cast_nonneg n) h0)
    have b1 := le_mul_of_one_le_right (mul_nonneg hp0 (Real.exp_pos (-(n*(v-δ)))).le) b0
    have b2 := Real.sqrt_le_sqrt (b1.trans lp)
    exact bnd.trans (by linarith [Real.sqrt_nonneg (2*exp (-γ*n))])
  · have bnd := separable_transfer R W L h X Y hx hy P hp hp2 Q hq hq2 T hT hT'
      (Real.exp_pos _).le hqLam S hS hs ha
    have b0 := Real.sqrt_le_sqrt (ht.trans (exp_err hγ'' n))
    have b1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hp0 (Real.exp_pos (-(n*(v-δ)))).le)
    rw [← mul_assoc] at b1
    have b2 := Real.sqrt_le_sqrt (b1.trans lp)
    exact bnd.trans (by linarith)

lemma eventual_exp {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, 32*exp (-γ*n) ≤ (2:ℝ)^(-c*n) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(γ/2)/Real.log 2,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Real.log 32/(γ/2)))] with n hn
  have hn' : Real.log 32 ≤ (n:ℝ) * (γ/2) := (div_le_iff₀ (by positivity)).mp hn
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 32)]
  rw [← Real.exp_add,Real.exp_le_exp,← mul_assoc,mul_neg,mul_div_cancel₀ _ h.ne']
  linarith

section Sequences

variable {A' B' C' D' F' G' : ℕ → Type}
    [∀ i, Fintype (A' i)] [∀ i, Fintype (B' i)] [∀ i, Fintype (C' i)]
    [∀ i, Fintype (D' i)] [∀ i, Fintype (F' i)] [∀ i, Fintype (G' i)]
    [∀ i, DecidableEq (A' i)] [∀ i, DecidableEq (B' i)] [∀ i, DecidableEq (C' i)]
    [∀ i, DecidableEq (D' i)] [∀ i, DecidableEq (F' i)] [∀ i, DecidableEq (G' i)]

def Equipartition (X : ∀ n, Mat (A' n × B' n) (C' n)) (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, Typical (X n) n s δ κ

def RateBudget (X : ∀ n, Mat (A' n × B' n) (C' n))
    (Y : ∀ n, Mat (F' n × G' n) (D' n)) (d : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, Comparison (X n) (Y n) n (d+δ) κ

/-- All product-Kraus channels, uniformly for all sufficiently large n. -/
def Decay (X : ∀ n, Mat (A' n × B' n) (C' n)) (Y : ∀ n, Mat (F' n × G' n) (D' n)) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, FidelityBound (X n) (Y n) ((2:ℝ)^(-γ*n))

variable {X : ∀ n, Mat (A' n × B' n) (C' n)} {Y : ∀ n, Mat (F' n × G' n) (D' n)}

lemma budget_nonneg {d : ℝ} (h : 0 ≤ d) : RateBudget X Y d :=
  fun _ he => ⟨1,one_pos,Eventually.of_forall fun _ => Or.inl (add_nonneg h he.le)⟩

theorem transfer_asymptotic {s v d : ℝ} (hx : ∀ n, hs (X n) = 1)
    (hy : ∀ n, hs (Y n) = 1) (hu : Equipartition X s) (hw : Equipartition Y v)
    (hc : RateBudget X Y d) (h : s + d < v) : Decay X Y := by
  let δ := (v - s - d)/4
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨κ,hκ,h1⟩ := hu δ hδ
  obtain ⟨ι,hι,h2⟩ := hw δ hδ
  obtain ⟨η,hη,h3⟩ := hc δ hδ
  let γ := min (min κ ι) (min η δ)
  have hγ : 0 < γ := by unfold γ; positivity
  have hγκ : γ ≤ κ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hγι : γ ≤ ι := le_trans (min_le_left _ _) (min_le_right _ _)
  have hγη : γ ≤ η := le_trans (min_le_right _ _) (min_le_left _ _)
  have hγδ : γ ≤ δ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hgap : s + δ - (v-δ) + (d+δ) ≤ -γ := by unfold δ at *; linarith
  obtain ⟨c,hc',h4⟩ := eventual_exp hγ
  refine ⟨c,hc',?_⟩
  filter_upwards [h1,h2,h3,h4] with n hu' hw' hc'' hl'
  intro J _ R W L hL
  exact (finite_bound (hx n) (hy n) hu' hw' hc'' hγκ hγι hγη hgap J R W L hL).trans hl'

lemma necessary {s v d : ℝ} (hx : ∀ n, hs (X n) = 1)
    (hy : ∀ n, hs (Y n) = 1) (hu : Equipartition X s) (hw : Equipartition Y v)
    (hc : RateBudget X Y d) (hn : ¬ Decay X Y) : v ≤ s + d :=
  le_of_not_gt fun h => hn (transfer_asymptotic hx hy hu hw hc h)

end Sequences

end MREGS
end

/-! ## 13. The strong converse for finite reversible generating sets -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS

open Real Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]

def weightedSum (x f : I → ℝ) : ℝ := ∑ i, x i * f i

lemma site_sum (m : I → ℕ) (f : I → ℝ) :
    (∑ j : Site m, f j.1) = ∑ i, (m i : ℝ) * f i := by
  rw [Fintype.sum_sigma]; simp

variable {m : ℕ → I → ℕ} {x : I → ℝ}

lemma Rates.nonneg (h : Rates m x) (i : I) : 0 ≤ x i :=
  ge_of_tendsto' (h i) (fun _ => by positivity)

lemma Rates.limit (h : Rates m x) (f : I → ℝ) :
    Tendsto (fun n : ℕ => (∑ j : Site (m n), f j.1) / n) atTop (𝓝 (weightedSum x f)) := by
  have e : (fun n : ℕ => (∑ j : Site (m n), f j.1) / (n:ℝ)) =
      fun n : ℕ => ∑ i, (m n i : ℝ) / (n:ℝ) * f i := by
    funext n; rw [site_sum,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [e]
  exact tendsto_finsetSum _ (fun i _ => (h i).mul_const (f i))

lemma Rates.control (h : Rates m x) (f : I → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      n*(weightedSum x f - δ) ≤ (∑ j : Site (m n), f j.1) ∧
      (∑ j : Site (m n), f j.1) ≤ n*(weightedSum x f + δ) := by
  have t := h.limit f
  filter_upwards [t.eventually_const_le (sub_lt_self _ hδ),
    t.eventually_le_const (lt_add_of_pos_right _ hδ),eventually_gt_atTop 0] with n hl hu hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_comm (n:ℝ),mul_comm (n:ℝ)]
  exact ⟨(le_div_iff₀ hn').mp hl,(div_le_iff₀ hn').mp hu⟩

lemma Rates.length (h : Rates m x) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, (Fintype.card (Site (m n)) : ℝ) ≤ n*D := by
  refine ⟨(∑ i, x i) + 1,add_pos_of_nonneg_of_pos (Finset.sum_nonneg
    (fun i _ => h.nonneg i)) one_pos,?_⟩
  filter_upwards [h.control (fun _ => 1) one_pos] with n hn
  simpa only [weightedSum,mul_one,Finset.sum_const, Finset.card_univ,nsmul_eq_mul] using hn.2

variable {A B C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    {X : ∀ i, Mat (A i × B i) (C i)}

lemma stock_unit (hX : ∀ i, hs (X i) = 1) (m : ℕ → I → ℕ) (n : ℕ) :
    hs (stock X m n) = 1 := by
  rw [stock,tk_norm]
  exact Finset.prod_eq_one fun j _ => hX j.1

lemma stock_gram (X : ∀ i, Mat (A i × B i) (C i)) (m : ℕ → I → ℕ) (n : ℕ) :
    stock X m n * (stock X m n)ᴴ =
      bk (fun j : Site (m n) => X j.1 * (X j.1)ᴴ) := gram_left _

lemma info_bounded (p : ∀ i, C i → ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ i a, |info (p i a) - ent (p i)| ≤ b := by
  let t (i : I) (a : C i) := |info (p i a) - ent (p i)|
  have th (i : I) : 0 ≤ ∑ a, t i a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ i, ∑ a, t i a)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => th i) one_pos,?_⟩
  intro i a
  have h1 := Finset.single_le_sum (s := Finset.univ) (f := t i)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => ∑ a, t i a) (fun j _ => th j) (Finset.mem_univ i)
  exact (h1.trans h2).trans (le_add_of_nonneg_right zero_le_one)

lemma stock_typical (h : Rates m x) (E : ∀ i, Spectrum (X i)) :
    Equipartition (stock X m) (weightedSum x (fun i => ent (E i).p)) := by
  intro δ hd
  obtain ⟨b,hb,h1⟩ := info_bounded (fun i => (E i).p)
  obtain ⟨D,hD,h2⟩ := h.length
  obtain ⟨t,ht,h3,h4⟩ := tilt_exists hb hD hd
  refine ⟨t*δ/4,by positivity,?_⟩
  filter_upwards [h2,h.control (fun i => ent (E i).p) (half_pos hd)] with n hk hn
  exact typical_tensor (fun j : Site (m n) => E j.1) (fun j a => h1 j.1 a) ht h3 h4 hk hn.1 hn.2

lemma target_typical {d : ℕ} (E : Spectrum (omega d)) : Equipartition (target d) (ent E.p) := by
  intro δ hd
  obtain ⟨b,hb,h1⟩ := info_bounded (C := fun _ : Unit => Dim d) (fun _ => E.p)
  obtain ⟨t,ht,h3,h4⟩ := tilt_exists hb one_pos hd
  refine ⟨t*δ/4,by positivity,Eventually.of_forall ?_⟩
  intro n
  apply typical_tensor (X := fun _ : Fin n => omega d) (fun _ => E)
    (fun _ a => h1 () a) ht h3 h4
  · simp
  · simp; exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)
  · simp; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)

abbrev MarginalPlan (X : ∀ i, Mat (A i × B i) (C i)) :=
  ∀ i, Budget (X i * (X i)ᴴ)
def coefficient (z : MarginalPlan X) := ∑ i, (z i).c
def testing (z : MarginalPlan X) (x : I → ℝ) := weightedSum x (fun i => exponent (z i))
def formation (z : MarginalPlan X) (x : I → ℝ) :=
  weightedSum x (fun i => (z i).c * exponent (z i))
lemma coefficient_nonneg (z : MarginalPlan X) : 0 ≤ coefficient z :=
  Finset.sum_nonneg (fun i _ => (z i).cpos)

lemma formation_le (z : MarginalPlan X) (h : Rates m x) :
    formation z x ≤ coefficient z * testing z x := by
  unfold formation testing weightedSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have l : (z i).c ≤ coefficient z :=
    Finset.single_le_sum (fun j _ => (z j).cpos) (Finset.mem_univ i)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right l (mul_nonneg (h.nonneg i) (exponent_nonneg _))

lemma stock_bound_one (z : MarginalPlan X) (m : ℕ → I → ℕ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S, Sep S ∧ stock X m n * (stock X m n)ᴴ ≤ S ∧
      tr S ≤ exp ((∑ j : Site (m n), (z j.1).c * exponent (z j.1)) +
        Fintype.card (Site (m n)) * ε) := by
  choose S hs hle htr using fun i => (z i).cost ε hε
  refine ⟨bk (fun j : Site (m n) => S j.1),Sep.bk (fun j => hs j.1),?_,?_⟩
  · rw [stock_gram]
    exact bk_le (fun _ => posSemidef_self_mul_conjTranspose _) (fun j => hle j.1)
  · rw [bk_tr (fun j => (hs j.1).psd)]
    have he : (Fintype.card (Site (m n)) : ℝ) * ε = ∑ _j : Site (m n), ε := by simp
    rw [he,← Finset.sum_add_distrib,Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => tr_pos (hs j.1).psd) (fun j _ => htr j.1)

lemma stock_bound (z : MarginalPlan X) (h : Rates m x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ S, Sep S ∧ stock X m n * (stock X m n)ᴴ ≤ S ∧
       tr S ≤ exp (n*(formation z x + δ)) := by
  obtain ⟨D,hD,hk⟩ := h.length
  let ε := (δ/2)/D
  have hε : 0 < ε := by unfold ε; positivity
  have he : D*ε = δ/2 := mul_div_cancel₀ _ hD.ne'
  filter_upwards [hk,h.control (fun i => (z i).c*exponent (z i)) (half_pos hd)] with n hn hu
  obtain ⟨S,hs,hle,htr⟩ := stock_bound_one z m n hε
  refine ⟨S,hs,hle,htr.trans (Real.exp_le_exp.mpr ?_)⟩
  have hl := mul_le_mul_of_nonneg_right hn hε.le
  rw [mul_assoc _ D ε,he] at hl
  unfold formation
  linarith [hu.2]

lemma forward_cost (z : MarginalPlan X) (h : Rates m x) {d : ℕ} (hd : 2 ≤ d) :
    RateBudget (stock X m) (target d) (formation z x + Real.log theta) := by
  intro δ hδ
  refine ⟨1,one_pos,?_⟩
  filter_upwards [stock_bound z h hδ] with n hn
  obtain ⟨S,hs,h1,h2⟩ := hn
  right
  refine ⟨S,globalTest d n,theta^n,hs,manyAnti_pos,manyAnti_le,Or.inl h1,
    globalTest_bound d n,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg theta_pos.le n)).trans ?_
    rw [show theta^n = exp (n*Real.log theta) by rw [Real.exp_nat_mul,Real.exp_log theta_pos],
      ← Real.exp_add,Real.exp_le_exp]
    exact le_of_eq (by ring)
  · rw [globalTest_exact hd,sub_self]; positivity

def leak (d : ℕ) : ℝ := Real.log (1 + 2 / (d:ℝ))
lemma leak_nonneg (d : ℕ) : 0 ≤ leak d :=
   Real.log_nonneg (le_add_of_nonneg_right (by positivity))

def productRate (z : MarginalPlan X) (m : ℕ → I → ℕ) (n : ℕ) :=
  ∏ j : Site (m n), (z j.1).z.q

lemma productRate_eq (z : MarginalPlan X) (m : ℕ → I → ℕ) (n : ℕ) :
    productRate z m n = exp (-(∑ j : Site (m n), exponent (z j.1))) := by
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  simp_rw [exp_exponent]; rfl

lemma productRate_le (z : MarginalPlan X) (h : Rates m x) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, productRate z m n ≤ exp (-(n*(testing z x - δ))) := by
  filter_upwards [h.control (fun i => exponent (z i)) hδ] with n hn
  rw [productRate_eq,Real.exp_le_exp]
  exact neg_le_neg hn.1

lemma stock_tester (z : MarginalPlan X) (hX : ∀ i, hs (X i) = 1) (m : ℕ → I → ℕ) (n : ℕ) :
    ∃ T, T.PosSemidef ∧ T ≤ 1 ∧ (pt T).PosSemidef ∧ AcceptBound T (productRate z m n) ∧
      1 - tr (T * (stock X m n * (stock X m n)ᴴ)) ≤ productRate z m n := by
  rw [stock_gram]
  exact test_amplification (fun j : Site (m n) => (z j.1).z)
    (fun _ => posSemidef_self_mul_conjTranspose _) (fun j => hX j.1)

lemma reverse_cost (z : MarginalPlan X) (hX : ∀ i, hs (X i) = 1)
    (h : Rates m x) {d : ℕ} (hd : 2 ≤ d) :
    RateBudget (target d) (stock X m) (leak d - testing z x) := by
  by_cases e : 0 ≤ leak d - testing z x
  · exact budget_nonneg e
  have ht : 0 < testing z x := by linarith [leak_nonneg d]
  intro δ hδ
  let ε := min δ (testing z x / 2)
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ δ := min_le_left _ _
  have he2 : ε ≤ testing z x / 2 := min_le_right _ _
  refine ⟨testing z x - ε,by linarith,?_⟩
  filter_upwards [productRate_le z h he] with n hn
  obtain ⟨T,hT,hT',hp,hs,hb⟩ := stock_tester z hX m n
  right
  refine ⟨majorantN d n,T,productRate z m n,majorantN_sep hd n,hT,hT',
    Or.inr ⟨target_ppt hd n,hp⟩,hs,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hn (tr_pos (majorantN_sep hd n).psd)).trans ?_
    have hl : exp (n*leak d) = (1 + 2/(d:ℝ))^n := by
      rw [leak,Real.exp_nat_mul,Real.exp_log (by positivity)]
    rw [majorantN_trace hd,← hl,← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  · refine (hb.trans hn).trans ?_
    rw [neg_mul,mul_comm (testing z x - ε)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

lemma vanishing_leak {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧ (c+1)*leak d < -Real.log theta := by
  have ht := neg_pos.mpr (Real.log_neg theta_pos theta_lt)
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((c+1)*2/(-Real.log theta)))] with d hd hb
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2/(d:ℝ) by positivity)
  rw [add_sub_cancel_left] at h1
  refine ⟨hd,(mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c+1)).trans_lt ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hd']
  simpa only [mul_comm (d:ℝ)] using (div_lt_iff₀ ht).mp hb

/-- The strong converse: every fixed finite catalogue fails in every
sufficiently large local dimension. Even with unrelated rounding
sequences in the two directions, sharing only the same limiting rates,
in one fixed direction the squared fidelity of every separable channel
decays exponentially for all sufficiently large blocklengths. -/
theorem finite_mregs_impossible (X : ∀ i, Mat (A i × B i) (C i)) (hX : ∀ i, hs (X i) = 1) :
    ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧
      ∀ (x : I → ℝ) (m₁ m₂ : ℕ → I → ℕ), Rates m₁ x → Rates m₂ x →
        Decay (stock X m₁) (target d) ∨ Decay (target d) (stock X m₂) := by
  let z : MarginalPlan X := fun i =>
    Classical.choice (budget_exists (posSemidef_self_mul_conjTranspose (X i)) (hX i))
  let E : ∀ i, Spectrum (X i) := fun i => Classical.choice (spectrum_exists (hX i))
  filter_upwards [vanishing_leak (coefficient_nonneg z)] with d hd'
  obtain ⟨hd,hsmall⟩ := hd'
  refine ⟨hd,?_⟩
  intro x m₁ m₂ h₁ h₂
  by_contra! h
  obtain ⟨T⟩ := spectrum_exists (omega_norm hd)
  have ht := target_typical T
  have hs₁ := stock_typical h₁ E
  have hs₂ := stock_typical h₂ E
  have h0 := necessary (stock_unit hX m₁) (target_norm hd) hs₁ ht
    (budget_nonneg (le_refl 0)) h.1
  have hf := necessary (stock_unit hX m₁) (target_norm hd) hs₁ ht (forward_cost z h₁ hd) h.1
  have hr := necessary (target_norm hd) (stock_unit hX m₂) ht hs₂ (reverse_cost z hX h₂ hd) h.2
  have htest : testing z x ≤ leak d := by linarith
  have hrest : 0 ≤ testing z x := Finset.sum_nonneg
    (fun i _ => mul_nonneg (h₁.nonneg i) (exponent_nonneg (z i)))
  have hcost := (formation_le z h₁).trans (mul_le_mul_of_nonneg_left htest (coefficient_nonneg z))
  linarith

end MREGS
end

/-! ## 14. The density-matrix formulation and entanglement assistance -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace MREGS
open Real Filter
open scoped Topology

section Physical

variable {U V C D J : Type} [Fintype U] [Fintype V] [Fintype C] [Fintype D]
    [Fintype J] [DecidableEq U] [DecidableEq C]

lemma dm_psd (X : Mat U C) : (dm X).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

lemma dm_trace (X : Mat U C) : tr (dm X) = hs X := by
  change hs (ket X) = hs X
  simp [hs_coord,ket,Fintype.sum_prod_type]

theorem TP.trace {K : J → Mat V U} (h : TP K) (ρ : Op U) :
    tr (operate K ρ) = tr ρ := by
  unfold operate
  rw [tr_sum]
  simp_rw [tr_cycle (K _) ρ]
  rw [← tr_sum, ← Matrix.sum_mul, show (∑ j, (K j)ᴴ * K j) = 1 from h, one_mul]

lemma tp_iff (R : J → Mat V U) (H : J → Mat D C) :
    TP (fun j => R j ⊗ₖ H j) ↔ Complete R (fun j => (H j)ᵀ) := by
  unfold TP Complete
  have eq (j : J) (c d : C) :
      ((H j)ᵀ * ((H j)ᵀ)ᴴ) c d = ((H j)ᴴ * H j) d c := by
    simp only [mul_apply,conjTranspose_apply,transpose_apply]
    apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  rw [← one_kronecker_one]
  constructor
  · intro h u v c d
    have e := congrArg (fun Z : Op (U × C) => Z (u,d) (v,c)) h
    simp only [Matrix.sum_apply,conjTranspose_kronecker,← mul_kronecker_mul,
      kroneckerMap_apply] at e
    simp_rw [eq]
    simpa [one_apply,eq_comm (a := c)] using e
  · intro h
    ext ⟨u,c⟩ ⟨v,d⟩
    have e := h u v d c
    simp_rw [eq] at e
    simp only [Matrix.sum_apply,conjTranspose_kronecker,← mul_kronecker_mul,
      kroneckerMap_apply]
    simpa [one_apply,eq_comm (a := c)] using e

lemma ket_local (R : Mat V U) (H : Mat D C) (X : Mat U C) :
    (R ⊗ₖ H) * ket X = ket (R * X * Hᵀ) := by
  ext ⟨v,d⟩ t
  simp only [ket, mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro u _
  ring

lemma ket_overlap (X Y : Mat U C) :
    ((ket Y)ᴴ * ket X) () () = trace (Yᴴ * X) := by
  simp only [ket,mul_apply,conjTranspose_apply,of_apply,trace,diag_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma ket_squared (X Y : Mat U C) :
    tr (dm Y * dm X) = ‖trace (Yᴴ * X)‖ ^ 2 := by
  have eq : tr (dm Y * dm X) = hs ((ket Y)ᴴ * ket X) := by
    rw [dm, dm, Matrix.mul_assoc (ket Y), tr_comm (ket Y), hs, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [eq,hs_coord]
  simp [Fintype.sum_prod_type,ket_overlap]

theorem physical_fidelity (R : J → Mat V U) (H : J → Mat D C)
    (X : Mat U C) (Y : Mat V D) :
    tr (dm Y * operate (fun j => R j ⊗ₖ H j) (dm X)) =
      ∑ j, ‖trace (Yᴴ * (R j * X * (H j)ᵀ))‖ ^ 2 := by
  unfold operate
  rw [Matrix.mul_sum, tr_sum]
  apply Finset.sum_congr rfl; intro j _
  classical
  rw [← ket_squared]
  unfold dm
  rw [← ket_local,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Physical

section Direct
variable {A B C D F G J : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype F] [Fintype G] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem fidelity_iff_channel (X : Mat (A × B) C) (Y : Mat (F × G) D) (r : ℝ) :
    FidelityBound X Y r ↔ ChannelBound X Y r := by
  constructor
  · intro h J _ R W H hK
    unfold triK
    rw [physical_fidelity]
    exact h J R W _ ((tp_iff _ _).mp hK)
  · intro h J _ R W L hK
    have t := h J R W (fun j => (L j)ᵀ) ((tp_iff _ _).mpr hK)
    unfold triK at t
    rw [physical_fidelity] at t
    exact t

end Direct

section Slice
variable {U V Z J : Type} [Fintype U] [Fintype V] [Fintype Z] [Fintype J]
    [DecidableEq U] [DecidableEq Z]

/-- Fix the supplied register to a single computational-basis vector. -/
def fixGift (K : J → Mat V (U × Z)) (z : Z) (j : J) : Mat V U :=
  (K j).submatrix id (fun u => (u,z))

lemma TP.fix {K : J → Mat V (U × Z)} (h : TP K) (z : Z) :
    TP (fixGift K z) := by
  ext u v
  have e := congrArg (fun M : Op (U × Z) => M (u,z) (v,z)) (show (∑ j, (K j)ᴴ * K j) = 1 from h)
  simpa [Matrix.sum_apply,mul_apply,conjTranspose_apply,one_apply,fixGift] using e

lemma operate_id (K : J → Mat V (U × Z)) (ρ : Op U) :
    operate K (ρ ⊗ₖ (1 : Op Z)) = ∑ z, operate (fixGift K z) ρ := by
  unfold operate
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z))]
  apply Finset.sum_congr rfl; intro j _
  ext u v
  simp only [mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,
    conjTranspose_apply,kroneckerMap_apply,fixGift,submatrix_apply,id_eq]
  simp [one_apply]
  rw [Finset.sum_comm]

lemma mixed_overhead (K : J → Mat V (U × Z)) {ρ : Op U} {σ : Op Z} {τ : Op V}
    (hx : ρ.PosSemidef) (hσ : σ.PosSemidef) (ht : tr σ = 1) (hy : τ.PosSemidef)
    {r : ℝ} (hs : ∀ z : Z, tr (τ * operate (fixGift K z) ρ) ≤ r) :
    tr (τ * operate K (ρ ⊗ₖ σ)) ≤ Fintype.card Z * r := by
  classical
  have hl : σ ≤ 1 := by simpa [ht] using le_trace hσ
  have hle : operate K (ρ ⊗ₖ σ) ≤ operate K (ρ ⊗ₖ (1 : Op Z)) := by
    exact Finset.sum_le_sum (fun j _ => conj_le (kron_mono_right hx hl) (K j))
  apply le_trans (tr_mul_mono hle hy)
  rw [operate_id,Matrix.mul_sum,tr_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun z _ => hs z

end Slice

section Gifts
variable {A B C D F G E L M J : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype F] [Fintype G] [Fintype J] [Fintype E] [Fintype L] [Fintype M]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq E] [DecidableEq L] [DecidableEq M]

theorem FidelityBound.assisted {X : Mat (A × B) C} {Y : Mat (F × G) D} {r : ℝ}
    (h : FidelityBound X Y r) (hr : 0 ≤ r) (b : ℝ) : AssistedBound X Y b (b*r) := by
  classical
  intro E L M _ _ _ _ _ _ hD σ hσ ht J _ R W H hK
  refine le_trans (mixed_overhead (extendedK R W H) (dm_psd X) hσ ht (dm_psd Y) ?_)
    (mul_le_mul_of_nonneg_right hD hr)
  intro z
  exact (fidelity_iff_channel X Y r).mp h J
    (fun j => (R j).submatrix id (fun a => (a,z.1.1)))
    (fun j => (W j).submatrix id (fun b => (b,z.1.2)))
    (fun j => (H j).submatrix id (fun c => (c,z.2))) (hK.fix z)

end Gifts

section Robust

variable {A B C D F G : ℕ → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (D i)] [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

theorem Decay.robust {X : ∀ n, Mat (A n × B n) (C n)}
    {Y : ∀ n, Mat (F n × G n) (D n)} (h : Decay X Y) : RobustDecay X Y := by
  obtain ⟨γ,hγ,h⟩ := h
  refine ⟨γ/2, by positivity, ?_⟩
  filter_upwards [h] with n hn
  constructor
  · intro J _ R W H hK
    refine le_trans ((fidelity_iff_channel _ _ _).mp hn J R W H hK) ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have h' := hn.assisted (by positivity) ((2:ℝ)^(γ/2*n))
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      show γ/2*(n:ℝ) + -γ*n = -(γ/2)*n by ring] at h'
    exact h'

end Robust

variable {I : Type} [Fintype I] [DecidableEq I] {A B C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

/-- The physical channel formulation of the theorem, including assistance. -/
theorem no_finite_mregs_with_assistance
    (X : ∀ i, Mat (A i × B i) (C i)) (hX : ∀ i, hs (X i) = 1) :
    ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧
      ∀ (x : I → ℝ) (m₁ m₂ : ℕ → I → ℕ), Rates m₁ x → Rates m₂ x →
        RobustDecay (stock X m₁) (target d) ∨ RobustDecay (target d) (stock X m₂) := by
  filter_upwards [finite_mregs_impossible X hX] with d hd
  exact ⟨hd.1,fun x m₁ m₂ h₁ h₂ => (hd.2 x m₁ m₂ h₁ h₂).imp Decay.robust Decay.robust⟩

end MREGS
end
