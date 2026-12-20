module
public import SKSwap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
def zz (e : Pair n) := Z e.val.1 * Z e.val.2
def skCoef (J : Bonds n) (e : Pair n) : ℂ := ↑(-(Real.sqrt n)⁻¹ * J e)

theorem sk_diagonal (J : Bonds n) :
    D (potential J) = ∑ e, skCoef J e • zz e := by
  ext x y
  simp only [D,zz,Z,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    diagonal_mul_diagonal,diagonal_apply]
  by_cases h : x = y
  · simp only [if_pos h,potential,skCoef,bond,Complex.ofReal_mul,Complex.ofReal_sum,
      sign_eq,Finset.mul_sum,mul_assoc]
  · simp [h]

def delta (Γ : ℝ) (J : Bonds n) (A : Mat (Cube n)) :=
  ham (potential J) Γ * A - A * ham (potential J) Γ

def incident (S : Finset (Fin n)) :=
  Finset.univ.filter (fun e : Pair n => e.val.1 ∈ S ∨ e.val.2 ∈ S)

variable {S : Finset (Fin n)} {A : Mat (Cube n)}

theorem nonincident {e : Pair n} (h : Supported S A) (he : e ∉ incident S) :
    Commute (zz e) A := by
  have q : Disjoint ({e.val.1,e.val.2} : Finset (Fin n)) S := by
    simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and] at he
    simp [Finset.disjoint_left]
    grind
  exact disjoint_comm q (.mul (.z (by simp)) (.z (by simp))) h

theorem transverse_outside {i : Fin n} (h : Supported S A) (hi : i ∉ S) :
    Commute (X i) A :=
  disjoint_comm (S := {i}) (by simpa using hi) (.x (by simp)) h

theorem sk_commutator (Γ : ℝ) (J : Bonds n) (h : Supported S A) :
    delta Γ J A =
      (∑ e ∈ incident S, skCoef J e • (zz e * A - A * zz e)) -
      (Γ : ℂ) • ∑ i ∈ S, (X i * A - A * X i) := by
  have ht : (∑ i ∈ S, (X i * A - A * X i)) =
      ∑ i, (X i * A - A * X i) :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
      sub_eq_zero.mpr (transverse_outside h hi).eq)
  have he : (∑ e ∈ incident S, skCoef J e • (zz e * A - A * zz e)) =
      ∑ e, skCoef J e • (zz e * A - A * zz e) :=
    Finset.sum_subset (Finset.subset_univ _) (fun e _ m => by
      rw [(nonincident h m).eq,sub_self,smul_zero])
  rw [delta,ham,sk_diagonal,ht,he,K]
  simp only [sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_sub,Finset.sum_sub_distrib]
  abel

theorem support_mono {T : Finset (Fin n)} (ht : S ⊆ T) (h : Supported S A) :
    Supported T A := by
  induction h with
  | one => exact .one
  | x m => exact .x (ht m)
  | z m => exact .z (ht m)
  | mul _ _ a b => exact .mul a b
  | phase e _ a => exact .phase e a

theorem branch_bond {ps : List (Pair n)} {e : Pair n} (h : rooted S ps)
    (ha : Supported (reached S ps) A) (m : e ∈ incident (reached S ps)) :
    rooted S (e::ps) ∧ Supported (reached S (e::ps)) (zz e * A) ∧
    Supported (reached S (e::ps)) (A * zz e) := by
  have z : Supported (reached S (e::ps)) (zz e) :=
    .mul (.z (by simp [reached])) (.z (by simp [reached]))
  have a : Supported (reached S (e::ps)) A := support_mono (by
    rw [reached]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) ha
  exact ⟨⟨h,(Finset.mem_filter.mp m).2⟩,.mul z a,.mul a z⟩

theorem branch_x {i : Fin n} (h : Supported S A) (hi : i ∈ S) :
    Supported S (X i * A) ∧ Supported S (A * X i) :=
  ⟨.mul (.x hi) h,.mul h (.x hi)⟩

-- REPORTS
end SK
end
end
#check SK.sk_diagonal
#print axioms SK.sk_diagonal
#check SK.nonincident
#print axioms SK.nonincident
#check SK.transverse_outside
#print axioms SK.transverse_outside
#check SK.sk_commutator
#print axioms SK.sk_commutator
#check SK.support_mono
#print axioms SK.support_mono
#check SK.branch_bond
#print axioms SK.branch_bond
#check SK.branch_x
#print axioms SK.branch_x
