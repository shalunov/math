module
public import SKCommute

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
theorem reach_append (S : Finset (Fin n)) (ps qs : List (Pair n)) :
    reached S ps ⊆ reached S (ps++qs) ∧ reached S qs ⊆ reached S (ps++qs) := by
  induction ps with
  | nil => exact ⟨reach_roots _ _,Finset.Subset.refl _⟩
  | cons e ps ih =>
    simp only [List.cons_append,reached]
    exact ⟨Finset.insert_subset_insert _ (Finset.insert_subset_insert _ ih.1),
      ih.2.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))⟩

theorem root_append {S : Finset (Fin n)} {ps qs : List (Pair n)}
    (hp : rooted S ps) (hq : rooted S qs) : rooted S (ps++qs) := by
  induction ps with
  | nil => exact hq
  | cons e ps ih =>
    rw [rooted] at hp
    have v := (reach_append S ps qs).1
    exact ⟨ih hp.1,hp.2.imp (fun a => v a) (fun a => v a)⟩

theorem monom_append (J : Bonds n) (ps qs : List (Pair n)) :
    monom J (ps++qs) = monom J ps * monom J qs := by
  induction ps with
  | nil => simp [monom]
  | cons e ps ih => simp only [List.cons_append,monom,ih,mul_assoc]

theorem monom_star (J : Bonds n) (ps : List (Pair n)) : star (monom J ps) = monom J ps := by
  induction ps with
  | nil => simp [monom]
  | cons e ps ih =>
    rw [monom,star_mul,ih,Complex.star_def,Complex.conj_ofReal,mul_comm]

/-- Scalar in front of a disorder-independent string, excluding the Gaussian monomial. -/
def bare (n : ℕ) (Γ : ℝ) (k p : ℕ) (z : ℂ) :=
  z * (Γ:ℂ)^k * ((Real.sqrt n : ℂ)⁻¹)^p

def pauliTerm (Γ : ℝ) (k : ℕ) (z : ℂ) (ps : List (Pair n)) (A : Mat (Cube n)) (J : Bonds n) :=
  (bare n Γ k ps.length z * monom J ps) • A

/-- A finite addition tree, with the number of field steps and the bond list at every leaf. -/
inductive Expanded (S : Finset (Fin n)) (Γ : ℝ) (k : ℕ) :
    (Bonds n → Mat (Cube n)) → Prop
  | zero : Expanded S Γ k (fun _ => 0)
  | add {F G} : Expanded S Γ k F → Expanded S Γ k G → Expanded S Γ k (fun J => F J + G J)
  | term {u z ps A} : u + List.length ps = k → ‖z‖ = 1 → rooted S ps →
      Supported (reached S ps) A → Expanded S Γ k (pauliTerm Γ u z ps A)

variable {S : Finset (Fin n)} {Γ : ℝ} {k l : ℕ} {F G : Bonds n → Mat (Cube n)}

theorem exp_sum {ι : Type} (t : Finset ι) (f : ι → Bonds n → Mat (Cube n))
    (h : ∀ i ∈ t, Expanded S Γ k (f i)) :
    Expanded S Γ k (fun J => ∑ i ∈ t, f i J) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (h _ (Finset.mem_insert_self ..)) (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

theorem exp_mul (hf : Expanded S Γ k F) (hg : Expanded S Γ l G) :
    Expanded S Γ (k+l) (fun J => F J * G J) := by
  induction hf with
  | zero => simp only [zero_mul];exact .zero
  | add _ _ u v => simp only [add_mul];exact .add u v
  | @term u z ps A e h r a =>
    induction hg with
    | zero => simp only [mul_zero];exact .zero
    | add _ _ w y => simp only [mul_add];exact .add w y
    | @term v w qs B b g t c =>
      have q : (fun J => pauliTerm Γ u z ps A J * pauliTerm Γ v w qs B J) =
          pauliTerm Γ (u+v) (z*w) (ps++qs) (A*B) := by
        funext J
        simp only [pauliTerm,bare,Matrix.smul_mul,Matrix.mul_smul,smul_smul,monom_append,
          List.length_append,pow_add]
        congr 1
        ring
      rw [q]
      exact .term (by rw [List.length_append];omega) (by rw [norm_mul,h,g,one_mul])
        (root_append r t) (.mul (support_mono (reach_append S ps qs).1 a)
          (support_mono (reach_append S ps qs).2 c))

theorem exp_star (hf : Expanded S Γ k F) : Expanded S Γ k (fun J => star (F J)) := by
  induction hf with
  | zero => simp only [star_zero];exact .zero
  | add _ _ u v => simp only [star_add];exact .add u v
  | @term u z ps A e h r a =>
    have q : (fun J => star (pauliTerm Γ u z ps A J)) = pauliTerm Γ u (star z) ps (star A) := by
      funext J
      rw [pauliTerm,star_smul,star_mul,monom_star,pauliTerm,bare,bare,star_mul,star_mul,
        star_pow,star_pow,star_inv₀,Complex.star_def,Complex.conj_ofReal,
        Complex.conj_ofReal]
      rw [mul_comm (monom J ps)]
      congr 1
      ring
    rw [q];exact .term e (by simpa using h) r (support_star a)

-- REPORTS
end SK
end
end
#check SK.reach_append
#print axioms SK.reach_append
#check SK.root_append
#print axioms SK.root_append
#check SK.monom_append
#print axioms SK.monom_append
#check SK.monom_star
#print axioms SK.monom_star
#check SK.exp_sum
#print axioms SK.exp_sum
#check SK.exp_mul
#print axioms SK.exp_mul
#check SK.exp_star
#print axioms SK.exp_star
