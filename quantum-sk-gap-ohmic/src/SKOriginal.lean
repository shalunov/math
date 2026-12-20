module
public import SKMarked

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
abbrev Pair (n : ℕ) := {p : Bond n // p.1 < p.2}

def coupling (p : Pair n) (g : Sample n) : ℝ :=
  (Real.sqrt 2)⁻¹ * (g p.val + g p.val.swap)

theorem coupling_meas (p : Pair n) : Measurable (coupling p) :=
  measurable_const.mul ((measurable_pi_apply _).add (measurable_pi_apply _))

theorem no_reverse (p q : Pair n) : p.val ≠ q.val.swap := by
  intro h
  have e := p.property
  rw [h] at e
  exact (not_lt_of_ge (le_of_lt q.property)) e

theorem coupling_law (p : Pair n) :
    (disorder n).map (coupling p) = gaussianReal 0 1 := by
  have h := gaussianReal_add_gaussianReal_of_indepFun
    ((independent n).indepFun (no_reverse p p))
    ⟨(measurable_pi_apply p.val).aemeasurable, standard p.val⟩
    ⟨(measurable_pi_apply p.val.swap).aemeasurable, standard p.val.swap⟩
  let f := (fun g : Sample n => g p.val) + (fun g => g p.val.swap)
  have hf : Measurable f := (measurable_pi_apply _).add (measurable_pi_apply _)
  change (disorder n).map ((fun z : ℝ => (Real.sqrt 2)⁻¹ * z) ∘ f) = _
  rw [← Measure.map_map (g := fun z : ℝ => (Real.sqrt 2)⁻¹ * z) (measurable_const.mul measurable_id) hf]
  change (disorder n).map f = _ at h
  rw [h, gaussianReal_map_const_mul,zero_add,mul_zero]
  congr 1
  ext
  norm_num [inv_pow,Real.sq_sqrt]

def legs (S : Finset (Pair n)) := S.image Subtype.val ∪ S.image (fun p => p.val.swap)

theorem separate (p : Pair n) (S : Finset (Pair n)) (hp : p ∉ S) :
    Disjoint (legs {p}) (legs S) := by
  rw [Finset.disjoint_left]
  intro b hb ht
  simp only [legs, image_singleton, mem_union, mem_singleton] at hb
  simp only [legs,mem_union,mem_image] at ht
  rcases hb with rfl|rfl <;> rcases ht with ⟨q,hq,e⟩|⟨q,hq,e⟩
  · exact hp ((Subtype.ext e : q = p) ▸ hq)
  · exact no_reverse p q e.symm
  · exact no_reverse q p e
  · exact hp ((Subtype.ext (Prod.swap_injective e) : q = p) ▸ hq)

def extend (S : Finset (Bond n)) (f : S → ℝ) : Sample n :=
  fun p => if h : p ∈ S then f ⟨p,h⟩ else 0

theorem extend_meas (S : Finset (Bond n)) : Measurable (extend S) := by
  apply Measurable.of_eval
  intro p
  by_cases h : p ∈ S
  · simp only [extend,dif_pos h];exact measurable_pi_apply _
  · simp only [extend,dif_neg h];exact measurable_const

theorem preserved {S : Finset (Pair n)} {p : Pair n} (h : p ∈ S) (g : Sample n) :
    coupling p (extend (legs S) (fun j => g j.val)) = coupling p g := by
  have a : p.val ∈ legs S := mem_union_left _ (mem_image_of_mem _ h)
  have b : p.val.swap ∈ legs S := mem_union_right _ (mem_image_of_mem _ h)
  simp only [coupling,extend,dif_pos a,dif_pos b]

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
theorem coupled_independent (n : ℕ) : iIndepFun (coupling (n := n)) (disorder n) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S B hB
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS := fun q (hq : q ∈ S) => hB q (mem_insert_of_mem hq)
    let f (T : Finset (Pair n)) := fun g : Sample n => fun j : ↥(legs T) => g j.val
    let A (T : Finset (Pair n)) :=
      ⋂ i ∈ T, (coupling i ∘ extend (legs T)) ⁻¹' B i
    have hA (T : Finset (Pair n)) (ht : T ⊆ insert p S) : MeasurableSet (A T) :=
      MeasurableSet.biInter T.countable_toSet (fun i hi =>
        ((coupling_meas i).comp (extend_meas _)) (hB i (ht hi)))
    have eq (T : Finset (Pair n)) :
        (f T) ⁻¹' (A T) = ⋂ i ∈ T, (coupling i) ⁻¹' B i := by
      ext g
      simp only [A,f,Set.mem_preimage,Set.mem_iInter,Function.comp_apply]
      exact ⟨fun h i hi => (preserved hi g) ▸ h i hi,
        fun h i hi => (preserved hi g).symm ▸ h i hi⟩
    have d : IndepFun (f {p}) (f S) (disorder n) :=
      (independent n).indepFun_finset _ _ (separate p S hp) (fun _ => measurable_pi_apply _)
    have e := d.measure_inter_preimage_eq_mul _ _
      (hA {p} (by simp)) (hA S (subset_insert _ _))
    rw [eq,eq] at e
    rw [prod_insert hp,← ih hS]
    simpa using e

theorem iid_bonds (n : ℕ) :
    (disorder n).map (fun g => fun p => coupling p g) =
      Measure.pi (fun _ : Pair n => gaussianReal 0 1) := by
  rw [(coupled_independent n).map_fun_eq_pi_map (fun i => (coupling_meas i).aemeasurable)]
  simp only [coupling_law]

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
def potential (J : Pair n → ℝ) (x : Cube n) :=
  -(Real.sqrt n)⁻¹ * ∑ p, J p * bond x p.val

def offset (g : Sample n) := -(Real.sqrt (2*n))⁻¹ * ∑ i, g (i,i)

theorem sum_triangles (f : Bond n → ℝ) :
    ∑ p, f p = (∑ p : Pair n, (f p.val + f p.val.swap)) + ∑ i, f (i,i) := by
  let u (p : Bond n) := if p.1 < p.2 then f p + f p.swap else 0
  let v (p : Bond n) := if p.1 < p.2 then f p.swap else 0
  have ht : (∑ p, u p) = ∑ p : Pair n, (f p.val + f p.val.swap) := by
    unfold u
    rw [← sum_filter]
    exact sum_subtype _ (fun p => by simp) _
  have hd : (∑ p : Bond n, if p.1 = p.2 then f p else 0) = ∑ i, f (i,i) := by
    rw [Fintype.sum_prod_type]
    simp
  have he (p : Bond n) : f p =
      (u p + v p.swap - v p) + (if p.1 = p.2 then f p else 0) := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy i j with h|h|h
    · simp [u,v,h,not_lt_of_ge h.le,h.ne]
    · subst j;simp [u,v]
    · simp [u,v,h,not_lt_of_ge h.le,h.ne']
  calc
    _ = _ := sum_congr rfl fun p _ => he p
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,ht,hd,
        show (∑ p : Bond n, v p.swap) = ∑ p, v p from (Equiv.prodComm _ _).sum_comp v]
      ring

theorem decomposition (g : Sample n) (x : Cube n) :
    energy g x = potential (fun p => coupling p g) x + offset g := by
  have h (i : Fin n) : bond x (i,i) = 1 := by
    simp only [bond,s];split <;> simp
  unfold energy potential offset
  rw [sum_triangles,mul_add]
  simp only [h,mul_one]
  congr 1
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_inv_rev]
  simp only [coupling,bond,Prod.fst_swap,Prod.snd_swap]
  ring

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open scoped Matrix.Norms.Operator
open Matrix
variable {n : ℕ}

theorem scalar_shift (g : Sample n) (Γ : ℝ) :
    H g Γ = ham (potential (fun p => coupling p g)) Γ + (offset g : ℂ) • (1 : Mat (Cube n)) := by
  unfold H ham
  rw [sub_add_eq_add_sub]
  congr 1
  rw [Matrix.smul_one_eq_diagonal, D, D, Matrix.diagonal_add]
  congr 1
  ext x : 1
  simp [decomposition]

theorem exp_shift (M : Mat (Cube n)) (a z : ℂ) :
    energyExp (M + a • 1) z = Complex.exp (z*a) • energyExp M z := by
  unfold energyExp
  rw [smul_add,smul_smul]
  have h : Commute (z • M) ((z*a) • (1 : Mat (Cube n))) :=
    (Commute.one_right _).smul_right _
  have e : NormedSpace.exp (z • M + (z*a) • (1 : Mat (Cube n))) =
      NormedSpace.exp (z • M) * NormedSpace.exp ((z*a) • (1 : Mat (Cube n))) :=
    NormedSpace.exp_add_of_commute h
  rw [e,Matrix.smul_one_eq_diagonal,Matrix.exp_diagonal]
  have u : NormedSpace.exp (fun _ : Cube n => z*a) = fun _ => Complex.exp (z*a) := by
    funext
    rw [Pi.coe_exp,Complex.exp_eq_exp_ℂ]
  rw [u,← Matrix.smul_one_eq_diagonal,Matrix.mul_smul,mul_one]

theorem same_state (g : Sample n) (Γ β : ℝ) :
    state g Γ β = rho (potential (fun p => coupling p g)) Γ β := by
  rw [state,rho,rho,gibbs_formula,gibbs_formula,← H,scalar_shift,exp_shift,trace_smul,
    smul_eq_mul,smul_smul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]

theorem same_transform (g : Sample n) (Γ β : ℝ) (z : ℂ) :
    C (energy g) Γ β z = C (potential (fun p => coupling p g)) Γ β z := by
  unfold C
  apply congrArg (fun b : ℂ => b / (n:ℂ))
  apply sum_congr rfl
  intro i _
  rw [corr,corr,← rho,← state,same_state,← H,scalar_shift,exp_shift,exp_shift]
  unfold rho
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,smul_smul,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,one_smul]

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}

theorem characteristic (d : Cube n → ℝ) (Γ β t : ℝ) :
    charFun (signed d Γ β Z) t = C d Γ β (-(t : ℂ)*Complex.I) := by
  unfold signed siteLaw C
  rw [charFun_apply_real,mix_ctest _ _ _ (pop_nn _ _),Fintype.card_fin]
  apply congrArg (fun b : ℂ => b / (n:ℂ))
  apply sum_congr rfl
  intro i _
  rw [ctest _ (pop_nn _ _),expansion _ _ _ (Z_star i)]
  apply sum_congr rfl
  intro k _
  simp only [id_eq]
  rw [show ∀ x : ℂ, (t:ℂ) * x * Complex.I = -(-(t:ℂ) * Complex.I)*x by intro; ring]

theorem fold_map (d : Cube n → ℝ) (Γ β : ℝ) :
    folded d Γ β Z = (signed d Γ β Z).map abs := by
  ext s hs
  rw [Measure.map_apply (show Measurable (abs : ℝ → ℝ) from (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable) hs]
  unfold folded signed siteLaw mix
  rw [atoms_apply _ _ (weights_nn _ _ (pop_nn _ _)) _ hs,
    atoms_apply _ _ (weights_nn _ _ (pop_nn _ _)) _ ((show Measurable (abs : ℝ → ℝ) from (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable) hs)]
  congr 1


def physical (J : Pair n → ℝ) (Γ β : ℝ) := folded (potential J) Γ β Z

theorem same_spectrum (hn : 0 < n) (g : Sample n) (Γ β : ℝ) :
    response g Γ β = physical (fun p => coupling p g) Γ β := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold response physical
  rw [fold_map,fold_map]
  apply congrArg (fun μ : Measure ℝ => μ.map abs)
  have a : IsProbabilityMeasure (signed (energy g) Γ β Z) := (probabilities _ _ _ _).1
  have b : IsProbabilityMeasure (signed (potential (fun p => coupling p g)) Γ β Z) :=
    (probabilities _ _ _ _).1
  apply Measure.ext_of_charFun
  funext t
  rw [characteristic,characteristic,same_transform]

theorem physical_loops (hn : 0 < n) (g : Sample n) {Γ : ℝ} (hΓ : 0 < Γ) (β t : ℝ) :
    Tendsto (fun k =>
      ((∑ p, (circle g Γ β t k p / ∑ q, circle g Γ β t k q) * overlap p.1 p.2 : ℝ) : ℂ))
      atTop (𝓝 (∫ x, kms β t x ∂physical (fun p => coupling p g) Γ β)) := by
  rw [← same_spectrum hn g]
  exact gaussian_SK hn g hΓ β t

end SK
end
end

#check SK.coupling_meas
#print axioms SK.coupling_meas
#check SK.no_reverse
#print axioms SK.no_reverse
#check SK.coupling_law
#print axioms SK.coupling_law
#check SK.separate
#print axioms SK.separate
#check SK.extend_meas
#print axioms SK.extend_meas
#check SK.preserved
#print axioms SK.preserved
#check SK.coupled_independent
#print axioms SK.coupled_independent
#check SK.iid_bonds
#print axioms SK.iid_bonds
#check SK.sum_triangles
#print axioms SK.sum_triangles
#check SK.decomposition
#print axioms SK.decomposition
#check SK.scalar_shift
#print axioms SK.scalar_shift
#check SK.exp_shift
#print axioms SK.exp_shift
#check SK.same_state
#print axioms SK.same_state
#check SK.same_transform
#print axioms SK.same_transform
#check SK.characteristic
#print axioms SK.characteristic
#check SK.fold_map
#print axioms SK.fold_map
#check SK.same_spectrum
#print axioms SK.same_spectrum
#check SK.physical_loops
#print axioms SK.physical_loops
