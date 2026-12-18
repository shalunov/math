module

public import Paper3.Rotate
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3.Interp
variable {n p r t : ℕ}

abbrev law (ν : Measure Loop) (n : ℕ) := Measure.pi fun _ : Fin n => ν

theorem law_mass (ν : Measure Loop) [IsFiniteMeasure ν] (n : ℕ) :
    (law ν n).real Set.univ = (ν.real Set.univ)^n := by
  simp [law,Measure.real,Measure.pi_univ,ENNReal.toReal_pow]

theorem factor (ν : Measure Loop) [IsFiniteMeasure ν] (f : Paths r → ℝ) (h : Paths t → ℝ) :
    (∫ w, f (subpaths (Fin.castAdd t) w) * h (subpaths (Fin.natAdd r) w) ∂law ν (r+t)) =
    (∫ w, f w ∂law ν r) * ∫ w, h w ∂law ν t := by
  let e : Fin r ⊕ Fin t ≃ Fin (r+t) := finSumFinEquiv
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin (r+t) => Loop) e
  have he (w : Fin r ⊕ Fin t → Loop) (i : Fin r ⊕ Fin t) : T w (e i) = w i :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin (r+t) => Loop) e w i
  have ha (w : Fin r ⊕ Fin t → Loop) : subpaths (Fin.castAdd t) (T w) = w ∘ Sum.inl :=
    funext fun i => he w (Sum.inl i)
  have hb (w : Fin r ⊕ Fin t → Loop) : subpaths (Fin.natAdd r) (T w) = w ∘ Sum.inr :=
    funext fun i => he w (Sum.inr i)
  have hp : MeasurePreserving T (Measure.pi fun _ => ν) (law ν (r+t)) :=
    measurePreserving_piCongrLeft (α:=fun _ => Loop) (fun _ => ν) e
  rw [← hp.integral_comp' (fun w => f (subpaths (Fin.castAdd t) w)*h (subpaths (Fin.natAdd r) w))]
  simp only [ha,hb]
  exact (integral_join ν (fun x y => f x * h y)).trans (integral_prod_mul f h)

def field (n p : ℕ) (L : ℝ) (i : Word n p) (w : Paths n) := feature p L w i
theorem field_B (n p : ℕ) {L : ℝ} (hL : 0 ≤ L) (i : Word n p) : B (field n p L i) := by
  have ho (x : Spin n) : B (fun w => occupation L w x) := by
    apply B.of_bound (occ_meas L x) (c:=L)
    intro w
    rw [abs_of_nonneg (occupation_nonneg _ _ _)]
    exact (single_le_sum (f:=occupation L w) (fun j _ => occupation_nonneg L w j)
      (mem_univ x)).trans_eq (occupation_total hL w)
  exact B.sum (F:=fun x w => occupation L w x * coeff x i) fun x => (ho x).mul (B.const _)

theorem field_Y (L : ℝ) (g : Couplings n p) (w : Paths n) :
    Y (field n p L) (fun _ => 1) g w = action L g w - actionCov p L w w/2 := by
  simp only [Y,form,one_mul,field,action_linear,actionCov,sum_sub_distrib,sum_div]
  congr 1
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · exact sum_congr rfl fun i _ => by ring

theorem field_Z (μ : Measure (Paths n)) (L : ℝ) (g : Couplings n p) :
    Z μ (Y (field n p L) (fun _ => 1) g) = correctedZ μ L g := by
  simp only [Z,field_Y,correctedZ,correctedPair]

theorem field_free (ν : Measure Loop) (L : ℝ) (n p : ℕ) :
    freeEnergy (law ν n) (field n p L) (fun _ => 1) = correctedLog ν p L n := by
  simp only [freeEnergy,field_Z]; rfl

theorem corrected_pos (μ : Measure (Paths n)) [IsFiniteMeasure μ] (hm : 0 < μ.real Set.univ)
    {L : ℝ} (hL : 0 ≤ L) (g : Couplings n p) : 0 < correctedZ μ L g := by
  rw [← field_Z]
  exact positive μ hm (Y_B (field_B n p hL) _ _)

def part (i : Fin r → Fin n) (p : ℕ) (L : ℝ) (j : Word r p) (w : Paths n) :=
  field r p L j (subpaths i w)
theorem part_B (i : Fin r → Fin n) (p : ℕ) {L : ℝ} (hL : 0 ≤ L) (j : Word r p) :
    B (part i p L j) := by
  have h := field_B r p hL j
  obtain ⟨k,_,hk⟩ := h.bd
  have hs : Measurable (subpaths i) := measurable_pi_lambda _ fun a => measurable_pi_apply (i a)
  exact B.of_bound (h.meas.comp hs) fun w => hk _
def block (r t p : ℕ) (L : ℝ) :=
  Sum.elim (part (Fin.castAdd t : Fin r → Fin (r+t)) p L) (part (Fin.natAdd r : Fin t → Fin (r+t)) p L)
end Paper3.Interp
