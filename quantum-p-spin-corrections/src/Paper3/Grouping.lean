module

public import Paper3.Buckets
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Distinct
open Interp Thermo
variable {n p : ℕ} {L Γ : ℝ}
def sf (s : Groups n p) (x : Spin n) := radial n p * ∏ j ∈ s.val, spin x j
def base (L : ℝ) (s : Groups n p) (w : Paths n) :=
  ∑ x, occupation L w x * sf s x
def scale (p : ℕ) := Real.sqrt p.factorial
def reduced (n p : ℕ) (L : ℝ) (s : Groups n p) (w : Paths n) := scale p * base L s w
def collision (n p : ℕ) (L : ℝ) (i : Bad n p) := field n p L i.val
def liftSet (h : Groups n p → ℝ) : Couplings n p :=
  fun i => if hi : Function.Injective i then h (bucket ⟨i,hi⟩) / scale p else 0
def pressure (n p : ℕ) (L Γ : ℝ) :=
  (∫ h, Real.log (Paper3.Z L Γ (liftSet h)) ∂Conc.product (Groups n p)) / n

theorem coeff_set (i : Good n p) (x : Spin n) : coeff x i.val = sf (bucket i) x := by
  unfold sf bucket
  dsimp only
  rw [prod_image (i.property.injOn)]
  rfl

theorem set_feature (i : Good n p) (L : ℝ) (w : Paths n) :
    field n p L i.val w = base L (bucket i) w := by
  simp only [field,feature,base,coeff_set]

theorem scaling (p : ℕ) : scale p ^ 2 = p.factorial := Real.sq_sqrt (by positivity)
theorem scale_pos (p : ℕ) : 0 < scale p := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos p)
theorem group_identity (c : Word n p → ℝ) (d h : Groups n p → ℝ)
    (hc : ∀ i : Good n p, c i.val = d (bucket i)) :
    ∑ i, c i * liftSet h i = ∑ s, scale p * d s * h s := by
  rw [← Fintype.sum_subtype_add_sum_subtype Function.Injective]
  have hg (i : Good n p) : c i.val * liftSet h i.val =
      d (bucket i) * (h (bucket i) / scale p) := by
    rw [hc i,liftSet,dif_pos i.property]
  have hb (i : Bad n p) : c i.val * liftSet h i.val = 0 := by
    rw [liftSet,dif_neg i.property,mul_zero]
  simp only [hg,hb,sum_const_zero,add_zero]
  rw [grouped_sum (fun s => d s * (h s / scale p))]
  apply sum_congr rfl
  intro i _
  rw [← scaling]
  have := scale_pos p
  field_simp

theorem distinct_U (x : Spin n) (h : Groups n p → ℝ) :
    U (liftSet h) x =
      ∑ s : Groups n p, Real.sqrt (p.factorial:ℝ) *
        (radial n p * ∏ j ∈ s.val, spin x j) * h s :=
  group_identity (coeff x) (fun s => sf s x) h fun i => coeff_set i x

theorem distinct_action (L : ℝ) (w : Paths n) (h : Groups n p → ℝ) :
    action L (liftSet h) w = raw (reduced n p L) h w := by
  rw [action_linear]
  exact group_identity (feature p L w) (fun s => base L s w) h (fun i => set_feature i L w)

theorem gram_split (n p : ℕ) (L : ℝ) (w v : Paths n) :
    gramK (field n p L) w v =
    gramK (Sum.elim (reduced n p L) (collision n p L)) w v := by
  unfold gramK
  rw [Fintype.sum_sum_type,← Fintype.sum_subtype_add_sum_subtype Function.Injective]
  congr 1
  · simp_rw [set_feature]
    rw [grouped_sum (fun s => base L s w * base L s v)]
    apply sum_congr rfl
    intro s _
    simp only [Sum.elim_inl,reduced,← scaling]
    ring

theorem reduced_B (n p : ℕ) (hL : 0 ≤ L) (s : Groups n p) : B (reduced n p L s) := by
  have ho (x : Spin n) : B (fun w => occupation L w x) := by
    apply B.of_bound (occ_meas L x) (c:=L)
    intro w
    rw [abs_of_nonneg (occupation_nonneg _ _ _)]
    exact (single_le_sum (f:=occupation L w) (fun j _ => occupation_nonneg L w j)
      (mem_univ x)).trans_eq (occupation_total hL w)
  exact (B.sum (F:=fun x w => occupation L w x * sf s x) fun x =>
    (ho x).mul (B.const _)).cm _
end Paper3.Distinct
