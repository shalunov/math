module
public import SlabCodimension14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K : Type*} [Field K] {n r : ℕ}

/-- The integer formulation of full rational span. No unimodularity is imposed. -/
def FullQ (U : Submodule ℤ (Fin n → ℤ)) : Prop :=
  ∀ a, ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ U

theorem fullQ_rank {U : Submodule ℤ (Fin n → ℤ)} (hu : FullQ U) :
    n ≤ Module.finrank ℤ U := by
  classical
  choose q hne hU using fun i : Fin n => hu (standardUnit i)
  let v (i : Fin n) : U := ⟨q i • standardUnit i,hU i⟩
  have hv : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have e := congrArg (fun z : U => z.val i) hc
    simp [v,Finset.sum_apply,standardUnit,Pi.single_apply] at e
    exact e.resolve_right (hne i)
  simpa using hv.fintype_card_le_finrank

theorem fullQ_map {U : Submodule ℤ (Fin n → ℤ)} (hu : FullQ U)
    (D : (Fin n → ℤ) →+ (Fin r → ℤ)) (hD : FullQ (LinearMap.range D.toIntLinearMap)) :
    FullQ (U.map D.toIntLinearMap) := by
  intro a
  obtain ⟨m,hm,v,hv⟩ := hD a
  obtain ⟨q,hq,hs⟩ := hu v
  refine ⟨q*m,mul_ne_zero hq hm,q • v,hs,?_⟩
  rw [map_smul,hv,mul_smul]

theorem span_width_bound (F : LaurentRing K n) {v : Fin n → ℤ}
    (hv : v ∈ supportDirections F) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ w : (Fin n → ℤ) →+ ℝ, |w v| ≤ c*directionalWidth w F := by
  change v ∈ Submodule.span ℤ _ at hv
  induction hv using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,hx,y,hy,rfl⟩ := ha
    refine ⟨1,zero_le_one,fun w => ?_⟩
    have upx := le_topWeight w hx
    have upy := le_topWeight w hy
    have lox := le_topWeight (-w) hx
    have loy := le_topWeight (-w) hy
    change -w x ≤ _ at lox
    change -w y ≤ _ at loy
    rw [map_sub,one_mul,abs_le]
    unfold directionalWidth
    constructor <;> linarith
  | zero => exact ⟨0,le_rfl,fun w => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ca,hca,ha⟩ := ha
    obtain ⟨cb,hcb,hb⟩ := hb
    refine ⟨ca+cb,add_nonneg hca hcb,fun w => ?_⟩
    rw [map_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add (ha w) (hb w))
  | smul q a _ ha =>
    obtain ⟨c,hc,ha⟩ := ha
    refine ⟨|(q:ℝ)| * c,mul_nonneg (abs_nonneg _) hc,fun w => ?_⟩
    rw [map_zsmul, zsmul_eq_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha w) (abs_nonneg _)

def weightMass (w : (Fin n → ℤ) →+ ℝ) : ℝ := ∑ i, |w (standardUnit i)|

/-- Explicit finite-span argument for the strictly positive minimum of width
    over all normalized real directions; a pointwise lower bound would not suffice. -/
theorem uniform_width (F : LaurentRing K n) (hf : F ≠ 0) (hspan : FullQ (supportDirections F)) :
    ∃ b : ℝ, 0 < b ∧ ∀ w : (Fin n → ℤ) →+ ℝ, weightMass w = 1 → b ≤ directionalWidth w F := by
  classical
  choose q hq hu using fun i : Fin n => hspan (standardUnit i)
  choose c hc hbound using fun i => span_width_bound F (hu i)
  let C := (∑ i, c i)+1
  have hC : 0 < C := by dsimp [C]; linarith only [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hc i)]
  refine ⟨1/C,one_div_pos.mpr hC,fun w hw => (div_le_iff₀ hC).mpr ?_⟩
  have bound (i : Fin n) : |w (standardUnit i)| ≤ c i * directionalWidth w F := by
    have h := hbound i w
    rw [map_zsmul,zsmul_eq_mul,abs_mul] at h
    have hq1 : (1:ℝ) ≤ |(q i:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (Int.one_le_abs (hq i))
    exact (le_mul_of_one_le_left (abs_nonneg _) hq1).trans h
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.sum_mul] at hh
  change weightMass w ≤ _ at hh
  rw [hw] at hh
  dsimp [C]
  linarith only [hh,width_nonneg w hf]

theorem row_expand (a : Fin n → ℤ) : (∑ i, a i • standardUnit i) = a := by
  classical
  ext j
  simp [standardUnit,Finset.sum_apply,Pi.single_apply]

theorem row_weight (w : (Fin n → ℤ) →+ ℝ) (a : Fin n → ℤ) :
    w a = ∑ i, (a i:ℝ)*w (standardUnit i) := by
  conv_lhs => rw [← row_expand a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (map_zsmul w (a i) (standardUnit i)).trans (zsmul_eq_mul ..)

theorem box_abs_weight (w : (Fin n → ℤ) →+ ℝ) (hw : weightMass w = 1)
    {M : ℕ} {a : Fin n → ℤ} (ha : a ∈ natBox n M) : |w a| ≤ M := by
  classical
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
  rw [row_weight]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, (M:ℝ) * |w (standardUnit i)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simp only [Int.cast_natCast,Nat.abs_cast]
      exact_mod_cast Nat.le_of_lt_succ (u i).isLt
    _ = M := by rw [← Finset.mul_sum,← weightMass,hw,mul_one]

def scaleWeight {A : Type*} [AddCommGroup A] (c : ℝ) (w : A →+ ℝ) : A →+ ℝ where
  toFun a := c*w a
  map_zero' := by simp
  map_add' a b := by simp [mul_add]

theorem normalized_pullback (D : (Fin n → ℤ) →+ (Fin r → ℤ))
    (hD : FullQ (LinearMap.range D.toIntLinearMap)) (hr : 0 < r) :
    ∃ w : (Fin r → ℤ) →+ ℝ, weightMass (w.comp D) = 1 := by
  classical
  let j : Fin r := ⟨0,hr⟩
  let w := coordWeight j
  let u := w.comp D
  obtain ⟨q,hq,v,hv⟩ := hD (standardUnit j)
  have hn : u v ≠ 0 := by
    change (w (D v)) ≠ 0
    change D v = q • standardUnit j at hv
    rw [hv,map_zsmul,zsmul_eq_mul]
    simp [w,coordWeight,standardUnit,hq]
  have ht : 0 < weightMass u := by
    have ex : ∃ i, u (standardUnit i) ≠ 0 := by
      by_contra! h
      exact hn (by simp [row_weight u v,h])
    obtain ⟨i,hi⟩ := ex
    exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (fun i _ => abs_nonneg (u (standardUnit i)))
      (Finset.mem_univ i))
  refine ⟨scaleWeight (weightMass u)⁻¹ w,?_⟩
  change (∑ i, |(weightMass u)⁻¹ * u (standardUnit i)|) = 1
  simp only [abs_mul,abs_of_pos (inv_pos.mpr ht),← Finset.mul_sum]
  exact inv_mul_cancel₀ ht.ne'

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
