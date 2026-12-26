import IU1075Generate
import IU1075From1077

/-! From the Laplacian square inequality to the precise Kazhdan pair.
Work over the real restriction of the given complex representation. -/
namespace IU1075.Spectral
noncomputable section
open Source Elementary Submodule
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

def generators : Fin 12 → SL := ![
  T (show (0:Idx) ≠ 1 by decide) 1,T (show (0:Idx) ≠ 1 by decide) (-1),
  T (show (0:Idx) ≠ 2 by decide) 1,T (show (0:Idx) ≠ 2 by decide) (-1),
  T (show (1:Idx) ≠ 2 by decide) 1,T (show (1:Idx) ≠ 2 by decide) (-1),
  T (show (1:Idx) ≠ 0 by decide) 1,T (show (1:Idx) ≠ 0 by decide) (-1),
  T (show (2:Idx) ≠ 0 by decide) 1,T (show (2:Idx) ≠ 0 by decide) (-1),
  T (show (2:Idx) ≠ 1 by decide) 1,T (show (2:Idx) ≠ 1 by decide) (-1)]

def opp : Fin 12 → Fin 12 := ![1,0,3,2,5,4,7,6,9,8,11,10]

theorem invol : Function.Involutive opp := by intro i; fin_cases i <;> rfl

theorem inverse (i : Fin 12) : generators (opp i) = (generators i)⁻¹ := by
  fin_cases i <;> simp [opp,generators,T,Matrix.SpecialLinearGroup.transvection_inv]

theorem contains (i j : Idx) (h : i ≠ j) : ∃ k, generators k = T h 1 := by
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | exact ⟨0,rfl⟩
    | exact ⟨2,rfl⟩
    | exact ⟨4,rfl⟩
    | exact ⟨6,rfl⟩
    | exact ⟨8,rfl⟩
    | exact ⟨10,rfl⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : SL →* V ≃ₗᵢ[ℂ] V)

def lap : V →ₗ[ℝ] V :=
  ∑ i, (LinearMap.id - ((ρ (generators i)).toLinearEquiv.toLinearMap.restrictScalars ℝ))

theorem lap_apply (v : V) : lap ρ v = ∑ i, (v - ρ (generators i) v) := by
  simp only [lap,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rfl

theorem unitary (a : SL) (x y : V) :
    ⟪ρ a x,ρ a y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have e := norm_sub_sq_real (ρ a x) (ρ a y)
  rw [← map_sub,(ρ a).norm_map,(ρ a).norm_map,(ρ a).norm_map,norm_sub_sq_real] at e
  linarith

theorem symmetric (x y : V) : ⟪lap ρ x,y⟫_ℝ = ⟪x,lap ρ y⟫_ℝ := by
  rw [lap_apply,lap_apply,sum_inner,inner_sum]
  apply Fintype.sum_equiv invol.toPerm _ _
  intro i
  change ⟪x - ρ (generators i) x,y⟫_ℝ = ⟪x,y - ρ (generators (opp i)) y⟫_ℝ
  rw [inner_sub_left,inner_sub_right,inverse,← unitary ρ (generators i) x (ρ _ y)]
  have e : ρ (generators i) (ρ (generators i)⁻¹ y) = y := by
    change (ρ (generators i) * ρ (generators i)⁻¹) y = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [e]

theorem energy (x : V) :
    ∑ i, ‖ρ (generators i) x - x‖^2 = 2 * ⟪lap ρ x,x⟫_ℝ := by
  rw [lap_apply,sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_sq_real,(ρ _).norm_map,inner_sub_left,real_inner_self_eq_norm_sq]
  ring

theorem positive (x : V) : 0 ≤ ⟪lap ρ x,x⟫_ℝ := by
  have h : 0 ≤ ∑ i, ‖ρ (generators i) x - x‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [energy] at h
  linarith

theorem fixed (x : V) (hx : ⟪lap ρ x,x⟫_ℝ = 0) : ∀ g, ρ g x = x := by
  have e := energy ρ x
  rw [hx,mul_zero] at e
  have f := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp e
  let H : Subgroup SL :=
    { carrier := {g | ρ g x = x}
      one_mem' := by change ρ 1 x = x; rw [map_one]; rfl
      mul_mem' := by
        intro a b ha hb
        change ρ (a*b) x = x
        rw [map_mul]
        exact (congrArg (ρ a) (show ρ b x = x from hb)).trans ha
      inv_mem' := by
        intro a ha
        change ρ a⁻¹ x = x
        rw [← (show ρ a x = x from ha)]
        change (ρ a⁻¹ * ρ a) x = ρ a x
        rw [← map_mul,inv_mul_cancel,map_one]
        exact (show ρ a x = x from ha).symm }
  have gen (i j : Idx) (h : i ≠ j) : T h 1 ∈ H := by
    obtain ⟨k,hk⟩ := contains i j h
    rw [←hk]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (f k (Finset.mem_univ k))))
  exact generate H gen

/-- The precise real representation inequality with constant 1/6. -/
def SquareGap : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : SL →* V ≃ₗᵢ[ℂ] V) (v : V), ⟪lap ρ v,v⟫_ℝ ≤ 6 * ‖lap ρ v‖^2

theorem lower [CompleteSpace V] (gap : SquareGap)
    (no : ∀ w, (∀ g, ρ g w = w) → w = 0) (v : V) :
    ‖v‖^2 ≤ 6 * ⟪lap ρ v,v⟫_ℝ := by
  let R := LinearMap.range (lap ρ)
  have oh : Rᗮ = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro w hw
    exact no w (fixed ρ w (hw (lap ρ w) ⟨w,rfl⟩))
  have dense : R.topologicalClosure = ⊤ := by
    rw [← orthogonal_orthogonal_eq_closure,oh,bot_orthogonal_eq_top]
  let S := {z : V | 2 * ⟪z,v⟫_ℝ ≤ 6 * ⟪lap ρ v,v⟫_ℝ + ‖z‖^2}
  have closed : IsClosed S := isClosed_le
    (continuous_const.mul (continuous_id.inner continuous_const))
    (continuous_const.add (continuous_norm.pow 2))
  have sub : (R : Set V) ⊆ S := by
    rintro _ ⟨u,rfl⟩
    have h := positive ρ ((6:ℝ) • v - u)
    rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      symmetric ρ v u,real_inner_comm (lap ρ u) v] at h
    change 2 * ⟪lap ρ u,v⟫_ℝ ≤ _
    linarith [gap V ρ u]
  have hv : v ∈ closure (R : Set V) := by
    change v ∈ R.topologicalClosure
    rw [dense]
    trivial
  have j := closure_minimal sub closed hv
  change 2 * ⟪v,v⟫_ℝ ≤ 6 * ⟪lap ρ v,v⟫_ℝ + ‖v‖^2 at j
  rw [real_inner_self_eq_norm_sq] at j
  linarith

theorem kazhdan (gap : SquareGap) : IU1077.Kazhdan SL := by
  refine ⟨Finset.univ.image generators,1/6,by norm_num,?_⟩
  intro V _ _ _ σ v _ almost
  by_contra! no
  have lo := lower σ gap (fun w hw => by by_contra ne; obtain ⟨g,hg⟩ := no w ne; exact hg (hw g)) v
  have hi : ∑ i, ‖σ (generators i) v - v‖^2 <
      ∑ _i : Fin 12, ((1/6 : ℝ) * ‖v‖)^2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i hi
    exact pow_lt_pow_left₀ (almost _ (Finset.mem_image_of_mem _ hi)) (norm_nonneg _) (by decide)
  rw [energy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  linarith

end
end IU1075.Spectral
