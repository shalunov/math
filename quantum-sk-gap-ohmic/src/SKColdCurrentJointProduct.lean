module
public import SKColdCurrentJointFiber

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators ENNReal Classical
namespace SKCold.Current

variable {E V : Type} [Fintype E]

omit [Fintype E] in
theorem sigmaUp_ext {cap cap' : E → ℕ} {u : UpCount cap} {u' : UpCount cap'}
    (hc : cap=cap') (hv : ∀ e, (u e : ℕ)=(u' e : ℕ)) :
    (⟨cap,u⟩ : Σ k, UpCount k) = ⟨cap',u'⟩ := by
  subst cap'
  exact congrArg (Sigma.mk cap) (funext fun e => Fin.ext (hv e))

def jointMultiplicities (E : Type) :
    ((E → ℕ) × (E → ℕ)) ≃ Σ cap : E → ℕ, UpCount cap :=
  { toFun := fun p => ⟨p.1+p.2, fun e => ⟨p.1 e, by simp only [Pi.add_apply]; omega⟩⟩
    invFun := fun p => (fun e => (p.2 e : ℕ), fun e => p.1 e - (p.2 e : ℕ))
    left_inv := fun p => Prod.ext rfl (funext fun e => Nat.add_sub_cancel_left _ _)
    right_inv := fun p =>
      sigmaUp_ext (funext fun e => Nat.add_sub_of_le (Nat.le_of_lt_succ (p.2 e).isLt))
        (fun _ => rfl) }

theorem currentW_nonneg {J : E → ℝ} (hJ : ∀ e, 0≤J e) (m : E → ℕ) :
    0≤currentW J m :=
  Finset.prod_nonneg (fun e _ => div_nonneg (pow_nonneg (hJ e) _) (by positivity))

theorem commonCurrentWeight_ofReal {J : E → ℝ} (hJ : ∀ e, 0≤J e) (cap : E → ℕ) :
    commonCurrentWeight (ENNReal.ofReal ∘ J) cap=ENNReal.ofReal (currentW J cap) := by
  unfold commonCurrentWeight currentW
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun e _ => div_nonneg (pow_nonneg (hJ e) _) (by positivity))]
  apply Finset.prod_congr rfl
  intro e _
  have h : 0<(Nat.factorial (cap e):ℝ) := by exact_mod_cast Nat.factorial_pos (cap e)
  rw [ENNReal.ofReal_div_of_pos h,ENNReal.ofReal_pow (hJ e),ENNReal.ofReal_natCast]
  rfl

theorem splitWeightsR (J : E → ℝ) (cap : E → ℕ) (u : UpCount cap) :
    (∏ e, (Nat.choose (cap e) (u e : ℕ) : ℝ))*currentW J cap =
      currentW J (fun e => (u e:ℕ))*currentW J (fun e => cap e-(u e:ℕ)) := by
  unfold currentW
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have he : (u e : ℕ)+(cap e-(u e:ℕ))=cap e :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ (u e).isLt)
  simpa only [he] using factorial_split (J e) (u e : ℕ) (cap e-(u e:ℕ))

theorem splitWeightsE {J : E → ℝ} (hJ : ∀ e, 0≤J e) (cap : E → ℕ) (u : UpCount cap) :
    ((∏ e, Nat.choose (cap e) (u e : ℕ) : ℕ) : ℝ≥0∞) *
      commonCurrentWeight (ENNReal.ofReal ∘ J) cap =
      ENNReal.ofReal (currentW J (fun e => (u e:ℕ))) *
      ENNReal.ofReal (currentW J (fun e => cap e-(u e:ℕ))) := by
  have hn : 0≤ (∏ e, (Nat.choose (cap e) (u e : ℕ) : ℝ)) :=
    Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have he : ((∏ e, Nat.choose (cap e) (u e : ℕ) : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (∏ e, (Nat.choose (cap e) (u e : ℕ) : ℝ)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    simp [Nat.cast_prod]
  rw [he,commonCurrentWeight_ofReal hJ,←ENNReal.ofReal_mul hn,splitWeightsR,
    ENNReal.ofReal_mul (currentW_nonneg hJ _)]

variable [Fintype V]

theorem jointFiberWeighted (src dst : E → V) {J : E → ℝ} (hJ : ∀ e, 0≤J e)
    (cap : E → ℕ) (u : UpCount cap) (A B : V → Parity) :
    ((if splitSources src dst cap A B u then ∏ e, Nat.choose (cap e) (u e : ℕ) else 0 : ℕ) : ℝ≥0∞) *
      commonCurrentWeight (ENNReal.ofReal ∘ J) cap =
    ENNReal.ofReal (singleWeightR src dst J A (fun e => (u e : ℕ))) *
      ENNReal.ofReal (singleWeightR src dst J B (fun e => cap e-(u e : ℕ))) := by
  by_cases hu : parity src dst (fun e => ((u e : ℕ) : Parity))=A <;>
    by_cases hd : parity src dst (fun e => ((cap e-(u e:ℕ):ℕ) : Parity))=B
  · rw [if_pos (show splitSources src dst cap A B u from ⟨hu,hd⟩)]
    simp only [singleWeightR,if_pos hu,if_pos hd]
    exact splitWeightsE hJ cap u
  · simp [splitSources, singleWeightR, hu,hd]
  · simp [splitSources, singleWeightR, hu,hd]
  · simp [splitSources, singleWeightR, hu,hd]

/-- Exact zero-field product disintegration across *all* two-current
multiplicities for the original nonnegative edge weights. -/
theorem jointSectorWeight_eq_product (src dst : E → V) {J : E → ℝ} (hJ : ∀ e, 0≤J e)
    (A B : V → Parity) :
    jointSectorWeight (ENNReal.ofReal ∘ J) src dst A B =
      singleSectorWeight src dst J A * singleSectorWeight src dst J B := by
  let f := fun (p : Σ cap : E → ℕ, UpCount cap) =>
    ENNReal.ofReal (singleWeightR src dst J A (fun e => (p.2 e:ℕ))) *
    ENNReal.ofReal (singleWeightR src dst J B (fun e => p.1 e-(p.2 e:ℕ)))
  calc
    _ = ∑' p, f p := by
      unfold jointSectorWeight
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro cap
      rw [jointSector_card_splits,Nat.cast_sum,Finset.sum_mul,tsum_fintype]
      exact Finset.sum_congr rfl (fun u _ => jointFiberWeighted src dst hJ cap u A B)
    _ = ∑' p : ((E → ℕ) × (E → ℕ)),
      ENNReal.ofReal (singleWeightR src dst J A p.1) *
        ENNReal.ofReal (singleWeightR src dst J B p.2) := by
      rw [←(jointMultiplicities E).tsum_eq f]
      apply tsum_congr
      intro p
      unfold f jointMultiplicities
      simp [Pi.add_apply]
    _ = _ := by
      rw [ENNReal.tsum_prod (f := fun a b =>
        ENNReal.ofReal (singleWeightR src dst J A a) *
        ENNReal.ofReal (singleWeightR src dst J B b))]
      simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,singleSectorWeight]

end SKCold.Current
end

#print axioms SKCold.Current.jointSectorWeight_eq_product
