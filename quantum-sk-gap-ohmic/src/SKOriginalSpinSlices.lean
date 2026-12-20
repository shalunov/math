module

public import SKFockCoupling
public import SKFockFiniteCoherent

@[expose] public section


noncomputable section
open scoped ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*}

/-- The literal original SKFock spin slice: its occupation index is intact
and no global spin/spatial identification is needed. -/
def originalSpinSlice (s : Bool) (u : SKFock.Fock J) : FiniteBathFock J :=
  ⟨fun q => u (s,q), (SKFock.square_summable_iff _).mp
    ((SKFock.square_summable u).comp_injective
      (show Function.Injective (fun q : J→ℕ => (s,q)) from fun _ _ h => congrArg Prod.snd h))⟩

theorem originalSpinSlice_at (s : Bool) (u : SKFock.Fock J) (q : J→ℕ) :
    originalSpinSlice s u q = u (s,q) := rfl

/-- Inclusion of a single spin sector in the exact original occupation
Hilbert space. -/
def originalSpinPlace (s : Bool) (u : FiniteBathFock J) : SKFock.Fock J :=
  ⟨fun p => if p.1=s then u p.2 else 0,
    (SKFock.square_summable_iff _).mp (by
      apply (summable_prod_of_nonneg (fun _ : SKFock.Index J => sq_nonneg _)).mpr
      refine ⟨fun r => ?_,summable_of_hasFiniteSupport (Set.toFinite _)⟩
      by_cases hr : r=s
      · simpa only [hr,if_true] using (SKFock.square_summable_iff _).mpr
          (lp.memℓp u)
      · simpa only [hr,if_false,zero_pow two_ne_zero] using
          (summable_zero : Summable (fun _ : J→ℕ => (0:ℝ))))⟩

theorem originalSpinPlace_at (s : Bool) (u : FiniteBathFock J) (p : SKFock.Index J) :
    originalSpinPlace s u p = if p.1=s then u p.2 else 0 := rfl

theorem originalSpinSlice_place (s : Bool) (u : FiniteBathFock J) :
    originalSpinSlice s (originalSpinPlace s u) = u := by
  apply lp.ext
  funext q
  simp only [originalSpinSlice_at,originalSpinPlace_at,if_true]

theorem originalSpinPlace_decomposition (u : SKFock.Fock J) :
    originalSpinPlace false (originalSpinSlice false u) +
      originalSpinPlace true (originalSpinSlice true u) = u := by
  apply lp.ext
  funext p
  rw [lp.coeFn_add]
  change originalSpinPlace false (originalSpinSlice false u) p +
    originalSpinPlace true (originalSpinSlice true u) p = u p
  rcases p with ⟨s,q⟩
  cases s <;> simp [originalSpinPlace_at,originalSpinSlice_at]

/-- Actual X swaps the literal original spin slices, with no factor of two. -/
theorem originalSpinSlice_x (s : Bool) (u : SKFock.Fock J) :
    originalSpinSlice s (SKFock.spinXLinear u) = originalSpinSlice (!s) u := by
  apply lp.ext
  funext q
  rw [originalSpinSlice_at,originalSpinSlice_at,SKFock.spinX_at]
  rfl

/-- Actual Z acts by +1 on Bool false and -1 on Bool true. -/
theorem originalSpinSlice_z (s : Bool) (u : SKFock.Fock J) :
    originalSpinSlice s (SKFock.spinZ u) =
      (if s then (-1:ℝ) else 1) • originalSpinSlice s u := by
  apply lp.ext
  funext q
  rw [originalSpinSlice_at,SKFock.spinZ_at,lp.coeFn_smul]
  rfl

variable [Fintype J] [DecidableEq J]

theorem originalSpinSlice_coherent_hamiltonian (Ω : J→ℝ) (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (s : Bool) (u : SKFock.bathDomain Ω) (q : J→ℕ) :
    originalSpinSlice s (SKFock.coupled Ω hΩ Γ g u) q =
      (∑ j, Ω j*(q j:ℝ))*originalSpinSlice s (u:SKFock.Fock J) q -
      Γ*originalSpinSlice (!s) (u:SKFock.Fock J) q +
      ∑ j, ((if s then (-1:ℝ) else 1)*g j) *
        ((if 0<q j then Real.sqrt (q j:ℝ)*
            originalSpinSlice s (u:SKFock.Fock J) (Function.update q j (q j-1)) else 0) +
          Real.sqrt ((q j:ℝ)+1)*
            originalSpinSlice s (u:SKFock.Fock J) (Function.update q j (q j+1))) := by
  rw [originalSpinSlice_at]
  change (SKFock.bathAction Ω + SKFock.perturbation Ω hΩ Γ g) u (s,q) = _
  have hb : SKFock.bathAction Ω u (s,q) = (∑ j,Ω j*(q j:ℝ))*(u:SKFock.Fock J) (s,q) := rfl
  simp only [SKFock.perturbation,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.sum_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,lp.coeFn_add,
    lp.coeFn_smul,lp.coeFn_sum,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
    SKFock.spinZ_at,SKFock.spinX_at,SKFock.createOn_at,SKFock.destroyOn_at,
    originalSpinSlice_at,SKFock.flipEquiv,Equiv.coe_fn_mk,
    SKFock.spinSign,SKFock.raise,SKFock.lower,SKFock.up,SKFock.down,neg_mul]
  rw [hb,sub_eq_add_neg,add_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms originalSpinSlice_x
#print axioms originalSpinSlice_z
#print axioms originalSpinSlice_coherent_hamiltonian

end SK.PhysicalRenewal.Mehl
