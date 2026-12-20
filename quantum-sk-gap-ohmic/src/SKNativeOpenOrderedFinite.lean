module
public import SKColdPhysicalColdCrop
public import SKCurrentUnorderedNormalized

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

def rcBoolParity : Bool ≃ Parity where
  toFun b := boolParity (!b)
  invFun p := !(boolParity.symm p)
  left_inv b := by simp
  right_inv p := by simp

theorem rcBoolParity_spin (b : Bool) : spinChar (rcBoolParity b)=SK.RandomCurrent.sign b := by
  cases b <;> simp [rcBoolParity,boolParity,SK.RandomCurrent.sign]

def rcConfig (V : Type*) : (V→Bool)≃(V→Parity) where
  toFun σ v := rcBoolParity (σ v)
  invFun σ v := rcBoolParity.symm (σ v)
  left_inv σ := funext fun v=>rcBoolParity.symm_apply_apply (σ v)
  right_inv σ := funext fun v=>rcBoolParity.apply_symm_apply (σ v)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
theorem rcConfig_char (σ : V→Bool) (A : V→Parity) :
    spinChar (spinDot (rcConfig V σ) A)=SK.RandomCurrent.character A σ := by
  rw [spinDot,spinChar_sum,SK.RandomCurrent.character]
  apply Finset.prod_congr rfl
  intro v _
  change spinChar (rcBoolParity (σ v)*A v)=SK.RandomCurrent.sign (σ v)^(A v).val
  rcases parity_cases (A v) with z|o
  · simp [z]
  · simp [o,rcBoolParity_spin,ZMod.val_one]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem rcConfig_bonds (s t : E→V) (J : E→ℝ) (σ : V→Bool) :
    bondAction s t J (rcConfig V σ)=
      ∑ e,J e*(SK.RandomCurrent.sign (σ (s e))*SK.RandomCurrent.sign (σ (t e))) := by
  simp only [bondAction,spinChar_add,rcConfig,Equiv.coe_fn_mk,rcBoolParity_spin]

omit [DecidableEq E] in
/-- Exact reindexing of the same original finite spin partition functions.
The Bool conventions are opposite, and the sign adapter accounts for it. -/
theorem native_partition_eq_isingSpinSum (s t : E→V) (J : E→ℝ) (A : V→Parity) :
    spinPartition (bondAction s t J) A=SK.RandomCurrent.isingSpinSum s t J A := by
  let F (σ : V→Bool) := SK.RandomCurrent.character A σ *
    Real.exp (∑ e,J e*(SK.RandomCurrent.sign (σ (s e))*SK.RandomCurrent.sign (σ (t e))))
  let G (σ : V→Parity) := Real.exp (bondAction s t J σ)*spinChar (spinDot σ A)
  have he : (∑ σ,F σ)=∑ σ,G σ := by
    apply Fintype.sum_equiv (rcConfig V)
    intro σ
    unfold F G
    rw [rcConfig_char,rcConfig_bonds,mul_comm]
  unfold spinPartition SK.RandomCurrent.isingSpinSum
  symm
  convert he using 1; first | rfl | exact Subsingleton.elim _ _ |
    exact Finset.sum_congr (Finset.ext (fun _=>by simp only [Finset.mem_univ])) (fun _ _=>rfl)

omit [Fintype V] in
theorem native_pairSource_eq (x y : V) : endpointParity x y=SK.RandomCurrent.pairSource x y := by
  funext v
  by_cases hx : v=x <;> by_cases hy : v=y <;>
    simp [endpointParity,siteParity,SK.RandomCurrent.pairSource,hx,hy]

def nativeGraphPair (s t : E→V) (J : E→ℝ) (x y : V) : ℝ :=
  spinExpect (bondAction s t J) (endpointParity x y)

theorem nativeGraphPair_eq_current (s t : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e) (x y : V) :
    nativeGraphPair s t J x y=SK.RandomCurrent.zeroFieldCov s t J x y := by
  rw [nativeGraphPair,spinExpect,native_partition_eq_isingSpinSum,native_partition_eq_isingSpinSum,
    native_pairSource_eq,SK.RandomCurrent.zeroFieldCov,SK.RandomCurrent.normalized_spin_eq_current s t hJ]

/-- The actual generic ordered old-by-new current bound, re-expressed in
the original native open-Gibbs normalization (not an integrated max-row bound). -/
theorem nativeGraphPair_ordered (s t : E→V) {L J : E→ℝ}
    (hL : ∀ e,0≤L e) (hLJ : ∀ e,L e≤J e) (x y : V) :
    nativeGraphPair s t J x y-nativeGraphPair s t L x y ≤
      ∑ e,(J e-L e)*(nativeGraphPair s t L x (s e)*nativeGraphPair s t J (t e) y+
        nativeGraphPair s t L x (t e)*nativeGraphPair s t J (s e) y) := by
  have hJ e := (hL e).trans (hLJ e)
  simp_rw [nativeGraphPair_eq_current s t hJ,nativeGraphPair_eq_current s t hL]
  have h := SK.RandomCurrent.unordered_original_zerofield_comparison s t hL hJ x y
  simpa only [max_eq_left (sub_nonneg.mpr (hLJ _))] using h

end SKCold.Current
end
#print axioms SKCold.Current.native_partition_eq_isingSpinSum
#print axioms SKCold.Current.nativeGraphPair_eq_current
#print axioms SKCold.Current.nativeGraphPair_ordered
