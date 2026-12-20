module
public import SKColdCurrentBoundaryDeletion
public import DLRBridge

@[expose] public section
noncomputable section
open Finset Set
open scoped BigOperators Classical
namespace SKCold.Current

def boolParity : Bool ≃ Parity :=
  { toFun := fun b => if b then 0 else 1
    invFun := fun p => if p=0 then true else false
    left_inv := fun b => by cases b <;> simp
    right_inv := fun p => by rcases parity_cases p with rfl|rfl <;> simp }

def meshEncode (n : ℕ) : Transfer.Spins n ≃ (Fin (n+1) → Parity) :=
  { toFun := fun a i => boolParity (a i)
    invFun := fun a i => boolParity.symm (a i)
    left_inv := fun _ => funext fun _ => boolParity.symm_apply_apply _
    right_inv := fun _ => funext fun _ => boolParity.apply_symm_apply _ }

theorem mesh_sign {n : ℕ} (a : Transfer.Spins n) (i : Fin (n+1)) :
    spinChar (meshEncode n a i) = Transfer.spin a i := by
  cases h : a i <;> simp [meshEncode,boolParity,Transfer.spin,h]

def meshFreeBond (r : ℝ) : ℝ := Real.log ((1+r)/(1-r))/2
def meshScale (r : ℝ) : ℝ := (1-r)/2 * Real.exp (meshFreeBond r)

theorem meshScale_pos {r : ℝ} (hr : r<1) : 0<meshScale r :=
  mul_pos (div_pos (sub_pos.mpr hr) (by norm_num)) (Real.exp_pos _)

theorem meshFreeBond_nonneg {r : ℝ} (h0 : 0≤r) (h1 : r<1) : 0≤meshFreeBond r := by
  have h : (1:ℝ)≤(1+r)/(1-r) := (le_div_iff₀ (by linarith)).2 (by linarith)
  exact div_nonneg (Real.log_nonneg h) (by norm_num)

theorem step_as_bond {r : ℝ} (h0 : 0≤r) (h1 : r<1) (a b : Bool) :
    Marked.step r a b =
      meshScale r * Real.exp (meshFreeBond r * spinChar (boolParity a + boolParity b)) := by
  have hpos : 0 < (1+r)/(1-r) := div_pos (by linarith) (by linarith)
  have halg : meshFreeBond r+meshFreeBond r=Real.log ((1+r)/(1-r)) := by
    unfold meshFreeBond; ring
  have hsame : meshScale r*Real.exp (meshFreeBond r)=(1+r)/2 := by
    unfold meshScale
    rw [mul_assoc,←Real.exp_add,halg,Real.exp_log hpos]
    field_simp [show 1-r≠0 by linarith]
  have hdiff : meshScale r*Real.exp (-meshFreeBond r)=(1-r)/2 := by
    unfold meshScale
    rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have h11 : (1:Parity)+1=0 := addSelf 1
  cases a <;> cases b <;>
    simp [Marked.step,Marked.sg,boolParity,h11,hsame,hdiff,sub_eq_add_neg]

abbrev MeshEdge (n : ℕ) := Fin n ⊕ (Fin (n+1) × Fin (n+1))
def meshSrc (n : ℕ) : MeshEdge n → Fin (n+1) := Sum.elim Fin.castSucc Prod.fst
def meshDst (n : ℕ) : MeshEdge n → Fin (n+1) := Sum.elim Fin.succ Prod.snd

/-- Free nearest-neighbor labels are separate from all retarded ordered labels,
even when they occupy the same unordered pair. Their half-weights reproduce
the exact ordered physical DLR half-action. -/
def openMeshJ {n : ℕ} (Γ δ : ℝ) (K : ℝ → ℝ) (x : Fin (n+1) → ℝ) :
    MeshEdge n → ℝ :=
  Sum.elim (fun _ => meshFreeBond (Marked.rho Γ δ))
    (fun ij => δ^2/2 * K (x ij.1-x ij.2))

theorem openMeshJ_nonneg {n : ℕ} {Γ δ : ℝ} (hΓ : 0<Γ) (hδ : 0<δ)
    {K : ℝ → ℝ} (hK : ∀ t,0≤K t) (x : Fin (n+1) → ℝ) (e : MeshEdge n) :
    0≤openMeshJ Γ δ K x e := by
  cases e with
  | inl i => exact meshFreeBond_nonneg (Marked.rho_range hΓ hδ).1 (Marked.rho_range hΓ hδ).2
  | inr i => exact mul_nonneg (div_nonneg (sq_nonneg δ) (by norm_num)) (hK _)

theorem meshAction_formula {n : ℕ} (Γ δ : ℝ) (K : ℝ → ℝ) (x : Fin (n+1) → ℝ)
    (a : Transfer.Spins n) :
    bondAction (meshSrc n) (meshDst n) (openMeshJ Γ δ K x) (meshEncode n a) =
      (∑ i : Fin n, meshFreeBond (Marked.rho Γ δ) *
        spinChar (boolParity (a i.castSucc)+boolParity (a i.succ))) +
      Marked.actP δ K x (fun _ => 0) (Transfer.spin a) := by
  unfold bondAction
  rw [Fintype.sum_sum_type]
  simp only [meshSrc,meshDst,openMeshJ,Sum.elim_inl,Sum.elim_inr,meshEncode,Equiv.coe_fn_mk]
  congr 1
  rw [Fintype.sum_prod_type]
  unfold Marked.actP
  simp only [mul_zero,Finset.sum_const_zero,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [spinChar_add, show spinChar (boolParity (a i)) = Transfer.spin a i from mesh_sign a i,
    show spinChar (boolParity (a j)) = Transfer.spin a j from mesh_sign a j]
  ring

/-- Literal original Transfer.weight on an open fixed grid and zero field.
Only the spin-independent free-link constant is factored. -/
theorem meshWeight_exact {n : ℕ} {Γ δ : ℝ} (hΓ : 0<Γ) (hδ : 0<δ)
    (K : ℝ → ℝ) (x : Fin (n+1) → ℝ) (a : Transfer.Spins n) :
    Transfer.weight Γ δ 0 K x a =
      (meshScale (Marked.rho Γ δ))^n *
      Real.exp (bondAction (meshSrc n) (meshDst n) (openMeshJ Γ δ K x) (meshEncode n a)) := by
  rw [Marked.openForm,Marked.freeP,meshAction_formula]
  have hρ := Marked.rho_range hΓ hδ
  simp_rw [step_as_bond hρ.1 hρ.2]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←Real.exp_sum,mul_assoc,←Real.exp_add]

end SKCold.Current
end

#print axioms SKCold.Current.step_as_bond
#print axioms SKCold.Current.meshWeight_exact
