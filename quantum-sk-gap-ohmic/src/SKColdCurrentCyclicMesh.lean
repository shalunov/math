module
public import SKColdCurrentOpenMesh
public import SKColdCyclicMeshPrior

@[expose] public section
noncomputable section
open Finset Set
open scoped BigOperators Classical
namespace SKCold.Current

def cyclicNext {n : ℕ} (hn : 0<n) (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,hn⟩

theorem closed_first {n : ℕ} (hn : 0<n) (a : Fin n → Bool) (i : Fin n) :
    (closeSpinsEquiv hn a).val i.castSucc=a i := by
  change Fin.lastCases (a ⟨0,hn⟩) a i.castSucc=a i
  exact Fin.lastCases_castSucc i

theorem closed_succ {n : ℕ} (hn : 0<n) (a : Fin n → Bool) (i : Fin n) :
    (closeSpinsEquiv hn a).val i.succ=a (cyclicNext hn i) := by
  unfold cyclicNext
  split
  · next h =>
    have he : i.succ=(⟨i.val+1,h⟩ : Fin n).castSucc := Fin.ext rfl
    rw [he,closed_first]
  · next h =>
    have he : i.succ=Fin.last n := Fin.ext (show i.val+1=n by omega)
    rw [he]
    change Fin.lastCases (a ⟨0,hn⟩) a (Fin.last n)=a ⟨0,hn⟩
    exact Fin.lastCases_last

def circularFreeP {n : ℕ} (hn : 0<n) (r : ℝ) (a : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, Marked.step r (a i) (a (cyclicNext hn i))

/-- Closing the actual checked Markov product produces all n cyclic nearest
edges, including the unique wrap, with no repeated terminal mark. -/
theorem closedFreeP_eq {n : ℕ} (hn : 0<n) (r : ℝ) (a : Fin n → Bool) :
    Marked.freeP r (closeSpinsEquiv hn a).val=circularFreeP hn r a := by
  unfold Marked.freeP circularFreeP
  simp_rw [closed_first,closed_succ]

abbrev CyclicEdge (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

def cyclicSrc {n : ℕ} : CyclicEdge n → Fin n := Sum.elim id Prod.fst
def cyclicDst {n : ℕ} (hn : 0<n) : CyclicEdge n → Fin n :=
  Sum.elim (cyclicNext hn) Prod.snd

def cyclicJ {n : ℕ} (Γ δ : ℝ) (K : ℝ → ℝ) (x : Fin n → ℝ) : CyclicEdge n → ℝ :=
  Sum.elim (fun _ => meshFreeBond (Marked.rho Γ δ))
    (fun ij => δ^2/2 * K (x ij.1-x ij.2))

def cyclicRetAction {n : ℕ} (δ : ℝ) (K : ℝ → ℝ) (x : Fin n → ℝ)
    (a : Fin n → Bool) : ℝ :=
  δ^2/2 * ∑ i, ∑ j, Marked.sg (a i)*K (x i-x j)*Marked.sg (a j)

theorem sg_eq_spinChar (b : Bool) : spinChar (boolParity b)=Marked.sg b := by
  cases b <;> simp [boolParity,Marked.sg]

theorem cyclicAction_formula {n : ℕ} (hn : 0<n) (Γ δ : ℝ) (K : ℝ → ℝ) (x : Fin n → ℝ)
    (a : Fin n → Bool) :
    bondAction cyclicSrc (cyclicDst hn) (cyclicJ Γ δ K x) (fun i => boolParity (a i)) =
      (∑ i, meshFreeBond (Marked.rho Γ δ) * spinChar (boolParity (a i)+boolParity (a (cyclicNext hn i)))) +
      cyclicRetAction δ K x a := by
  unfold bondAction
  rw [Fintype.sum_sum_type]
  simp only [cyclicSrc,cyclicDst,cyclicJ,Sum.elim_inl,Sum.elim_inr,id_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  unfold cyclicRetAction
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [spinChar_add,sg_eq_spinChar,sg_eq_spinChar]
  ring

/-- The literal cyclic Gibbs weight from the conditioned open telegraph
prior with retarded action on the distinct physical grid sites is the
ordinary labeled zero-field Ising cyclic mesh, up to one positive scale. -/
theorem cyclicWeight_exact {n : ℕ} (hn : 0<n) {Γ δ : ℝ} (hΓ : 0<Γ) (hδ : 0<δ)
    (K : ℝ → ℝ) (x : Fin n → ℝ) (a : Fin n → Bool) :
    closedMeshGibbsWeight Γ δ
      (fun b => cyclicRetAction δ K x (fun i => b i.castSucc)) (closeSpinsEquiv hn a).val =
      (meshScale (Marked.rho Γ δ))^n *
        Real.exp (bondAction cyclicSrc (cyclicDst hn) (cyclicJ Γ δ K x) (fun i => boolParity (a i))) := by
  unfold closedMeshGibbsWeight
  rw [closedFreeP_eq,closingMask,if_pos (closeSpinsEquiv hn a).property,one_mul,cyclicAction_formula]
  simp_rw [closed_first]
  unfold circularFreeP
  have hr := Marked.rho_range hΓ hδ
  simp_rw [step_as_bond hr.1 hr.2]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←Real.exp_sum,mul_assoc,←Real.exp_add]

end SKCold.Current
end

#print axioms SKCold.Current.closedFreeP_eq
#print axioms SKCold.Current.cyclicWeight_exact
