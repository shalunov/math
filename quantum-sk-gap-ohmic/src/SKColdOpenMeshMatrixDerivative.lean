module
public import SKColdCurrentRetardedDerivative
public import SKColdCurrentOpenMesh
public import SKColdPositiveMatrixComparison

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

def openRetardedJ {n : ℕ} (h : ℝ) (K : ℝ → ℝ) (x : Fin (n+1) → ℝ) :
    MeshEdge n → ℝ :=
  Sum.elim (fun _ => 0) (fun ij => h^2/2*K (x ij.1-x ij.2))

def openPhysicalFamily {n : ℕ} (Γ h : ℝ) (K : ℝ → ℝ)
    (x : Fin (n+1) → ℝ) (t : ℝ) : MeshEdge n → ℝ :=
  retardedInterp (openMeshJ Γ h (fun _ => 0) x) (openRetardedJ h K x) t

theorem openPhysicalFamily_one {n : ℕ} (Γ h : ℝ) (K : ℝ → ℝ)
    (x : Fin (n+1) → ℝ) :
    openPhysicalFamily Γ h K x 1 = openMeshJ Γ h K x := by
  funext e
  cases e with
  | inl i => simp [openPhysicalFamily,retardedInterp,openMeshJ,openRetardedJ]
  | inr i => simp [openPhysicalFamily,retardedInterp,openMeshJ,openRetardedJ]

def openPhysicalPair {n : ℕ} (Γ h : ℝ) (K : ℝ → ℝ)
    (x : Fin (n+1) → ℝ) (t : ℝ) (a b : Fin (n+1)) : ℝ :=
  spinExpect (bondAction (meshSrc n) (meshDst n) (openPhysicalFamily Γ h K x t))
    (endpointParity a b)

theorem openPhysicalPair_symm {n : ℕ} (Γ h : ℝ) (K : ℝ → ℝ)
    (x : Fin (n+1) → ℝ) (t : ℝ) (a b : Fin (n+1)) :
    openPhysicalPair Γ h K x t a b=openPhysicalPair Γ h K x t b a := by
  unfold openPhysicalPair endpointParity
  rw [add_comm (siteParity a) (siteParity b)]

private theorem exact_oriented_retarded_half {V : Type} [Fintype V]
    (G K : V → V → ℝ) (hG : ∀ a b,G a b=G b a) (hK : ∀ a b,K a b=K b a)
    (h : ℝ) (a b : V) :
    h*(∑ i : V,∑ j : V,(h^2/2*K i j)*(G b j*G i a+G a j*G i b)) =
      Winding.matrixRowProduct (fun i j => h*K i j) (fun i j => h*G i j)
        (fun i j => h*G i j) a b := by
  have hfirst (i j : V) : (h^2/2*K i j)*(G b j*G i a)=
      (h^2/2*K i j)*(G a i*G j b) := by rw [hG b j,hG i a,mul_comm (G j b)]
  have hswap : (∑ i : V,∑ j : V,(h^2/2*K i j)*(G a j*G i b)) =
      ∑ i : V,∑ j : V,(h^2/2*K i j)*(G a i*G j b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hK j i]
  simp only [mul_add,Finset.sum_add_distrib,hfirst,hswap]
  unfold Winding.matrixRowProduct
  simp only [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Actual normalized zero-field open telegraph mesh derivative enters the
positive matrix Riccati comparison with hK and hG. Its two half-weight
orientations account for exactly one ordered matrix product. -/
theorem openPhysicalPair_deriv_scaled_le {n : ℕ} {Γ h : ℝ} (hΓ : 0<Γ) (hh : 0<h)
    {K : ℝ → ℝ} (hn : ∀ t,0≤K t) (he : Function.Even K)
    (x : Fin (n+1) → ℝ) {t : ℝ} (ht : 0≤t) (a b : Fin (n+1)) :
    deriv (fun s => h*openPhysicalPair Γ h K x s a b) t ≤
      Winding.matrixRowProduct (fun i j => h*K (x i-x j))
        (fun i j => h*openPhysicalPair Γ h K x t i j)
        (fun i j => h*openPhysicalPair Γ h K x t i j) a b := by
  let L := openMeshJ Γ h (fun _ => 0) x
  let J := openRetardedJ h K x
  let G := openPhysicalPair Γ h K x t
  have hL (e : MeshEdge n) : 0≤L e := openMeshJ_nonneg hΓ hh (fun _ => le_rfl) x e
  have hJ (e : MeshEdge n) : 0≤J e := by
    cases e with
    | inl i => exact le_rfl
    | inr ij => exact mul_nonneg (by positivity) (hn _)
  have hOrd := retarded_deriv_twoPoint_le (meshSrc n) (meshDst n) hL hJ ht a b
  have hf := retarded_expect_hasDerivAt (meshSrc n) (meshDst n) L J (endpointParity a b) t
  have hEq :
      deriv (fun s => h*openPhysicalPair Γ h K x s a b) t =
        h*deriv (fun s => openPhysicalPair Γ h K x s a b) t := by
    have hf' : HasDerivAt (fun s => openPhysicalPair Γ h K x s a b) _ t := hf
    rw [(hf'.const_mul h).deriv,hf'.deriv]
  rw [hEq]
  refine (mul_le_mul_of_nonneg_left hOrd hh.le).trans_eq ?_
  change h*(∑ e : MeshEdge n,J e *
      (G b (meshDst n e)*G (meshSrc n e) a+G a (meshDst n e)*G (meshSrc n e) b))=_
  unfold MeshEdge
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [J,openRetardedJ,meshSrc,meshDst,Sum.elim_inl,Sum.elim_inr,zero_mul,
    Finset.sum_const_zero,zero_add]
  have hSym (u v : Fin (n+1)) : K (x u-x v)=K (x v-x u) := by
    rw [show x u-x v=-(x v-x u) by ring,he (x v-x u)]
  exact exact_oriented_retarded_half G (fun u v => K (x u-x v))
    (openPhysicalPair_symm Γ h K x t) hSym h a b

end SKCold.Current
end
#print axioms SKCold.Current.openPhysicalPair_deriv_scaled_le
