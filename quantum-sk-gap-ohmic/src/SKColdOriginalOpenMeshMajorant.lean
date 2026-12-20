module
public import SKColdOpenMeshFreePair
public import SKColdRenewalMatrixRestriction
public import SKColdPhysicalMeshMajorant

@[expose] public section
noncomputable section
open MeasureTheory Passive Transfer Marked Set Finset
open scoped ENNReal Classical BigOperators
namespace SKCold.Current
open Winding

private theorem originalSpinExpect_range {E V : Type} [Fintype E] [Fintype V]
    (src dst : E → V) {J : E → ℝ} (hJ : ∀ e,0≤J e) (A : V → Parity) :
    0≤spinExpect (bondAction src dst J) A ∧ spinExpect (bondAction src dst J) A≤1 := by
  let H := bondAction src dst J
  have hZ := spinPartition_empty_pos H
  refine ⟨div_nonneg (originalSpinPartition_nonneg src dst hJ A) hZ.le,?_⟩
  apply (div_le_one hZ).mpr
  unfold spinPartition
  apply Finset.sum_le_sum
  intro σ _
  have h0 : spinDot σ 0=0 := by simp [spinDot]
  rw [h0,spinChar_zero,mul_one]
  exact (mul_le_mul_of_nonneg_left (by unfold spinChar; split <;> norm_num)
    (Real.exp_pos _).le).trans_eq (mul_one _)

/-- The exact source bound G_h≤H_h on every actual original free interval.
Mesh spins are h-scaled on the left; their positive renewal profile is also
h-scaled on the right. The source Markov prior supplies the free interaction
at t=0, and the only new analytic condition is the literal per-mesh renewal
mass <1 (automatic for sufficiently fine h under the derived margin). -/
theorem original_open_mesh_majorant {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h)
    {K : ℝ → ℝ} (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ)))
    (hP : mass (latticeConv (physicalBath K h) (physicalFree Γ h))<1)
    (n : ℕ) (a b : Fin (n+1)) :
    h*originalMeshPair Γ h K (fun i => h*(i.val:ℝ)) a b ≤
      (physicalRenewal Γ K h ((b.val:ℤ)-(a.val:ℤ))).toReal := by
  let V := Fin (n+1)
  let v : V ↪ ℤ := ⟨fun i => Int.ofNat i.val,fun i j hEq => Fin.ext (Int.ofNat.inj hEq)⟩
  have hv (i : V) : v i=(i.val:ℤ) := rfl
  let x : V → ℝ := fun i => h*(i.val:ℝ)
  let Kₕ := physicalBath K h
  let F := physicalFree Γ h
  let P := latticeConv Kₕ F
  let G := fun t (i j : V) => h*openPhysicalPair Γ h K x t i j
  let B := fun t (i j : V) => realSeriesRenewal F P t (v j-v i)
  let J := fun (i j : V) => h*K (x i-x j)
  let ell := h+(mass F*(1-mass P)⁻¹).toReal
  have hF : mass F≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (physicalFree_mass hΓ hh)
  have hKₕ : mass Kₕ≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (physicalBath_mass hh hI he hn hm)
  have hBfin := seriesRenewal_bound_ne_top hF hP
  have hell : 0≤ell := add_nonneg hh.le ENNReal.toReal_nonneg
  have hx : regular h x := by
    intro i j
    dsimp [x]
    ring
  have hJ (i j : V) : 0≤J i j := mul_nonneg hh.le (hn _)
  have hKV (i j : V) : J i j=(Kₕ (v j-v i)).toReal := by
    simp only [J,Kₕ,physicalBath,symmetricSample,Function.comp_apply,x,hv,
      Int.cast_sub,Int.cast_natCast,ENNReal.toReal_mul,ENNReal.toReal_ofReal hh.le]
    rw [ENNReal.toReal_ofReal (hn _),←mul_sub]
    have hEven (s : ℝ) : K |s|=K (-s) := by
      by_cases hs : 0≤s
      · rw [abs_of_nonneg hs,he s]
      · rw [abs_of_neg (lt_of_not_ge hs)]
    rw [hEven,show -(h*((j.val:ℝ)-(i.val:ℝ)))=h*((i.val:ℝ)-(j.val:ℝ)) by ring]
  have hGDer (t : ℝ) (i j : V) :
      HasDerivAt (fun s => G s i j) (deriv (fun s => G s i j) t) t := by
    have h0 := retarded_expect_hasDerivAt (meshSrc n) (meshDst n)
      (openMeshJ Γ h (fun _ => 0) x) (openRetardedJ h K x) (endpointParity i j) t
    have hd := h0.const_mul h
    exact hd.congr_deriv hd.deriv.symm
  have hBDer (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i j : V) :
      HasDerivAt (fun s => B s i j)
        (latticeConv (latticeConv (seriesRenewal F P (ENNReal.ofReal t)) Kₕ)
          (seriesRenewal F P (ENNReal.ofReal t)) (v j-v i)).toReal t :=
    realSeriesRenewal_riccati hF hP ht (v j-v i)
  have hGr (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i j : V) :
      0≤G t i j ∧ G t i j≤ell := by
    have hL := openMeshJ_nonneg hΓ hh (fun _ => le_rfl) x
    have hJr (e : MeshEdge n) : 0≤openRetardedJ h K x e := by
      cases e with
      | inl _ => exact le_rfl
      | inr _ => exact mul_nonneg (by positivity) (hn _)
    have hI₀ (e : MeshEdge n) : 0≤openPhysicalFamily Γ h K x t e :=
      add_nonneg (hL e) (mul_nonneg ht.1 (hJr e))
    obtain ⟨h0,h1⟩ := originalSpinExpect_range (meshSrc n) (meshDst n) hI₀ (endpointParity i j)
    refine ⟨mul_nonneg hh.le h0,?_⟩
    have h1' : G t i j≤h := (mul_le_mul_of_nonneg_left h1 hh.le).trans_eq (mul_one _)
    exact h1'.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hBr (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i j : V) :
      0≤B t i j ∧ B t i j≤ell := by
    change 0≤realSeriesRenewal F P t (v j-v i) ∧ realSeriesRenewal F P t (v j-v i)≤ell
    rw [realSeriesRenewal_eq_toReal hF hP ht]
    have hτ : ENNReal.ofReal t≤1 := by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ht.2
    have hBd := seriesRenewal_le_mass (F := F) (P := P) hτ (v j-v i)
    exact ⟨ENNReal.toReal_nonneg,
      ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hBfin hBd) hBfin).mpr hBd).trans
        (le_add_of_nonneg_left hh.le)⟩
  have hSup (t : ℝ) (ht : t∈Ico (0:ℝ) 1) (i j : V) :
      matrixRowProduct J (B t) (B t) i j ≤ deriv (fun s => B s i j) t := by
    have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    rw [(hBDer t ht' i j).deriv]
    have hτ : ENNReal.ofReal t≤1 := by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ht.2.le
    let Q := seriesRenewal F P (ENNReal.ofReal t)
    have hQ : mass Q≠∞ := mass_seriesRenewal_ne_top hτ hF hP
    have hBB (u v' : V) : B t u v'=(Q (v v'-v u)).toReal :=
      realSeriesRenewal_eq_toReal hF hP ht' _
    unfold matrixRowProduct
    simp only [hBB,hKV]
    exact real_renewal_matrix_restriction v Q Kₕ Q hQ hKₕ hQ i j
  have hInit (i j : V) : G 0 i j≤B 0 i j := by
    change h*openPhysicalPair Γ h K x 0 i j≤realSeriesRenewal F P 0 (v j-v i)
    rw [openPhysicalPair_zero prior hΓ hh K hx]
    simp only [realSeriesRenewal,pow_succ,mul_zero,zero_mul,tsum_zero,add_zero]
    change h*rho Γ |x j-x i| ≤
      (ENNReal.ofReal h*ENNReal.ofReal (Real.exp ((-2*Γ)*|h*((v j-v i:ℤ):ℝ)|))).toReal
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hh.le,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have heq : x j-x i=h*((v j-v i:ℤ):ℝ) := by
      simp only [x,hv,Int.cast_sub,Int.cast_natCast]
      ring
    simp only [heq,rho,le_rfl]
  have hComp := positiveMatrix_comparison hell J hJ G B
    (fun t i j => deriv (fun s => G s i j) t) (fun t i j => deriv (fun s => B s i j) t)
    hGr hBr (fun i j t _ => (hGDer t i j).continuousAt.continuousWithinAt)
    (fun i j t ht => (hBDer t ht i j).continuousAt.continuousWithinAt)
    (fun t _ i j => hGDer t i j)
    (fun t ht i j =>
      (hBDer t ⟨ht.1,ht.2.le⟩ i j).congr_deriv (hBDer t ⟨ht.1,ht.2.le⟩ i j).deriv.symm)
    (fun t ht i j => openPhysicalPair_deriv_scaled_le hΓ hh hn he x ht.1 i j)
    hSup hInit 1 (by exact ⟨zero_le_one,le_rfl⟩) a b
  change h*openPhysicalPair Γ h K x 1 a b≤realSeriesRenewal F P 1 (v b-v a) at hComp
  rw [realSeriesRenewal_eq_toReal hF hP (by exact ⟨zero_le_one,le_rfl⟩)] at hComp
  have hel : openPhysicalPair Γ h K x 1 a b=originalMeshPair Γ h K x a b := by
    rw [originalMeshPair_eq hΓ hh]
    unfold openPhysicalPair
    rw [openPhysicalFamily_one]
  rw [hel] at hComp
  simpa only [x,hv,seriesRenewal,physicalRenewal,renewalKernel,P,F,Kₕ,ENNReal.ofReal_one,
    one_pow,one_mul] using hComp

end SKCold.Current
end
#print axioms SKCold.Current.original_open_mesh_majorant
