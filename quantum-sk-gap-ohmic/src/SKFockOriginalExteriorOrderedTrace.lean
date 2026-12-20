module

public import SKOriginalMarkedSpinPath

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Set Filter MeasureTheory Finset
open scoped InnerProductSpace Topology ENNReal lp

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
private theorem exterior_word_scale {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (u : SKFock.Fock J) (n : ℕ) :
    originalCalendarWord Ω g hΩ Γ d u n =
      Γ^n • orderedMarkedWord (originalDiagonalOrbit hΩ g) (fun _=>originalPauliX)
        (fun i => (d i:ℝ)) n u := by
  have hD (i : ℕ) : originalDiagonalOrbit hΩ g (d i) =
      realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
        (drivenEigenvalue_lower hΩ g) (d i).property.le := by
    simp only [originalDiagonalOrbit,spectralOrbit,max_eq_left (d i).property.le]
  induction n with
  | zero => rw [originalCalendarWord,orderedMarkedWord,hD,pow_zero,one_smul]
  | succ n hn =>
      simp only [originalCalendarWord,hn,←originalPauliX_action,map_smul,smul_smul,
        orderedMarkedWord,ContinuousLinearMap.comp_apply,hD,pow_succ]
      rw [mul_comm Γ]

theorem originalGapWord_exterior_mark_absolute {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀ j,0<Ω j) (Γ : ℝ) (g : J→ℝ) (b : HilbertBasis I ℝ (SKFock.Fock J))
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hY : ‖Y‖≤1)
    (n : ℕ) (d : Fin (n+1)→ℝ) (hd : ∀ j,0<d j) :
    (∑' i,ENNReal.ofReal |⟪b i,Y (originalGapWord hΩ Γ g (b i) n d)⟫_ℝ|) ≤
      ENNReal.ofReal (originalWordTraceCeiling Ω g (∑ j,d j)*((n:ℝ)+1)^Fintype.card J*|Γ|^n) := by
  let e := extendPositiveClock d hd
  have he : (fun i : Fin (n+1) => (e i:ℝ))=d := funext (extendPositiveClock_apply d hd)
  have hW := actual_original_variable_mark_absolute_diagonal hΩ g e n
    (fun _=>originalPauliX) (fun _=>originalPauliX_norm_le) Y hY b
  have hR (i : I) : originalGapWord hΩ Γ g (b i) n d =
      Γ^n • orderedMarkedWord (originalDiagonalOrbit hΩ g) (fun _=>originalPauliX)
        (fun i => (e i:ℝ)) n (b i) := by
    rw [←he,originalGapWord_eq,exterior_word_scale]
  simp_rw [hR,map_smul,real_inner_smul_right,abs_mul,abs_pow,
    ENNReal.ofReal_mul (pow_nonneg (abs_nonneg Γ) n),ENNReal.tsum_mul_left]
  have hK : (∑' i,ENNReal.ofReal |⟪b i,Y
      (orderedMarkedWord (originalDiagonalOrbit hΩ g) (fun _=>originalPauliX)
        (fun i=>(e i:ℝ)) n (b i))⟫_ℝ|) ≤
      ENNReal.ofReal (originalWordTraceCeiling Ω g (∑ j,d j)*((n:ℝ)+1)^Fintype.card J) := by
    simpa only [originalDiagonalOrbit,e,extendPositiveClock_clockSum] using hW
  calc
    _ ≤ ENNReal.ofReal (|Γ|^n)*ENNReal.ofReal
        (originalWordTraceCeiling Ω g (∑ j,d j)*((n:ℝ)+1)^Fintype.card J) := by gcongr
    _ = _ := by rw [←ENNReal.ofReal_mul (pow_nonneg (abs_nonneg Γ) n),mul_comm]

theorem original_exterior_trace_change_frame {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ u : SKFock.bathDomain Ω, (u:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g u=ell i • b i)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) {β : ℝ} (hβ : 0<β) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    (∑' i,⟪b i,Y (V β (b i))⟫_ℝ) =
      ∑' q : SKFock.Index J,⟪originalOccupationBasis q,Y (V β (originalOccupationBasis q))⟫_ℝ := by
  let C := originalEigenvalue_floor hΩ Γ g b ell hb
  let t := β/2
  have ht : 0<t := div_pos hβ (by norm_num)
  let T := realSpectralHeat b ell C ht.le
  have hl : hsMass b T≠⊤ := by
    simp only [T,realSpectralHeat_basis_mass]
    have hS := SKFock.original_gibbs_summable Ω hΩ Γ g b ell hb (t+t) (add_pos ht ht)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hS]
    exact ENNReal.ofReal_ne_top
  have hh : hsMass b (Y.comp T)≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl)
      (hsMass_comp_left b Y T)
  have hT : T.comp T=spectralOrbit b ell C β := by
    simp only [T,spectralOrbit,max_eq_left hβ.le,realSpectralHeat_comp b ell C ht.le ht.le]
    congr 1
    unfold t
    ring
  have he := actual_hs_product_trace_basis_irrel b originalOccupationBasis (Y.comp T) T hh hl
  have hApply (x : SKFock.Fock J) : T (T x)=spectralOrbit b ell C β x :=
    DFunLike.congr_fun hT x
  simpa only [ContinuousLinearMap.comp_apply,hApply,C] using he

def originalExteriorGapTrace {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (n : ℕ) (d : Fin (n+1)→ℝ) : ℝ :=
  ∑' q : SKFock.Index J,
    ⟪originalOccupationBasis q,Y (originalGapWord hΩ Γ g (originalOccupationBasis q) n d)⟫_ℝ

private theorem exterior_abs_summable_of_bound {I : Type*} {f : I→ℝ} {M : ℝ}
    (h : (∑' i,ENNReal.ofReal |f i|)≤ENNReal.ofReal M) :
    Summable (fun i=>|f i|) := by
  have hn : (∑' i,ENNReal.ofReal |f i|)≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hg := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hn)
  simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_ofReal (abs_nonneg _)] using hg

/-- The entire actual one-slab original ordered trace with one literal
norm-one bounded exterior measurement operator. Orders are not truncated,
and the mark is not counted as a transverse flip. -/
theorem original_full_ordered_trace_exterior {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i, ∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hY : ‖Y‖≤1) {β : ℝ} (hβ : 0<β) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    (∑' i,⟪b i,Y (V β (b i))⟫_ℝ) =
      ∑' n,gapCalendarIntegral n β (originalExteriorGapTrace hΩ Γ g Y n) := by
  intro V
  classical
  let a : HilbertBasis (SKFock.Index J) ℝ (SKFock.Fock J) := originalOccupationBasis
  let f (n : ℕ) (q : SKFock.Index J) (d : Fin (n+1)→ℝ) :=
    ⟪a q,Y (originalGapWord hΩ Γ g (a q) n d)⟫_ℝ
  let v (n : ℕ) (q : SKFock.Index J) := gapCalendarIntegral n β (f n q)
  let M := originalWordTraceCeiling Ω g β
  let P (n : ℕ) := M*((n:ℝ)+1)^Fintype.card J*|Γ|^n
  have hM : 0≤M := originalWordTraceCeiling_nonneg hΩ g hβ
  have hP (n : ℕ) : 0≤P n := by unfold P; positivity
  have hfc (n : ℕ) (q : SKFock.Index J) : Continuous (f n q) :=
    ((innerSL ℝ (a q)).comp Y).continuous.comp (originalGapWord_continuous hΩ Γ g (a q) n)
  have hp (n : ℕ) (d : Fin (n+1)→ℝ) (hpos : ∀j,0<d j) (hsum : (∑ j,d j)=β) :
      (∑' q,ENNReal.ofReal |f n q d|)≤ENNReal.ofReal (P n) := by
    simpa only [f,P,M,hsum] using originalGapWord_exterior_mark_absolute hΩ Γ g a Y hY n d hpos
  have habs (n : ℕ) : (∑' q,ENNReal.ofReal |v n q|)≤
      ENNReal.ofReal (M*((n:ℝ)+1)^Fintype.card J*((|Γ| *β)^n/(n.factorial:ℝ))) := by
    have h := gapCalendarIntegral_absolute_sum n hβ (hP n) (f n) (hfc n) (hp n)
    change (∑' q,ENNReal.ofReal |v n q|)≤_ at h
    refine h.trans_eq ?_
    rw [orderedVolume_factorial,mul_pow]
    unfold P
    congr 1
    ring
  obtain ⟨hs,hexch⟩ := ordered_trace_exchange v (Fintype.card J) hM (mul_nonneg (abs_nonneg _) hβ.le) habs
  have hti (n : ℕ) :
      (∑' q,v n q) = gapCalendarIntegral n β (originalExteriorGapTrace hΩ Γ g Y n) := by
    let F (s : Finset (SKFock.Index J)) (d : Fin (n+1)→ℝ) := ∑ q∈s,f n q d
    have hF (s : Finset (SKFock.Index J)) : Continuous (F s) :=
      continuous_finsetSum _ (fun q _ => hfc n q)
    have hFB (s : Finset (SKFock.Index J)) (d : Fin (n+1)→ℝ)
        (hd : ∀j,0<d j) (hc : (∑ j,d j)=β) :
        ‖F s d‖≤P n := by
      have h := finite_clock_sum_norm_le s (f n) (hP n) (hp n d hd hc)
      exact h
    have hT := gapCalendarIntegral_tendsto n hβ (hP n) F (originalExteriorGapTrace hΩ Γ g Y n) hF hFB
      (fun d hd hc => by
        have hS := exterior_abs_summable_of_bound (hp n d hd hc)
        exact (Summable.of_norm (by simpa only [Real.norm_eq_abs] using hS)).hasSum)
    let r (s : Finset (SKFock.Index J)) := ∑ q∈s,v n q
    have hr (s : Finset (SKFock.Index J)) : gapCalendarIntegral n β (F s)=r s :=
      gapCalendarIntegral_finset_sum s n β (f n) (fun q _ => hfc n q)
    simp_rw [hr] at hT
    have hsum : Summable (fun q => v n q) := Summable.of_norm
      (by simpa only [Real.norm_eq_abs] using hs.prod_factor n)
    have ht0 : Tendsto r atTop (𝓝 (∑' q,v n q)) := hsum.hasSum
    exact tendsto_nhds_unique ht0 hT
  have hdiag (q : SKFock.Index J) :
      ⟪a q,Y (V β (a q))⟫_ℝ = ∑' n,v n q := by
    let L : SKFock.Fock J→L[ℝ] ℝ := (innerSL ℝ (a q)).comp Y
    have h := original_fock_spin_series_all_vectors hΩ Γ g b ell hb hβ.le (a q)
    have hh (n : ℕ) : dysonWord (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) (a q) n β =
        gapCalendarIntegral n β (originalGapWord hΩ Γ g (a q) n) :=
      (gapCalendarIntegral_eq_dyson (originalDiagonalOrbit_continuous hΩ g)
        (originalDiagonalOrbit_loc hΩ g) (a q) n β).symm
    change spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb) β (a q) =
      ∑' n,dysonWord (originalDiagonalOrbit hΩ g) (Γ • originalPauliX) (a q) n β at h
    simp_rw [hh] at h
    have he := congrArg L h
    rw [L.map_tsum (originalGapWord_integral_summable hΩ Γ g (a q) hβ.le)] at he
    simp_rw [gapCalendarIntegral_mapL _ _ L (originalGapWord_continuous hΩ Γ g (a q) _)] at he
    have hL (n : ℕ) : (L ∘ originalGapWord hΩ Γ g (a q) n)=f n q := by
      funext d
      simp only [Function.comp_apply,L,ContinuousLinearMap.comp_apply,innerSL_apply_apply,f]
    simp_rw [hL] at he
    simpa only [V,L,ContinuousLinearMap.comp_apply,innerSL_apply_apply,v] using he
  rw [original_exterior_trace_change_frame hΩ Γ g b ell hb Y hβ]
  change (∑' q : SKFock.Index J,⟪a q,Y (V β (a q))⟫_ℝ) = _
  simp_rw [hdiag]
  rw [hexch]
  simp_rw [hti]


end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_full_ordered_trace_exterior
