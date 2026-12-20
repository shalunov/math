module

public import SKOriginalDiagonalPhysicalTrace
public import SKOriginalCalendarAction
public import SKOriginalFockDuhamel
public import SKSpectralHeatSplit
public import SKOrderedOperatorCut
public import SKOrderedTraceExchange
public import SKFockThermal

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] [DecidableEq J]

def physicalBathTraceCeiling (Ω g : J→ℝ) (β : ℝ) : ℝ :=
  Real.exp (β*zeroPoint Ω)*(2*∏ j,Real.exp (β*(g j)^2/Ω j)/(Ω j*β))

omit [DecidableEq J] in
private theorem physical_elastic_nonneg {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) :
    0≤physicalElastic Ω g :=
  Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hΩ j).le

/-- The exact driven original diagonal heat trace at the longest interval
has the finite-mode polynomial bound, from the actual Gibbs trace. -/
theorem original_diagonal_halfHS_bound {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    {β t : ℝ} (hβ : 0<β) (ht : 0<t) (n : ℕ) (htβ : t≤β)
    (hgap : β≤(n+1:ℕ)*t)
    {I : Type*} (b : HilbertBasis I ℝ (SKFock.Fock J)) :
    hsMass b (realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) (show 0≤t/2 by positivity)) ≤
      ENNReal.ofReal (physicalBathTraceCeiling Ω g β*((n:ℝ)+1)^Fintype.card J) := by
  have hh : t/2+t/2=t := by ring
  rw [realSpectralHeat_basis_mass,hh]
  have hS := SKFock.original_gibbs_summable Ω hΩ 0 g (originalDrivenBasis Ω g)
    (drivenEigenvalue Ω g) (originalDrivenBasis_eigen hΩ g) t ht
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hS]
  have hg := original_diagonal_partition_physical hΩ (show 0<t/2 by positivity) g
  rw [hh,spinDiagonalKernel_trace hΩ ht] at hg
  rw [hg]
  have hB := driven_bath_long_interval_bound (f:=physicalSpinForce Ω g false) hΩ hβ ht n htβ hgap
  have hS (r : ℝ) (j : J) :
      r*(physicalSpinForce Ω g false j)^2/(2*(Ω j)^2)= r*g j^2/Ω j := by
    rw [mul_div_assoc,physicalSpinForce_shift_energy hΩ,←mul_div_assoc]
  simp_rw [driven_diag_trace (hΩ _) ht,hS] at hB
  have hz : 0≤zeroPoint Ω := Finset.sum_nonneg fun j _ => div_nonneg (hΩ j).le (by norm_num)
  have h0 : Real.exp (t*zeroPoint Ω)≤Real.exp (β*zeroPoint Ω) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htβ hz)
  have hpos : 0≤∏ j,Real.exp (t*g j^2/Ω j)*(2*Real.sinh (Ω j*t/2))⁻¹ := by
    apply Finset.prod_nonneg
    intro j _
    have hj := hΩ j
    have hs := Real.sinh_pos_iff.mpr (show 0<Ω j*t/2 by positivity)
    positivity
  apply ENNReal.ofReal_le_ofReal
  unfold physicalBathTraceCeiling
  calc
    _ ≤ Real.exp (β*zeroPoint Ω)*(2*
        ((∏ j,Real.exp (β*g j^2/Ω j)/(Ω j*β))*((n:ℝ)+1)^Fintype.card J)) :=
      mul_le_mul h0 (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

omit [DecidableEq J] in
private theorem actual_word_split_gamma {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (u : SKFock.Fock J) (n : ℕ) :
    let D := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    originalCalendarWord Ω g hΩ Γ d u n =
      Γ^n • orderedOperatorWord D originalPauliX (fun i => (d i:ℝ)) n u := by
  let D := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
  have hD (i : ℕ) : D (d i) = realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) (d i).property.le := by
    have he : max (d i:ℝ) 0=(d i:ℝ) := max_eq_left (d i).property.le
    simp only [D,spectralOrbit,he]
  change originalCalendarWord Ω g hΩ Γ d u n =
    Γ^n • orderedOperatorWord D originalPauliX (fun i => (d i:ℝ)) n u
  induction n with
  | zero => rw [originalCalendarWord,orderedOperatorWord,hD,pow_zero,one_smul]
  | succ n hn =>
      simp only [originalCalendarWord,hn,←originalPauliX_action,map_smul,smul_smul,
        orderedOperatorWord,ContinuousLinearMap.comp_apply,hD,pow_succ]
      rw [mul_comm Γ]

def originalWordTraceCeiling (Ω g : J→ℝ) (β : ℝ) : ℝ :=
  (2*(Real.exp (physicalElastic Ω g*β))^2)*physicalBathTraceCeiling Ω g β

/-- Exact absolute Hilbert-basis diagonal bound for every fixed actual
positive calendar. Longest interval is chosen from its actual physical
lengths, and the polynomial precedes the ordered simplex factorial. -/
theorem actual_original_calendar_absolute_diagonal {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (d : ℕ→{t : ℝ // 0<t}) (n : ℕ)
    {I : Type*} (b : HilbertBasis I ℝ (SKFock.Fock J)) :
    (∑' i,ENNReal.ofReal |⟪b i,originalCalendarWord Ω g hΩ Γ d (b i) n⟫_ℝ|) ≤
      ENNReal.ofReal
        (originalWordTraceCeiling Ω g (orderedClockSum (fun i => (d i:ℝ)) n)*
          ((n:ℝ)+1)^Fintype.card J*|Γ|^n) := by
  let ds (i : ℕ) := (d i:ℝ)
  let β := orderedClockSum ds n
  let c := physicalElastic Ω g
  let H := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
  let f (i : Fin (n+1)) := ds i
  have hs : (∑ i,f i)=β := by
    unfold β orderedClockSum f
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [dif_pos (Finset.mem_range.mp hi)]
  have hβ : 0<β := by
    rw [←hs]
    exact Finset.sum_pos (fun i _ => (d i).property) Finset.univ_nonempty
  obtain ⟨k,hmax,havg⟩ := some_calendar_longest f
  have hD (i : ℕ) : ‖H (ds i)‖≤Real.exp (c*ds i) := by
    have he : max (ds i) 0=ds i := max_eq_left (d i).property.le
    have hN := realSpectralHeat_norm_le (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) (d i).property.le
    simpa only [H,spectralOrbit,he,c,ds,mul_comm] using hN
  have hc : 0≤c := physical_elastic_nonneg hΩ g
  obtain ⟨A,B,hW,hA,hB⟩ := orderedOperatorWord_cut hc
    (fun i => (d i).property.le) hD originalPauliX_norm_le n k (Nat.lt_succ_iff.mp k.isLt)
  let S := realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    (show 0≤ds k/2 by exact div_nonneg (d k).property.le (by norm_num))
  have hSplit : H (ds k)=(ContinuousLinearMap.adjoint S).comp S := by
    have he : max (ds k) 0=ds k := max_eq_left (d k).property.le
    simpa only [H,spectralOrbit,he,S,ds] using
      realSpectralHeat_half_split (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
        (drivenEigenvalue_lower hΩ g) (d k).property.le
  have hbk : ds k≤β := by
    rw [←hs]
    exact Finset.single_le_sum (f:=f) (fun i _ => (d i).property.le) (Finset.mem_univ k)
  have hkg : β≤(n+1:ℕ)*ds k := by
    rw [←hs]
    simpa only [Fintype.card_fin] using havg
  have hHS := original_diagonal_halfHS_bound hΩ g hβ (d k).property n hbk hkg b
  have haB : ‖A‖^2+‖B‖^2≤2*(Real.exp (c*β))^2 := by
    have ha := pow_le_pow_left₀ (norm_nonneg _) hA 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) hB 2
    change ‖A‖^2≤(Real.exp (c*β))^2 at ha
    change ‖B‖^2≤(Real.exp (c*β))^2 at hb
    linarith only [ha,hb]
  have hpoint (i : I) : ENNReal.ofReal |⟪b i,originalCalendarWord Ω g hΩ Γ d (b i) n⟫_ℝ| =
      ENNReal.ofReal (|Γ|^n)*ENNReal.ofReal
        |⟪b i,A ((ContinuousLinearMap.adjoint S) (S (B (b i))))⟫_ℝ| := by
    rw [actual_word_split_gamma hΩ Γ g d _ n,hW,hSplit,real_inner_smul_right,abs_mul,abs_pow,
      ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) _)]
    rfl
  simp_rw [hpoint]
  rw [ENNReal.tsum_mul_left]
  have h := (split_trace_absolute b A S B).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal haB) hHS)
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity : 0≤2*(Real.exp (c*β))^2),
    ←ENNReal.ofReal_mul (by positivity : 0≤|Γ|^n)]
  unfold originalWordTraceCeiling c β ds
  congr 1
  ring

#print axioms original_diagonal_halfHS_bound
#print axioms actual_original_calendar_absolute_diagonal
end SK.PhysicalRenewal.Mehl
