module
public import SKR102Pass13StationaryContact
public import SKWholeClockCurrent
public import SKR102ActualOrderedContinuation
public import SKR102ActualMixedClosed

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SK
open SKPressureContact ScalarCascade ActualTerminal

private theorem strict_stationary_dyad_tame (β : ℝ) {c : ℝ→ℝ}
    (hc : Tame c) : Tame (r102CircleDyad β c) :=
  ⟨r102_circle_dyad_meas hc.1,hc.2.choose,fun _=>hc.2.choose_spec _⟩

private theorem strict_stationary_dyad_norm_mass {β : ℝ} (hb : 0<β)
    {c : ℝ→ℝ} (hc : Tame c) (hp : Function.Periodic c β) :
    β*(∫ y,r102CircleDyad β c y ∂clock2)=∫ t in (0:ℝ)..β,c t := by
  rw [integral_prod_symm _ (tame_int (strict_stationary_dyad_tame β hc)),←integral_const_mul]
  simp_rw [r102_circle_col_mass hb hp]
  simp

private theorem strict_stationary_dyad_const_col {β : ℝ} (hb : 0<β)
    {c : ℝ→ℝ} (hc : Tame c) (hp : Function.Periodic c β) (x : ℝ) :
    (∫ y,r102CircleDyad β c (y,x) ∂clock)=(∫ y,r102CircleDyad β c y ∂clock2) := by
  apply mul_left_cancel₀ hb.ne'
  exact (r102_circle_col_mass hb hp x).trans (strict_stationary_dyad_norm_mass hb hc hp).symm

/-- At their actual zero-bias ring marks, two nonnegative stationary
fixed rows with product of ordinary susceptibilities <1 agree. The
positive-part bound is integrated with the literal probability clock;
neither an a priori order nor any arbitrary-β optimizer-basin input
is used. -/
theorem original_actual_stationary_one_sided_strict_ring {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β)
    {A B : Kern} {c u : ℝ→ℝ} (hc : Tame c) (hu : Tame u)
    (pc : Function.Periodic c β) (pu : Function.Periodic u β)
    (ec : Function.Even c) (eu : Function.Even u) (cn : ∀ t,0≤c t) (un : ∀ t,0≤u t)
    (hA : r102CircleDyad β c =ᵐ[clock2] A) (hB : r102CircleDyad β u =ᵐ[clock2] B)
    (hAFix : r102RingCov Γ β (ringField β 1 A) =ᵐ[clock2] A)
    (hBFix : r102RingCov Γ β (ringField β 1 B) =ᵐ[clock2] B)
    (strict : (∫ t in (0:ℝ)..β,c t)*(∫ t in (0:ℝ)..β,u t)<1) :
    ∀ᵐ z ∂clock2,B z≤A z := by
  let C := r102CircleDyad β c
  let U := r102CircleDyad β u
  let w := fun t=>max 0 (u t-c t)
  let W := r102CircleDyad β w
  have hw : Tame w := by
    obtain ⟨R,hR⟩ := hu.2
    obtain ⟨S,hS⟩ := hc.2
    refine ⟨measurable_const.max (hu.1.sub hc.1),R+S,fun t=>?_⟩
    change |max 0 (u t-c t)|≤R+S
    rw [abs_of_nonneg (le_max_left 0 _)]
    exact max_le (add_nonneg ((abs_nonneg _).trans (hR t)) ((abs_nonneg _).trans (hS t)))
      (by linarith only [(le_abs_self (u t)).trans (hR t),(neg_le_abs (c t)).trans (hS t)])
  have pw : Function.Periodic w β := by intro t; unfold w; rw [pu,pc]
  have ew : Function.Even w := by intro t; unfold w; rw [eu,ec]
  have ha : ∀ᵐ z ∂clock2,0≤A z := hA.mono fun z e=>e ▸ cn _
  have hb0 : ∀ᵐ z ∂clock2,0≤B z := hB.mono fun z e=>e ▸ un _
  have hd : (fun z=>max 0 (B z-A z)) =ᵐ[clock2] W := by
    filter_upwards [hA,hB] with z za zb
    rw [←za,←zb]
    rfl
  let sw := (Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving
  have hs : ∀ᵐ z ∂clock2, max 0 (B z-A z)=max 0 (B z.swap-A z.swap) := by
    filter_upwards [hd,sw.ae_eq_comp hd] with z p q
    change max 0 (B z.swap-A z.swap)=W z.swap at q
    rw [p,q]
    change w (β*(z.1-z.2))=w (β*(z.2-z.1))
    rw [show β*(z.2-z.1)=-(β*(z.1-z.2)) by ring,ew]
  have af : r102RingCov Γ β (ringField β 1 A) =ᵐ[clock2] C := hAFix.trans hA.symm
  have bf : r102RingCov Γ β (ringField β 1 B) =ᵐ[clock2] U := hBFix.trans hB.symm
  have aRow := Measure.ae_ae_of_ae_prod af
  have bCol := Measure.ae_ae_of_ae_prod (sw.ae_eq_comp bf)
  have hcmp : ∀ᵐ z ∂clock2,U z-C z≤β^2*squareTriple clock C W U z := by
    filter_upwards [ae_clock,af,bf,Measure.quasiMeasurePreserving_fst.ae aRow,
      Measure.quasiMeasurePreserving_snd.ae bCol] with z zz ac bu aZ bZ
    have b := r102_actual_ordinary_mixed_comparison hg hb 0 hb0 ha hs zz.1 zz.2
    rw [r102_mark_field_identification_one,r102_mark_field_identification_one] at b
    rw [r102_ring_zero_bias_connected hg hb _ zz.1 zz.2,ac,bu] at b
    refine b.trans_eq ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_clock,hd,Measure.quasiMeasurePreserving_fst.ae aZ,
      Measure.quasiMeasurePreserving_snd.ae bZ] with v vv ad ar br
    change r102RingCov Γ β (ringField β 1 B) (v.2,z.2)=U (v.2,z.2) at br
    rw [r102_ring_zero_bias_connected hg hb (ringField β 1 B) (y:=(v.2,z.2)) vv.2 zz.2,ad,ar,br]
  let m := ∫ z,W z ∂clock2
  have hm : 0≤m := integral_nonneg (fun _=>le_max_left 0 _)
  have hTw := strict_stationary_dyad_tame β hw
  have b := (whole_clock_ordered_positive clock (strict_stationary_dyad_tame β hc)
    (fun _=>cn _) hTw.1 (tame_int hTw) (fun _=>le_max_left 0 _)
    (strict_stationary_dyad_tame β hu) (fun _=>un _) (sq_nonneg β)
    (strict_stationary_dyad_const_col hb hc pc) (strict_stationary_dyad_const_col hb hw pw) hcmp).1
  have hf : β^2*((∫ z,C z ∂clock2)*m*(∫ z,U z ∂clock2))=
      (∫ t in (0:ℝ)..β,c t)*(∫ t in (0:ℝ)..β,u t)*m := by
    rw [←strict_stationary_dyad_norm_mass hb hc pc,←strict_stationary_dyad_norm_mass hb hu pu]
    ring
  change m≤_ at b
  rw [hf] at b
  have mz : m=0 := by
    by_contra hn
    have mp : 0<m := lt_of_le_of_ne hm (Ne.symm hn)
    nlinarith only [b,mul_pos mp (show 0<1-(∫ t in (0:ℝ)..β,c t)*(∫ t in (0:ℝ)..β,u t) by linarith)]
  have w0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
    (fun z : ℝ×ℝ=>show 0≤W z from le_max_left 0 _)) (tame_int hTw)).mp mz
  filter_upwards [hd,w0] with z h0 hw0
  exact sub_nonpos.mp ((le_max_right 0 (B z-A z)).trans_eq (h0.trans hw0))

/-- Recover both base fields at the named strict canonical ring C
from one genuine sampled zero-top branch, without a same-D assumption.
The independent input at C is its actual Marked-ring identification,
not an original many-spin optimizer or pressure hypothesis. -/
theorem pass13_zero_top_identifies_strict_canonical_ring
    {Γ β : ℝ} (hg : 0<Γ) {hb : 0<β} {N : ℕ→ℕ}
    {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained} {j : ℕ}
    {w : GridSpace β} (hAt : physicalAt hg.le hb N ρ x j w)
    (hZero : ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ z : ↥Band,
      AdmissibleTop hb (x.1 (j,j)) α z ∧ z.val=0 ∧
        continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α=
          physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))))
    {C : Kern} {c : ℝ→ℝ} (hc : Tame c) (pc : Function.Periodic c β) (ec : Function.Even c)
    (cn : ∀ t,0≤c t) (hC : r102CircleDyad β c =ᵐ[clock2] C)
    (hCFix : r102RingCov Γ β (ringField β 1 C) =ᵐ[clock2] C)
    (hstrict : (∫ t in (0:ℝ)..β,c t)<1) :
    x.1 (j,j)=C ∧ C∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 C)≤physicalF Γ β (ringField β 1 C) := by
  obtain ⟨ho,ht,u,hu,pu,eu,un,hU,hUFix,hcap⟩ := pass13_attached_zero_top_stationary_ring hAt hZero
  have p : (∫ t in (0:ℝ)..β,c t)*(∫ t in (0:ℝ)..β,u t)<1 :=
    ((mul_le_of_le_one_right (intervalIntegral.integral_nonneg hb.le (fun t _=>cn t)) hcap)).trans_lt hstrict
  have o := original_actual_stationary_one_sided_strict_ring hg hb hc hu pc pu ec eu cn un hC hU hCFix hUFix p
  have o' := original_actual_stationary_one_sided_strict_ring hg hb hu hc pu pc eu ec un cn hU hC hUFix hCFix
    (by rwa [mul_comm])
  have eq : x.1 (j,j)=C := Lp.ext ((o.and o').mono fun _ z=>le_antisymm z.1 z.2)
  exact ⟨eq,eq ▸ ho,eq ▸ ht⟩

end SK
end
end

#print axioms SK.original_actual_stationary_one_sided_strict_ring
#print axioms SK.pass13_zero_top_identifies_strict_canonical_ring
