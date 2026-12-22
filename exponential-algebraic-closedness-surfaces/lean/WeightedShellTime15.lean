module
public import WeightedShellDensity15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace EAC.ResultI.Weighted15

def shellTimeSlice (μ:Measure (ℝ×ℝ)) (s:Set ℝ):Measure ℝ:=
  (μ.restrict (s ×ˢ univ)).map Prod.snd

def shellRadialMarginal (μ:Measure (ℝ×ℝ)):Measure ℝ:=
  (μ.restrict (univ ×ˢ Icc 0 1)).map Prod.fst

theorem shell_timeSlice_apply (μ:Measure (ℝ×ℝ)) (s t:Set ℝ) (ht:MeasurableSet t):
    shellTimeSlice μ s t=μ (s ×ˢ t):=by
  rw [shellTimeSlice,Measure.map_apply measurable_snd ht,Measure.restrict_apply (measurable_snd ht)]
  congr 1;ext ⟨x,y⟩;simp [and_comm]

theorem shell_radial_apply (μ:Measure (ℝ×ℝ)) (s:Set ℝ) (hs:MeasurableSet s):
    shellRadialMarginal μ s=μ (s ×ˢ Icc 0 1):=by
  rw [shellRadialMarginal,Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs)]
  congr 1;ext ⟨x,y⟩;simp

instance shell_radial_finite (μ:Measure (ℝ×ℝ)) [IsFiniteMeasureOnCompacts μ]:
    IsFiniteMeasureOnCompacts (shellRadialMarginal μ) where
  lt_top_of_isCompact _ h:=by rw [shell_radial_apply _ _ h.measurableSet];exact (h.prod isCompact_Icc).measure_lt_top

def timeTranslation (u:ℝ) (p:ℝ×ℝ):ℝ×ℝ:=(p.1,u+p.2)

theorem time_slice_haar (μ:Measure (ℝ×ℝ)) [IsFiniteMeasureOnCompacts μ]
    (inv:∀u,μ.map (timeTranslation u)=μ) (s:Set ℝ) (hs:MeasurableSet s)
    (K:Set ℝ) (hk:IsCompact K) (sub:s⊆K) :
    shellTimeSlice μ s=(shellRadialMarginal μ s) • volume:=by
  let ν:=shellTimeSlice μ s
  letI : IsFiniteMeasureOnCompacts ν:=⟨fun t ht=>by
    change shellTimeSlice μ s t<∞;rw [shell_timeSlice_apply _ _ _ ht.measurableSet]
    exact (measure_mono (Set.prod_mono sub (Set.Subset.rfl))).trans_lt (hk.prod ht).measure_lt_top⟩
  letI : ν.IsAddLeftInvariant:=⟨fun u=>by
    ext1 t ht
    rw [Measure.map_apply (measurable_const_add _) ht]
    change shellTimeSlice μ s _=shellTimeSlice μ s _
    rw [shell_timeSlice_apply _ _ _ ((measurable_const_add u) ht),shell_timeSlice_apply _ _ _ ht]
    have m:Measurable (timeTranslation u):=by fun_prop [timeTranslation]
    calc
      _ = μ ((timeTranslation u) ⁻¹' (s ×ˢ t)):=rfl
      _ = μ.map (timeTranslation u) (s ×ˢ t):=(Measure.map_apply m (hs.prod ht)).symm
      _ = _:=by rw [inv]⟩
  let c:=Measure.addHaarScalarFactor ν (volume:Measure ℝ)
  have eq:ν=(c:ℝ≥0∞) • volume:=Measure.isAddLeftInvariant_eq_smul _ _
  have base:ν (Icc 0 1)=shellRadialMarginal μ s:=by
    rw [shell_radial_apply _ _ hs];exact shell_timeSlice_apply _ _ _ measurableSet_Icc
  have cval:(c:ℝ≥0∞)=shellRadialMarginal μ s:=by
    rw [eq,Measure.smul_apply,Real.volume_Icc] at base;simp at base;exact base
  rw [←cval];exact eq

theorem time_invariant_product (μ:Measure (ℝ×ℝ)) [IsFiniteMeasureOnCompacts μ]
    (inv:∀u,μ.map (timeTranslation u)=μ):
    μ=(shellRadialMarginal μ).prod volume:=by
  symm;apply Measure.prod_eq
  intro s t hs ht
  let S:ℕ→Set ℝ:=fun n=>s∩Icc (-(n:ℝ)) n
  have meas (n:ℕ):MeasurableSet (S n):=hs.inter measurableSet_Icc
  have mono:Monotone S:=by
    intro i j ij x hx
    have q:(i:ℝ)≤j:=by exact_mod_cast ij
    exact ⟨hx.1,(neg_le_neg q).trans hx.2.1,hx.2.2.trans q⟩
  have union:⋃n,S n=s:=by
    ext x;constructor
    · intro mem;obtain ⟨i,hi⟩:=Set.mem_iUnion.mp mem;exact hi.1
    · intro hx;obtain ⟨i,hi⟩:=exists_nat_gt |x|;exact Set.mem_iUnion.mpr ⟨i,hx,by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
  have rect (i:ℕ):μ (S i ×ˢ t)=(shellRadialMarginal μ) (S i)*volume t:=by
    rw [←shell_timeSlice_apply _ _ _ ht,time_slice_haar μ inv _ (meas i) _ isCompact_Icc Set.inter_subset_right];rfl
  have eq:(⋃i,S i ×ˢ t)=s ×ˢ t:=by rw [←Set.iUnion_prod_const,union]
  have m:Monotone (fun i=> S i ×ˢ t):=fun i j le=>Set.prod_mono (mono le) Set.Subset.rfl
  rw [←eq,m.measure_iUnion,←union,mono.measure_iUnion]
  simp_rw [rect]
  rw [ENNReal.iSup_mul]
end EAC.ResultI.Weighted15
end
