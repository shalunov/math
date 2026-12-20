module
public import SKStaticCoordinate
public import SKFreeProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical
namespace SK

def cloneTwoTape (a b : ℝ) : Tape 1 2 :=
  ((0 : Fin 1),a,(0 : Fin 1),b,())

def cloneTwoHistory (a b : ℝ) : History 1 :=
  record (fun _=>false) 2 (cloneTwoTape a b)

set_option backward.isDefEq.respectTransparency false in
theorem cloneTwo_spin (a b t : ℝ) (_hab : a<b) :
    spin (cloneTwoHistory a b) (0:Fin 1) t = if t∈Ico a b then -1 else 1 := by
  unfold spin SK.s spinPath cloneTwoHistory record trajectory cloneTwoTape
  rw [pathAt.eq_2]
  change (if (if t<a then (fun _ : Fin 1=>false) else
      pathAt t (Micro.flip 0 (fun _ : Fin 1=>false)) 1 ((0:Fin 1),b,())) (0:Fin 1)
    then (-1:ℝ) else 1) = _
  rw [pathAt.eq_2,pathAt.eq_1]
  by_cases h₁ : t<a
  · have ht : t∉Ico a b := fun h=>not_le_of_gt h₁ h.1
    simp [h₁,ht]
  · have hh : a≤t := le_of_not_gt h₁
    by_cases h₂ : t<b <;> simp [h₁,h₂,hh,Micro.flip,Set.mem_Ico]

theorem cloneTwo_time_mean {β a b : ℝ} (hβ : 0<β) (ha : 0<a) (hab : a<b) (hb : b<β) :
    timeMean β (0:Fin 1) (cloneTwoHistory a b)=1-2*(b-a)/β := by
  let D : Set ℝ := Ico (a/β) (b/β)
  have hD : MeasurableSet D := measurableSet_Ico
  have hc : IsProbabilityMeasure clock := inferInstance
  have hsub : D⊆Ioc 0 1 := by
    intro t ht
    refine ⟨lt_of_lt_of_le (div_pos ha hβ) ht.1,?_⟩
    exact ht.2.le.trans (le_of_lt ((div_lt_one hβ).2 hb))
  have hp (t : ℝ) :
      spin (cloneTwoHistory a b) (0:Fin 1) (β*t)=
        1-D.indicator (fun _=>(2:ℝ)) t := by
    rw [cloneTwo_spin a b (β*t) hab]
    have hh : β*t∈Ico a b ↔ t∈D := by
      change (a≤β*t ∧ β*t<b) ↔ a/β≤t ∧ t<b/β
      rw [div_le_iff₀ hβ,lt_div_iff₀ hβ,mul_comm β t]
    by_cases h : t∈D
    · rw [if_pos (hh.mpr h),indicator_of_mem h]
      norm_num
    · rw [if_neg (fun h'=>h (hh.mp h')),indicator_of_notMem h,sub_zero]
  have hν : clock.real D=(b-a)/β := by
    unfold Measure.real clock
    rw [Measure.restrict_apply hD,inter_eq_left.mpr hsub]
    change (volume (Ico (a/β) (b/β))).toReal=_
    rw [Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right hab.le hβ.le))]
    ring
  unfold timeMean
  simp_rw [hp]
  rw [integral_sub (integrable_const _) ((integrable_const (2:ℝ)).indicator hD),
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hD,smul_eq_mul,hν]
  ring

def cloneTwoTimeBox (a₁ a₂ b₁ b₂ : ℝ) : Set (Tape 1 2) :=
  univ ×ˢ (Ioo a₁ a₂ ×ˢ (univ ×ˢ (Ioo b₁ b₂ ×ˢ univ)))

theorem cloneTwoTimeBox_meas (a₁ a₂ b₁ b₂ : ℝ) :
    MeasurableSet (cloneTwoTimeBox a₁ a₂ b₁ b₂) := by
  unfold cloneTwoTimeBox
  exact MeasurableSet.univ.prod (measurableSet_Ioo.prod
    (MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ)))

set_option backward.isDefEq.respectTransparency false in
theorem cloneTwoTimeBox_pos {β a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁<a₂) (hb : b₁<b₂) (ha₁ : 0≤a₁) (ha₂ : a₂≤β) (hb₁ : 0≤b₁) (hb₂ : b₂≤β) :
    0<baseTape 1 β 2 (cloneTwoTimeBox a₁ a₂ b₁ b₂) := by
  have ha' : Ioo a₁ a₂ ⊆ Ioo 0 β := Ioo_subset_Ioo ha₁ ha₂
  have hb' : Ioo b₁ b₂ ⊆ Ioo 0 β := Ioo_subset_Ioo hb₁ hb₂
  let μN : Measure (Fin 1) := Measure.count
  let μR : Measure ℝ := volume.restrict (Ioo 0 β)
  let μ0 : Measure Unit := Measure.dirac ()
  change 0 < (μN.prod (μR.prod (μN.prod (μR.prod μ0))))
    ((univ : Set (Fin 1)) ×ˢ (Ioo a₁ a₂ ×ˢ ((univ : Set (Fin 1)) ×ˢ (Ioo b₁ b₂ ×ˢ (univ : Set Unit)))))
  simp only [Measure.prod_prod]
  have haV : μR (Ioo a₁ a₂)=ENNReal.ofReal (a₂-a₁) := by
    dsimp [μR]
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr ha',Real.volume_Ioo]
  have hbV : μR (Ioo b₁ b₂)=ENNReal.ofReal (b₂-b₁) := by
    dsimp [μR]
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hb',Real.volume_Ioo]
  rw [haV,hbV]
  have hmN : μN univ=1 := by simp [μN]
  have hm0 : μ0 univ=1 := Measure.dirac_apply_of_mem (mem_univ _)
  rw [hmN,hm0,one_mul,mul_one,one_mul]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne')

set_option backward.isDefEq.respectTransparency false in
theorem cloneTwo_weight {Γ β a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b<β) :
    closedWeight (0 : Cube 1→ℝ) Γ β (fun _=>false) 2 (cloneTwoTape a b) =
      ENNReal.ofReal (Γ^2) := by
  unfold closedWeight
  have hfinish : finish (fun _ : Fin 1=>false) 2 (cloneTwoTape a b)=(fun _=>false) := by
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp [finish,cloneTwoTape]
  rw [if_pos hfinish]
  rw [dyWeight.eq_2]
  change ENNReal.ofReal (if 0<a ∧ a<β then stay (0 : Cube 1→ℝ) 0 a (fun _=>false)*Γ*
      dyWeight (0 : Cube 1→ℝ) Γ β a (Micro.flip 0 (fun _=>false)) 1 ((0:Fin 1),b,()) else 0)=_
  rw [if_pos ⟨ha,hab.trans hb⟩,dyWeight.eq_2,if_pos ⟨hab,hb⟩,dyWeight.eq_1]
  simp [stay]
  ring_nf

set_option backward.isDefEq.respectTransparency false in
theorem cloneTwo_batch_box_mass {Γ β a₁ a₂ b₁ b₂ : ℝ} (hΓ : 0<Γ)
    (ha : a₁<a₂) (hb : b₁<b₂) (ha₁ : 0≤a₁) (hab : a₂≤b₁) (hb₂ : b₂≤β) :
    0<((baseTape 1 β 2).withDensity
      (closedWeight (0 : Cube 1→ℝ) Γ β (fun _=>false) 2)) (cloneTwoTimeBox a₁ a₂ b₁ b₂) := by
  let D := cloneTwoTimeBox a₁ a₂ b₁ b₂
  have hD := cloneTwoTimeBox_meas a₁ a₂ b₁ b₂
  have hp := cloneTwoTimeBox_pos ha hb ha₁ (hab.trans (hb.le.trans hb₂)) (ha₁.trans (ha.le.trans hab)) hb₂
  rw [withDensity_apply _ hD]
  have hh : (∫⁻ w in D,closedWeight (0 : Cube 1→ℝ) Γ β (fun _=>false) 2 w ∂baseTape 1 β 2) =
      ∫⁻ _ in D, ENNReal.ofReal (Γ^2) ∂baseTape 1 β 2 := by
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem hD
    intro w hw
    change Fin 1 × ℝ × Fin 1 × ℝ × Unit at w
    rcases w with ⟨i,a,j,b,v⟩
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i j
    cases v
    have ha' : a∈Ioo a₁ a₂ := hw.2.1
    have hb' : b∈Ioo b₁ b₂ := hw.2.2.2.1
    exact cloneTwo_weight (ha₁.trans_lt ha'.1) (ha'.2.trans (hab.trans_lt hb'.1)) (hb'.2.trans_le hb₂)
  rw [hh,lintegral_const,Measure.restrict_apply_univ]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hΓ)).ne' hp.ne')

set_option backward.isDefEq.respectTransparency false in
/-- Every open neighborhood of an interior time-mean has strictly
    positive mass under the literal one-spin original loop law.
    This uses exactly the positive two-flip tape boxes. -/
theorem clone_free_mean_interior_support {Γ β m ε : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    (hm : m∈Ioo (-1:ℝ) 1) (hε : 0<ε) :
    0<freeLoops 1 Γ β {p | timeMean β (0:Fin 1) p∈Ioo (m-ε) (m+ε)} := by
  let ell := β*(1-m)/2
  let a := (β-ell)/2
  let b := a+ell
  have hel : 0<ell ∧ ell<β := by
    dsimp [ell]
    constructor <;> nlinarith [hm.1,hm.2,mul_pos hβ (sub_pos.mpr hm.2),
      mul_pos hβ (by linarith [hm.1] : 0<1+m)]
  have ha : 0<a := by dsimp [a]; linarith
  have hb : b<β := by dsimp [b,a]; linarith
  let δ := min (min (a/2) ((β-b)/2)) (min (ell/4) (ε*β/8))
  have hδ : 0<δ := lt_min (lt_min (by positivity) (div_pos (sub_pos.mpr hb) (by norm_num)))
    (lt_min (div_pos hel.1 (by norm_num)) (by positivity))
  have hleft : δ≤a/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hright : δ≤(β-b)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hgap : δ≤ell/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε' : δ≤ε*β/8 := (min_le_right _ _).trans (min_le_right _ _)
  let D := cloneTwoTimeBox (a-δ) (a+δ) (b-δ) (b+δ)
  let E : Set (History 1) := {p | timeMean β (0:Fin 1) p∈Ioo (m-ε) (m+ε)}
  have hp := cloneTwo_batch_box_mass (β:=β) hΓ (a₁:=a-δ) (a₂:=a+δ) (b₁:=b-δ) (b₂:=b+δ)
    (by linarith) (by linarith) (by linarith) (by dsimp [b]; linarith)
    (by linarith)
  have hE : MeasurableSet E := (mean_tame β (0:Fin 1)).1 measurableSet_Ioo
  have hsub : D ⊆ record (fun _ : Fin 1=>false) 2 ⁻¹' E := by
    intro w hw
    change Fin 1 × ℝ × Fin 1 × ℝ × Unit at w
    rcases w with ⟨i,x,j,y,v⟩
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i j
    cases v
    have hₓ : x∈Ioo (a-δ) (a+δ) := hw.2.1
    have hᵧ : y∈Ioo (b-δ) (b+δ) := hw.2.2.2.1
    change timeMean β (0:Fin 1) (cloneTwoHistory x y)∈Ioo (m-ε) (m+ε)
    have hab : a+δ≤b-δ := by dsimp [b]; linarith
    rw [cloneTwo_time_mean (a:=x) (b:=y) hβ (by linarith [hₓ.1])
      (hₓ.2.trans (hab.trans_lt hᵧ.1)) (hᵧ.2.trans_le (by linarith))]
    have hm' : m=1-2*ell/β := by
      dsimp [ell]
      field_simp
      ring
    change _ ∧ _
    rw [hm']
    constructor
    · have hh : 2*(y-x)-2*ell < ε*β := by
        have hx := hₓ.1
        have hy := hᵧ.2
        dsimp [b] at hy
        linarith
      have hh' := (div_lt_iff₀ hβ).mpr hh
      rw [sub_div] at hh'
      linarith
    · have hh : 2*ell-2*(y-x) < ε*β := by
        have hx := hₓ.2
        have hy := hᵧ.1
        dsimp [b] at hy
        linarith
      have hh' := (div_lt_iff₀ hβ).mpr hh
      rw [sub_div] at hh'
      linarith
  let d : Cube 1→ℝ := 0
  let z : Cube 1 := fun _=>false
  have hB : 0<batch d Γ β z 2 E := by
    rw [batch,Measure.map_apply (measurable_record z 2) hE]
    exact hp.trans_le (measure_mono hsub)
  have hle : batch d Γ β z 2≤loopMass d Γ β :=
    (Measure.le_sum (batch d Γ β z) 2).trans (Measure.le_sum (fromStart d Γ β) z)
  have hpos : 0<loopMass d Γ β E := hB.trans_le (hle E)
  change 0<gibbsLoops d Γ β E
  rw [gibbsLoops,Measure.smul_apply,smul_eq_mul]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (partition_pos _ _))).ne' hpos.ne')

end SK
end
end
#print axioms SK.cloneTwo_time_mean
#print axioms SK.clone_free_mean_interior_support
