module

public import MarkedSingle

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace Paper3.UnfrozenUpper

def preArc (L eta x : ℝ) : Set ℝ :=
  Ioo (max 0 (x-eta)) x ∪ Ioo (L+x-eta) L

def postArc (L eta x : ℝ) : Set ℝ :=
  Ioo x (min L (x+eta)) ∪ Ioo 0 (x+eta-L)

def clockCount {m : ℕ} (u : Fin m → ℝ) (y : ℝ) : ℕ :=
  ∑ j, if u j ≤ y then 1 else 0

def clockPreCount {m : ℕ} (u : Fin m → ℝ) (x : ℝ) : ℕ :=
  ∑ j, if u j < x then 1 else 0

theorem value_count (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) (y : ℝ) :
    Paper3.value (Paper3.encode k b u) y = xor b (decide (clockCount u y % 2 = 1)) := by
  have h : (∑ j ∈ Finset.range (2*k), if (Paper3.encode k b u).2.2 j ≤ y then (1:ℕ) else 0) =
      clockCount u y := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp [Paper3.encode,j.isLt,clockCount]
  change xor b (decide (((∑ j ∈ Finset.range (2*k),
      if (Paper3.encode k b u).2.2 j ≤ y then (1:ℕ) else 0) % 2) = 1)) = _
  rw [h]

theorem count_at_mark {m : ℕ} {u : Fin m → ℝ} {i : Fin m}
    (htie : ∀ j ≠ i, u j ≠ u i) :
    clockCount u (u i) = clockPreCount u (u i) + 1 := by
  have hp (j : Fin m) : (if u j≤u i then (1:ℕ) else 0) =
      (if u j<u i then 1 else 0) + (if j=i then 1 else 0) := by
    by_cases h : j=i
    · subst j; simp
    · have hh : u j≤u i ↔ u j<u i := ⟨fun h' => h'.lt_of_ne (htie _ h), le_of_lt⟩
      simp [hh,h]
  unfold clockCount clockPreCount
  simp_rw [hp,Finset.sum_add_distrib]
  simp

theorem flip_parity (b : Bool) (n : ℕ) :
    xor b (decide ((n+1)%2=1)) = !(xor b (decide (n%2=1))) := by
  by_cases h : n%2=1
  · have h' : ¬(n+1)%2=1 := by omega
    cases b <;> simp [h,h']
  · have h' : (n+1)%2=1 := by omega
    cases b <;> simp [h,h']

/-- Isolated true physical jump: the two arcs bordering it have
    opposite constant signs, including when the arc crosses the seam. -/
theorem isolated_arc_signs {L eta : ℝ} (he : 0<eta) (heL : eta<L)
    (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ)
    (hu : ∀ j, u j ∈ Icc 0 L) (i : Fin (2*k))
    (hn : ∀ j ≠ i, (u i,u j) ∉ circBand L eta) :
    ∃ v : Bool,
      (∀ t ∈ preArc L eta (u i), Paper3.value (Paper3.encode k b u) t=v) ∧
      (∀ t ∈ postArc L eta (u i), Paper3.value (Paper3.encode k b u) t= !v) := by
  let x := u i
  have hn0 (j : Fin (2*k)) (hj : j≠i) : u j < x-eta ∨ x+eta < u j := by
    have h := hn j hj
    change u j ∉ (Icc (x-eta) (x+eta) ∪ Icc (x+L-eta) (x+L+eta) ∪ Icc (x-L-eta) (x-L+eta)) at h
    rcases le_or_gt (x-eta) (u j) with h1|h1
    · right
      exact lt_of_not_ge fun h2 => h (Or.inl (Or.inl ⟨h1,h2⟩))
    · exact Or.inl h1
  have hnp (j : Fin (2*k)) (hj : j≠i) : u j < x+L-eta := by
    exact lt_of_not_ge fun h =>
      hn j hj (Or.inl (Or.inr ⟨h,by linarith [(hu i).1,(hu j).2]⟩))
  have hnm (j : Fin (2*k)) (hj : j≠i) : x-L+eta < u j := by
    exact lt_of_not_ge fun h =>
      hn j hj (Or.inr ⟨by linarith [(hu i).2,(hu j).1],h⟩)
  have htie (j : Fin (2*k)) (hj : j≠i) : u j ≠ u i := by
    rcases hn0 j hj with h|h <;> dsimp [x] at h <;> intro eq <;> linarith
  refine ⟨xor b (decide (clockPreCount u x % 2 = 1)),?_,?_⟩
  · intro t ht
    rw [value_count]
    have hc : clockCount u t % 2 = clockPreCount u x % 2 := by
      change t ∈ Ioo (max 0 (x-eta)) x ∨ t ∈ Ioo (L+x-eta) L at ht
      rcases ht with ht|ht
      · congr 1
        unfold clockCount clockPreCount
        apply Finset.sum_congr rfl
        intro j _
        have hxe : x-eta<t := ((le_max_right 0 _).trans_lt ht.1)
        have hjh : u j≤t ↔ u j<x := by
          by_cases hj : j=i
          · subst j; dsimp [x] at *; simp [not_le.mpr ht.2]
          rcases hn0 j hj with h|h
          · simp [show u j≤t by linarith,show u j<x by linarith]
          · simp [show ¬u j≤t by linarith [ht.2],show ¬u j<x by linarith]
        simp [hjh]
      · have hηx : x<eta := by linarith [ht.1,ht.2]
        have hpre : clockPreCount u x=0 := by
          unfold clockPreCount
          apply Finset.sum_eq_zero
          intro j _
          by_cases hji : j=i
          · subst j; simp [x]
          rcases hn0 j hji with h|h
          · exact False.elim (by linarith [(hu j).1])
          · simp [show ¬u j<x by linarith]
        have htot : clockCount u t=2*k := by
          unfold clockCount
          calc _ = ∑ _j : Fin (2*k), (1:ℕ) := by
                 apply Finset.sum_congr rfl
                 intro j _
                 have h : u j≤t := by
                   by_cases hj : j=i
                   · subst j; dsimp [x] at *; linarith [ht.1]
                   linarith [hnp j hj,ht.1]
                 simp [h]
               _ = _ := by simp
        rw [hpre,htot]
        omega
    rw [hc]
  · intro t ht
    rw [value_count,← flip_parity]
    have hc : clockCount u t % 2 = (clockPreCount u x+1)%2 := by
      change t ∈ Ioo x (min L (x+eta)) ∨ t ∈ Ioo 0 (x+eta-L) at ht
      rcases ht with ht|ht
      · rw [← count_at_mark htie]
        congr 1
        unfold clockCount
        apply Finset.sum_congr rfl
        intro j _
        have hxe : t<x+eta := ht.2.trans_le (min_le_right _ _)
        have hjh : u j≤t ↔ u j≤u i := by
          by_cases hj : j=i
          · subst j; dsimp [x] at *; simp [ht.1.le]
          rcases hn0 j hj with h|h
          · simp [show u j≤t by linarith [ht.1], show u j≤u i by dsimp [x] at h; linarith]
          · simp [show ¬u j≤t by linarith [ht.2], show ¬u j≤u i by dsimp [x] at h; linarith]
        simp [hjh]
      · have hxη : L<x+eta := by linarith [ht.1,ht.2]
        have hpost : clockCount u x=2*k := by
          unfold clockCount
          calc _ = ∑ _j : Fin (2*k), (1:ℕ) := by
                 apply Finset.sum_congr rfl
                 intro j _
                 have h : u j≤x := by
                   by_cases hj : j=i
                   · subst j; rfl
                   rcases hn0 j hj with h|h
                   · linarith
                   · linarith [(hu j).2]
                 simp [h]
               _ = _ := by simp
        have hNone : clockCount u t=0 := by
          unfold clockCount
          apply Finset.sum_eq_zero
          intro j _
          have h : t<u j := by
            by_cases hj : j=i
            · subst j; dsimp [x] at *; linarith [ht.2]
            linarith [hnm j hj,ht.2]
          simp [not_le.mpr h]
        rw [hNone,← count_at_mark htie,hpost]
        omega
    rw [hc]

theorem preArc_subset {L eta x : ℝ} (heL : eta<L) (hx : x ∈ Icc 0 L) :
    preArc L eta x ⊆ Icc 0 L := by
  intro y hy
  change y ∈ Ioo (max 0 (x-eta)) x ∨ y ∈ Ioo (L+x-eta) L at hy
  rcases hy with hy|hy
  · exact ⟨(le_max_left _ _).trans hy.1.le,hy.2.le.trans hx.2⟩
  · exact ⟨by linarith [hy.1,hx.1],hy.2.le⟩

theorem postArc_subset {L eta x : ℝ} (heL : eta<L) (hx : x ∈ Icc 0 L) :
    postArc L eta x ⊆ Icc 0 L := by
  intro y hy
  change y ∈ Ioo x (min L (x+eta)) ∨ y ∈ Ioo 0 (x+eta-L) at hy
  rcases hy with hy|hy
  · exact ⟨hx.1.trans hy.1.le,hy.2.le.trans (min_le_left _ _)⟩
  · exact ⟨hy.1.le,by linarith [hy.2,hx.2]⟩

theorem preArc_mass {L eta x : ℝ} (he : 0<eta) (heL : eta<L) (hx : x ∈ Icc 0 L) :
    volume (preArc L eta x) = ENNReal.ofReal eta := by
  unfold preArc
  have hd : Disjoint (Ioo (max 0 (x-eta)) x) (Ioo (L+x-eta) L) := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    linarith [hy.2,hz.1]
  rw [measure_union hd measurableSet_Ioo,Real.volume_Ioo,Real.volume_Ioo]
  rcases le_or_gt 0 (x-eta) with h|h
  · rw [max_eq_right h,show x-(x-eta)=eta by ring,show L-(L+x-eta)=eta-x by ring,
      ENNReal.ofReal_eq_zero.mpr (show eta-x≤0 by linarith),add_zero]
  · rw [max_eq_left h.le,sub_zero,show L-(L+x-eta)=eta-x by ring,
      ← ENNReal.ofReal_add hx.1 (by linarith),show x+(eta-x)=eta by ring]

theorem postArc_mass {L eta x : ℝ} (he : 0<eta) (heL : eta<L) (hx : x ∈ Icc 0 L) :
    volume (postArc L eta x) = ENNReal.ofReal eta := by
  unfold postArc
  have hd : Disjoint (Ioo x (min L (x+eta))) (Ioo 0 (x+eta-L)) := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    linarith [hy.1,hz.2]
  rw [measure_union hd measurableSet_Ioo,Real.volume_Ioo,Real.volume_Ioo,sub_zero]
  rcases le_or_gt (x+eta) L with h|h
  · rw [min_eq_right h,show x+eta-x=eta by ring,
      ENNReal.ofReal_eq_zero.mpr (show x+eta-L≤0 by linarith),add_zero]
  · rw [min_eq_left h.le,← ENNReal.ofReal_add (by linarith [hx.2]) (by linarith),
      show L-x+(x+eta-L)=eta by ring]

/-- A sign that holds on an arc of length η before deletion has at
    least η−|B| of its physical duration after deletion. -/
theorem occ_after_deleting {L eta : ℝ} {T B : Set ℝ} (hT : MeasurableSet T)
    (hB : MeasurableSet B) (hBI : B⊆Icc 0 L) (hTI : T⊆Icc 0 L) (hv : volume T=ENNReal.ofReal eta)
    (he : 0≤eta) (ω : Paper3.Loop) (s : Bool) (hsgn : ∀ t ∈ T, Paper3.value ω t=s) :
    eta-volume.real B ≤ occ (Icc 0 L \ B) s ω := by
  let C := Icc (0:ℝ) L \ B
  let D := {t : ℝ | Paper3.value ω t=s}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun
      (Paper3.measurable_value.comp (f := fun t : ℝ => (ω, t)) (measurable_const.prodMk measurable_id :
        Measurable (fun t : ℝ => (ω,t)))) measurable_const
  have hocc : occ C s ω = volume.real (C∩D) := by
    unfold occ
    have heq : (fun t => if Paper3.value ω t=s then (1:ℝ) else 0) =
        D.indicator (fun _ => (1:ℝ)) := by funext t; simp [D,Set.indicator]
    rw [heq,setIntegral_indicator hD,integral_const,smul_eq_mul,mul_one]
    simp [Measure.real]
  have hsub : T \ B ⊆ C∩D := fun t ht => ⟨⟨hTI ht.1,ht.2⟩,hsgn t ht.1⟩
  have hfin : volume (C∩D) ≠ ∞ := ne_of_lt
    ((measure_mono (fun _ h => h.1.1 : C∩D ⊆ Icc 0 L)).trans_lt measure_Icc_lt_top)
  have hTf : volume T ≠ ∞ := by rw [hv]; exact ENNReal.ofReal_ne_top
  have measT : volume.real T = eta := by simp [Measure.real,hv,ENNReal.toReal_ofReal he]
  change _ ≤ occ C s ω
  rw [hocc]
  refine le_trans ?_ (measureReal_mono hsub hfin)
  have hTB : volume.real (T∩B) ≤ volume.real B :=
    measureReal_mono inter_subset_right (ne_of_lt ((measure_mono hBI).trans_lt measure_Icc_lt_top))
  have hd : T \ (T∩B) = T \ B := by ext t; simp
  have hdiff := measureReal_sdiff (μ:=volume) (s₁:=T) (s₂:=T∩B)
    inter_subset_left (hT.inter hB) hTf
  rw [hd,measT] at hdiff
  linarith

theorem isolated_fold_ge {L eta : ℝ} (he : 0<eta) (heL : eta<L)
    {B : Set ℝ} (hB : MeasurableSet B) (hBL : B ⊆ Icc 0 L)
    (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) (hu : ∀ j, u j ∈ Icc 0 L) :
    Paper3.encode k b u ∈ hasMark B →
    Paper3.encode k b u ∉ closeMarked L eta B →
      eta-volume.real B ≤ occFold (Icc 0 L \ B) (Paper3.encode k b u) := by
  intro hmark hn
  have hm : u ∈ ⋃ i : Fin (2*k), (Function.eval i) ⁻¹' B := by
    rw [← encode_hasMark B k b]; exact hmark
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hm
  have hn' (j : Fin (2*k)) (hji : j≠i) : (u i,u j) ∉ circBand L eta := by
    intro hj
    have hb : u ∈ ⋃ a : Labels (2*k), (fun u : Fin (2*k) → ℝ => (u a.1,u a.2.val)) ⁻¹' pairNear L eta B :=
      Set.mem_iUnion.mpr ⟨⟨i,⟨j,hji⟩⟩,⟨⟨hi,trivial⟩,hj⟩⟩
    rw [← encode_closeMarked L eta B k b] at hb
    exact hn hb
  obtain ⟨v,hpre,hpost⟩ := isolated_arc_signs he heL k b u hu i hn'
  have hp := occ_after_deleting (measurableSet_Ioo.union measurableSet_Ioo) hB hBL
    (preArc_subset heL (hu i)) (preArc_mass he heL (hu i)) he.le _ _ hpre
  have hq := occ_after_deleting (measurableSet_Ioo.union measurableSet_Ioo) hB hBL
    (postArc_subset heL (hu i)) (postArc_mass he heL (hu i)) he.le _ _ hpost
  cases v
  · exact le_min hp hq
  · exact le_min hq hp

theorem isolated_fold_ae {L Γ eta : ℝ} (he : 0<eta) (heL : eta<L)
    {B : Set ℝ} (hB : MeasurableSet B) (hBL : B⊆Icc 0 L) :
    ∀ᵐ ω ∂Paper3.bare L Γ, ω ∈ hasMark B → ω ∉ closeMarked L eta B →
      eta-volume.real B ≤ occFold (Icc 0 L \ B) ω := by
  have hm : MeasurableSet {ω | ω ∈ hasMark B → ω ∉ closeMarked L eta B →
      eta-volume.real B ≤ occFold (Icc 0 L \ B) ω} := by
    simp only [imp_iff_not_or, not_not]
    exact (hasMark_meas hB).compl.union ((closeMarked_meas hB).union
      (measurableSet_le measurable_const ((occ_meas _ _).min (occ_meas _ _))))
  unfold Paper3.bare
  apply Measure.ae_sum_iff.mpr
  intro k
  apply Measure.ae_smul_measure
  apply ae_add_measure_iff.mpr
  have ha (b : Bool) : ∀ᵐ ω ∂(Paper3.cube L k).map (Paper3.encode k b),
      ω ∈ hasMark B → ω ∉ closeMarked L eta B →
      eta-volume.real B ≤ occFold (Icc 0 L \ B) ω := by
    apply (ae_map_iff (Paper3.encode_meas k b).aemeasurable hm).mpr
    have hU (j : Fin (2*k)) : ∀ᵐ u ∂Paper3.cube L k, u j ∈ Icc (0:ℝ) L :=
      (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin (2*k) => volume.restrict (Icc (0:ℝ) L))
        (i:=j)).eventually (ae_restrict_mem measurableSet_Icc)
    have hU' := ae_all_iff.mpr hU
    filter_upwards [hU'] with u hu
    exact isolated_fold_ge he heL hB hBL k b u hu
  exact ⟨ha false,ha true⟩

end Paper3.UnfrozenUpper
