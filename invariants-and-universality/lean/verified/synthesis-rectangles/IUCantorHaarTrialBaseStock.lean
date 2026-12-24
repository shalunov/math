import IUCantorHaarAnchorStocks

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

theorem simultaneous_finite_measure_tests {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ] (bad : ℕ→I→Set X) (good : ℕ→Set X)
    (hg : ∀ n, ∀ᵐ x ∂μ, x∈good n)
    (hb : ∀ i, Tendsto (fun n=>μ.real (bad n i)) atTop (𝓝 0)) (q : ℕ) :
    ∃ n≥q, ∃ x∈good n, ∀ i,x∉bad n i := by
  let r : ℝ := 1 / (Fintype.card I+1)
  have hr : 0<r := by dsimp [r]; positivity
  have hAll : ∀ᶠ n : ℕ in atTop,∀ i, μ.real (bad n i)<r := by
    have h := (Finset.univ : Finset I).eventually_all.mpr fun i _ =>
      (tendsto_order.mp (hb i)).2 r hr
    exact h.mono fun _ h i=>h i (Finset.mem_univ i)
  obtain ⟨n,hn,hTests⟩ := ((eventually_ge_atTop q).and hAll).exists
  refine ⟨n,hn,?_⟩
  by_contra h
  have hSub : good n⊆⋃ i,bad n i := by
    intro x hx
    by_contra hn
    exact h ⟨x,hx,fun i hxB=>hn (mem_iUnion.mpr ⟨i,hxB⟩)⟩
  have hBound : μ.real (⋃ i,bad n i) < 1 := by
    refine (measureReal_iUnion_fintype_le _).trans_lt ?_
    calc
      (∑ i,μ.real (bad n i)) ≤ ∑ _ : I,r := Finset.sum_le_sum fun i _=>(hTests i).le
      _ = (Fintype.card I : ℝ) * r := by simp
      _ < 1 := by
        dsimp [r]
        rw [mul_one_div]
        exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hgOne : μ (good n)=1 :=
    (measure_congr ((hg n).mono fun _ hx=>propext (iff_true_intro hx))).trans measure_univ
  have hMono := measureReal_mono (μ:=μ) hSub
  rw [measureReal_def,hgOne,ENNReal.toReal_one] at hMono
  exact (not_lt_of_ge hMono) hBound

theorem mapped_bad_tendsto {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : ℕ→Measure Y) [∀ n, IsProbabilityMeasure (ν n)]
    {f : ℕ→X→Y} (hf : ∀ n,MeasurePreserving (f n) μ (ν n))
    {E : Set Y} (mE : MeasurableSet E)
    (hE : Tendsto (fun n=>(ν n).real E) atTop (𝓝 1)) :
    Tendsto (fun n=>μ.real {x | f n x∉E}) atTop (𝓝 0) := by
  have he (n : ℕ) : μ.real {x | f n x∉E}=1-(ν n).real E := by
    change μ.real (f n ⁻¹' Eᶜ)=_
    rw [measureReal_def,(hf n).measure_preimage mE.compl.nullMeasurableSet,←measureReal_def,
      measureReal_compl mE,probReal_univ]
  simpa only [he,sub_self] using (tendsto_const_nhds (x:=(1 : ℝ))).sub hE

theorem bounded_integral_bad_tendsto {Y : Type*} [MeasurableSpace Y]
    (ν : ℕ→Measure Y) [∀ n, IsProbabilityMeasure (ν n)]
    {f : Y→ℝ} (mf : Measurable f) (hf : ∀ y,f y∈Icc 0 1)
    (hT : Tendsto (fun n=>∫ y,f y ∂ν n) atTop (𝓝 0)) {d : ℝ} (hd : d>0) :
    Tendsto (fun n=>(ν n).real {y | d<f y}) atTop (𝓝 0) := by
  have hint (n : ℕ) : Integrable f (ν n) :=
    (integrable_const (μ:=ν n) (1 : ℝ)).mono' mf.aestronglyMeasurable
      (Eventually.of_forall fun y=>by simpa [Real.norm_eq_abs,abs_of_nonneg (hf y).1] using (hf y).2)
  have hMarkov (n : ℕ) : (ν n).real {y | d<f y} ≤ (∫ y,f y ∂ν n) / d := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    have hsub : {y | d<f y}⊆{y | d≤f y} := by
      intro y hy
      change d≤f y
      exact le_of_lt (show d<f y from hy)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=ν n) hsub) hd.le).trans
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun y=>(hf y).1) (hint n) d)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using hT.div_const d)
    (fun _=>ENNReal.toReal_nonneg) hMarkov

abbrev AnchorSlot (S : Finset Cantor) := (↑S : Type) ⊕ ((↑S : Type) × Fin 4)

def anchorSlotParent {S : Finset Cantor} : AnchorSlot S → (↑S : Type)
  | .inl a => a
  | .inr u => u.1

def anchorSlotPoint {S : Finset Cantor} (L : ℕ) (ω : ParentOddTapes (↑S : Type)) :
    AnchorSlot S → Cantor
  | .inl a => a.val
  | .inr u => freshCantorChild L Subtype.val u ω

theorem anchorSlot_in_cylinder {S : Finset Cantor} (L : ℕ)
    (ω : ParentOddTapes (↑S : Type)) (u : AnchorSlot S) :
    anchorSlotPoint L ω u∈PiNat.cylinder (anchorSlotParent u).val L := by
  rcases u with a|u
  · exact PiNat.self_mem_cylinder _ _
  · exact freshCantorChild_mem L Subtype.val u ω

theorem anchorSlot_eq_freshFinset {S : Finset Cantor} (L : ℕ) (ω : ParentOddTapes (↑S : Type))
    (x : Cantor) : x∈S∪freshFinset S L ω ↔ ∃ u : AnchorSlot S, anchorSlotPoint L ω u=x := by
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ⟨Sum.inl ⟨x,h⟩,rfl⟩
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨Sum.inr u,rfl⟩
  · rintro ⟨u,rfl⟩
    rcases u with a|u
    · exact Finset.mem_union_left _ a.property
    · exact Finset.mem_union_right _ (freshFinset_hasChild S L ω u)

theorem anchorSlot_injective_ae (S : Finset Cantor) (L : ℕ) :
    ∀ᵐ ω ∂parentOddTapeLaw (↑S : Type), Injective (anchorSlotPoint L ω) := by
  have h (u v : AnchorSlot S) :
      ∀ᵐ ω ∂parentOddTapeLaw (↑S : Type), u≠v → anchorSlotPoint L ω u≠anchorSlotPoint L ω v := by
    by_cases huv : u=v
    · exact Eventually.of_forall fun _ h=>(h huv).elim
    rcases u with a|u <;> rcases v with b|v
    · exact Eventually.of_forall fun _ _ e=>huv (congrArg Sum.inl (Subtype.ext e))
    · exact ((freshCantorChild_preserving L Subtype.val v).quasiMeasurePreserving.ae
        (Measure.ae_ne (haarCylinderProbability L v.1.val) a.val)).mono fun _ h _=>Ne.symm h
    · exact ((freshCantorChild_preserving L Subtype.val u).quasiMeasurePreserving.ae
        (Measure.ae_ne (haarCylinderProbability L u.1.val) b.val)).mono fun _ h _=>h
    · have hv := freshCantorPair_preserving L (Subtype.val : (↑S : Type)→Cantor)
          (u:=u) (v:=v) (fun h=>huv (congrArg Sum.inr h))
      have am : ∀ᵐ p ∂(haarCylinderProbability L u.1.val).prod (haarCylinderProbability L v.1.val),
          p.1 ≠ p.2 :=
        (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
          (Eventually.of_forall fun a=>(Measure.ae_ne (haarCylinderProbability L v.1.val) a).mono
            fun _ h=>Ne.symm h)
      exact (hv.quasiMeasurePreserving.ae am).mono fun _ h _=>h
  exact ((eventually_countable_forall.mpr fun u=>eventually_countable_forall.mpr (h u))).mono
    fun ω h u v he=>Classical.byContradiction fun hn=>h u v hn he

theorem anchorSlot_goodPair_ae {F : ℕ→Set (Cantor×Cantor)} (mF : ∀ m, MeasurableSet (F m))
    (sF : ∀ m, SwapInvariant (F m)) (hF : ∀ᵐ p ∂fairHaar.prod fairHaar,p∈⋃ m,F m)
    (S : Finset Cantor) (gS : ∀ a∈S,GoodHaarAnchor F a)
    (hS : ∀ a∈S,∀ b∈S,a≠b → (a,b)∈goodPairBank F) (L : ℕ) :
    ∀ᵐ ω ∂parentOddTapeLaw (↑S : Type),
      (∀ u : AnchorSlot S, GoodHaarAnchor F (anchorSlotPoint L ω u)) ∧
      (∀ u v : AnchorSlot S, u≠v → (anchorSlotPoint L ω u,anchorSlotPoint L ω v)∈goodPairBank F) := by
  have hG (u : AnchorSlot S) : ∀ᵐ ω ∂parentOddTapeLaw (↑S : Type),
      GoodHaarAnchor F (anchorSlotPoint L ω u) := by
    rcases u with a|u
    · exact Eventually.of_forall fun _=>gS a.val a.property
    · have h := (haar_goodAnchor_ae F mF sF hF).filter_mono (haarCylinderProbability_ac L u.1.val).ae_le
      exact (freshCantorChild_preserving L Subtype.val u).quasiMeasurePreserving.ae h
  have hP (u v : AnchorSlot S) :
      ∀ᵐ ω ∂parentOddTapeLaw (↑S : Type),
        u≠v → (anchorSlotPoint L ω u,anchorSlotPoint L ω v)∈goodPairBank F := by
    by_cases huv : u=v
    · exact Eventually.of_forall fun _ hn=>(hn huv).elim
    rcases u with a|u <;> rcases v with b|v
    · exact Eventually.of_forall fun _ _ => hS a.val a.property b.val b.property
        (fun e=>huv (congrArg Sum.inl (Subtype.ext e)))
    · have hv := (gS a.val a.property).1.filter_mono (haarCylinderProbability_ac L v.1.val).ae_le
      exact ((freshCantorChild_preserving L Subtype.val v).quasiMeasurePreserving.ae hv).mono fun _ h _=>h
    · have hu := (gS b.val b.property).1.filter_mono (haarCylinderProbability_ac L u.1.val).ae_le
      exact ((freshCantorChild_preserving L Subtype.val u).quasiMeasurePreserving.ae hu).mono
        fun _ h _=>(goodPairBank_swap F mF sF _).mp h
    · have h := (goodPairBank_ae F mF sF hF).filter_mono (haarCylinderProductProbability_ac L u.1.val v.1.val).ae_le
      have hp := freshCantorPair_preserving L (Subtype.val : (↑S : Type)→Cantor)
        (u:=u) (v:=v) (fun e=>huv (congrArg Sum.inr e))
      exact (hp.quasiMeasurePreserving.ae h).mono fun _ hp _=>hp
  exact (eventually_countable_forall.mpr hG).and
    (eventually_countable_forall.mpr fun u=>eventually_countable_forall.mpr (hP u))

#print axioms simultaneous_finite_measure_tests
#print axioms anchorSlot_injective_ae
#print axioms anchorSlot_goodPair_ae

end
end InvariantsUniversality.Chapter4.Eggleston
