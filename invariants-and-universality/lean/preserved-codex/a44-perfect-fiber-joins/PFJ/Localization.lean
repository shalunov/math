import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Independent-copy localization

Section 2 of "Perfect families and finite joins in degree fibers", cyclic route.
Instead of normalizing the two laws on a finite cylinder, use the original
coupling everywhere except the finitely many observed coordinates. Repeat the
first left value there. Both pair marginals are unchanged, and one of only
countably many finite modifications has been made to the second left stream.
The first left output is still atomless on the bad values relative to *each
fixed modification* of the independent stream.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff

namespace PFJ.Localization

section Density

variable {ι Ω : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure (∀ i, X i)} [IsFiniteMeasure μ]

/-- Approximate a measurable event by a finite cylinder. If for each finite set
of coordinates we can exhibit a copy agreeing on those coordinates on which
the event never occurs simultaneously (a.s.), its probability is zero. -/
theorem null_of_local_copies {F : Ω → ∀ i, X i} (hF : MeasurePreserving F P μ)
    {H : Set (∀ i, X i)} (hH : MeasurableSet H)
    (copies : ∀ I : Finset ι, ∃ G : Ω → ∀ i, X i, MeasurePreserving G P μ ∧
      (∀ ω i, i ∈ I → F ω i = G ω i) ∧ P (F ⁻¹' H ∩ G ⁻¹' H) = 0) :
    μ H = 0 := by
  by_contra hp
  have hcover : ∃ D : Set (Set (∀ i, X i)), D.Countable ∧
      D ⊆ measurableCylinders X ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
      (univ_mem_measurableCylinders X), by simp⟩
  obtain ⟨C, hc, hsmall⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hH
    (ENNReal.half_pos hp)
  have hmC := MeasurableSet.of_mem_measurableCylinders hc
  obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders C).mp hc
  obtain ⟨G, hG, hagree, hnull⟩ := copies I
  have heq (ω : Ω) : F ω ∈ cylinder I S ↔ G ω ∈ cylinder I S := by
    have h : I.restrict (F ω) = I.restrict (G ω) := funext fun i ↦ hagree ω i i.2
    change I.restrict (F ω) ∈ S ↔ I.restrict (G ω) ∈ S
    rw [h]
  have hsub : F ⁻¹' H ⊆ (F ⁻¹' H ∩ G ⁻¹' H) ∪
      (F ⁻¹' (cylinder I S ∆ H) ∪ G ⁻¹' (cylinder I S ∆ H)) := by
    intro ω hω
    change F ω ∈ H at hω
    by_cases hGω : G ω ∈ H
    · exact Or.inl ⟨hω, hGω⟩
    right
    by_cases hCω : F ω ∈ cylinder I S
    · exact Or.inr (show G ω ∈ cylinder I S ∆ H from Or.inl ⟨(heq ω).mp hCω, hGω⟩)
    · exact Or.inl (show F ω ∈ cylinder I S ∆ H from Or.inr ⟨hω, hCω⟩)
  have hm := hmC.symmDiff hH
  apply (lt_irrefl (μ H))
  calc
    μ H = P (F ⁻¹' H) := (hF.measure_preimage hH.nullMeasurableSet).symm
    _ ≤ _ := measure_mono hsub
    _ ≤ P (F ⁻¹' H ∩ G ⁻¹' H) +
        P (F ⁻¹' (cylinder I S ∆ H) ∪ G ⁻¹' (cylinder I S ∆ H)) :=
      measure_union_le _ _
    _ ≤ P (F ⁻¹' (cylinder I S ∆ H)) + P (G ⁻¹' (cylinder I S ∆ H)) := by
      rw [hnull, zero_add]
      exact measure_union_le _ _
    _ = μ (cylinder I S ∆ H) + μ (cylinder I S ∆ H) := by
      rw [hF.measure_preimage hm.nullMeasurableSet, hG.measure_preimage hm.nullMeasurableSet]
    _ < μ H / 2 + μ H / 2 := ENNReal.add_lt_add hsmall hsmall
    _ = μ H := ENNReal.add_halves _

end Density

section Atomless

variable {Ω A B O : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace O] [MeasurableEq O]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- A left output whose distribution has no atom on the bad set cannot
equal an independent output on that set. The law outside it may have atoms. -/
theorem independent_bad_null {X : Ω → A} {Y : Ω → B} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y P)
    {U : A → O} {V : B → O} (hU : Measurable U) (hV : Measurable V)
    {bad : Set O} (hb : MeasurableSet bad)
    (hatom : ∀ w ∈ bad, P {ω | U (X ω) = w} = 0) :
    P {ω | U (X ω) = V (Y ω) ∧ U (X ω) ∈ bad} = 0 := by
  let E : Set (B × A) := {p | U p.2 = V p.1 ∧ U p.2 ∈ bad}
  have hmE : MeasurableSet E :=
    (measurableSet_eq_fun (hU.comp measurable_snd) (hV.comp measurable_fst)).inter
      ((hU.comp measurable_snd) hb)
  change P ((fun ω ↦ (Y ω, X ω)) ⁻¹' E) = 0
  rw [← Measure.map_apply (hY.prodMk hX) hmE,
    hXY.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable]
  apply (Measure.measure_prod_null hmE).mpr
  apply Eventually.of_forall
  intro y
  change P.map X (Prod.mk y ⁻¹' E) = 0
  have hsec : MeasurableSet (Prod.mk y ⁻¹' E) := (measurable_const.prodMk measurable_id) hmE
  rw [Measure.map_apply hX hsec]
  by_cases hy : V y ∈ bad
  · exact measure_mono_null (fun _ h ↦ h.1) (hatom _ hy)
  · refine measure_mono_null (t := ∅) ?_ (measure_empty (μ := P))
    intro ω hw
    change U (X ω) = V y ∧ U (X ω) ∈ bad at hw
    exact False.elim (hy (hw.1 ▸ hw.2))

end Atomless

section Patch

variable {ι Ω O : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
  [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableEq O]
  {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι]

/-- Replace the part of a stream seen on a finite set by prescribed values. -/
def patch (I : Finset ι) (p : (i : I) → A i) (x : ∀ i, A i) (i : ι) : A i :=
  if h : i ∈ I then p ⟨i, h⟩ else x i

lemma measurable_patch (I : Finset ι) (p : (i : I) → A i) :
    Measurable (patch I p) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i ∈ I
  · simp only [patch, dite_eq_left hi]
    exact measurable_const
  · simp only [patch, dite_eq_right hi]
    exact measurable_pi_apply i

/-- Matching finitely many coordinates of the second stream to the first
does not allow the two outputs to coincide with positive probability on
the bad set. Countability of each coordinate alphabet is essential here. -/
theorem patched_bad_null [∀ i, Countable (A i)]
    {X Y : Ω → ∀ i, A i} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) {U : (∀ i, A i) → O} (hU : Measurable U)
    {bad : Set O} (hb : MeasurableSet bad)
    (hatom : ∀ w ∈ bad, P {ω | U (X ω) = w} = 0) (I : Finset ι) :
    P {ω | U (X ω) = U (patch I (I.restrict (X ω)) (Y ω)) ∧ U (X ω) ∈ bad} = 0 := by
  let E (p : (i : I) → A i) := {ω | U (X ω) = U (patch I p (Y ω)) ∧ U (X ω) ∈ bad}
  have hn : P (⋃ p, E p) = 0 := measure_iUnion_null fun p ↦
    independent_bad_null hX hY hXY hU (hU.comp (measurable_patch I p)) hb hatom
  exact measure_mono_null (fun ω h ↦ mem_iUnion.mpr ⟨I.restrict (X ω), h⟩) hn

end Patch

section Tensor

/-- Two independent variables as a jointly independent Boolean family. -/
lemma bool_indep {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : Bool → Ω → A}
    (h : IndepFun (L false) (L true) P) :
    iIndepFun L P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have hc : S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = {false, true} := by
    by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
    · right; right; right; ext b; cases b <;> simp [ht, hf]
    · right; left; ext b; cases b <;> simp [ht, hf]
    · right; right; left; ext b; cases b <;> simp [ht, hf]
    · left; ext b; cases b <;> simp [ht, hf]
  rcases hc with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · have hh : (⋂ i, L i ⁻¹' sets i) = L false ⁻¹' sets false ∩ L true ⁻¹' sets true := by
      ext x; simp [Bool.forall_bool]
    simpa [hh] using h.measure_inter_preimage_eq_mul _ _ (hs false (by simp)) (hs true (by simp))

variable {ι : Type*} {A Ω : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (Ω i)] {κ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (κ i)]

/-- Two streams independently sampled within each block are independent
under the product law, even though both may depend on another stream. -/
lemma independent_streams {L : ∀ i, Bool → Ω i → A i}
    (hL : ∀ i b, Measurable (L i b))
    (hi : ∀ i, IndepFun (L i false) (L i true) (κ i)) :
    IndepFun (fun ω i ↦ L i false (ω i)) (fun ω i ↦ L i true (ω i))
      (Measure.infinitePi κ) := by
  let X (i : ι) (b : Bool) (ω : ∀ i, Ω i) := L i b (ω i)
  have hm (i : ι) (b : Bool) : Measurable (X i b) :=
    (hL i b).comp (measurable_pi_apply i)
  have h1 : iIndepFun (fun i ω b ↦ X i b ω) (Measure.infinitePi κ) :=
    iIndepFun_infinitePi (P := κ) (X := fun i u b ↦ L i b u)
      (fun i ↦ measurable_pi_iff.mpr (hL i))
  have h2 (i : ι) : iIndepFun (X i) (Measure.infinitePi κ) := by
    apply bool_indep
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have he := measurePreserving_eval_infinitePi κ i
    have hS := hL i false hs
    have hT := hL i true ht
    change Measure.infinitePi κ ((Function.eval i) ⁻¹' (L i false ⁻¹' s ∩ L i true ⁻¹' t)) =
        Measure.infinitePi κ ((Function.eval i) ⁻¹' (L i false ⁻¹' s)) *
          Measure.infinitePi κ ((Function.eval i) ⁻¹' (L i true ⁻¹' t))
    rw [he.measure_preimage (hS.inter hT).nullMeasurableSet,
      he.measure_preimage hS.nullMeasurableSet, he.measure_preimage hT.nullMeasurableSet]
    exact (hi i).measure_inter_preimage_eq_mul s t hs ht
  have hall := iIndepFun_uncurry' (X := X) hm h1 h2
  let S (b : Bool) : Set (ι × Bool) := {p | p.2 = b}
  have hd : Disjoint (S false) (S true) :=
    disjoint_left.mpr fun _ h₀ h₁ ↦ Bool.false_ne_true (Eq.trans (Eq.symm h₀) h₁)
  have hind := hall.indepFun_set (S false) (S true) hd (fun p ↦ hm p.1 p.2)
  have hre (b : Bool) : Measurable
      (fun (x : (p : S b) → A p.val.1) (i : ι) ↦ x ⟨(i, b), rfl⟩) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (X := fun p : S b ↦ A p.val.1) ⟨(i, b), rfl⟩
  exact hind.comp (hre false) (hre true)

end Tensor

section Localize

variable {ι O : Type*} {Ω A B : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] [MeasurableSpace O] [MeasurableEq O]
    {κ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (κ i)]
    {μ : ∀ i, Measure (A i × B i)} [∀ i, IsProbabilityMeasure (μ i)]
    {L : ∀ i, Bool → Ω i → A i} {R : ∀ i, Ω i → B i}

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Choosing either copy in each block, independently of the sample, preserves
the joint distribution of the observed pair stream. -/
lemma pair_stream_law
    (hpair : ∀ i b, MeasurePreserving (fun u ↦ (L i b u, R i u)) (κ i) (μ i))
    (which : ι → Bool) :
    MeasurePreserving (fun ω i ↦ (L i (which i) (ω i), R i (ω i)))
      (Measure.infinitePi κ) (Measure.infinitePi μ) where
  measurable := measurable_pi_iff.mpr fun i ↦
    (hpair i (which i)).measurable.comp (measurable_pi_apply i)
  map_eq := by
    rw [Measure.infinitePi_map_pi κ (f := fun i u ↦ (L i (which i) u, R i u))
      (fun i ↦ (hpair i (which i)).measurable)]
    exact congrArg Measure.infinitePi (funext fun i ↦ (hpair i (which i)).map_eq)

/-- The independent-copy case of the localization lemma, at the level of
one pair of measurable outputs. Encode divergence by a value outside the bad set.
The atomlessness hypothesis concerns only the *unconditional* first marginal.
Neither the second output nor the coupling has any effectiveness hypothesis. -/
theorem localization_independent_copy [∀ i, Countable (A i)]
    (hpair : ∀ i b, MeasurePreserving (fun u ↦ (L i b u, R i u)) (κ i) (μ i))
    (hi : ∀ i, IndepFun (L i false) (L i true) (κ i))
    {U : (∀ i, A i) → O} {V : (∀ i, B i) → O}
    (hU : Measurable U) (hV : Measurable V)
    {bad : Set O} (hb : MeasurableSet bad)
    (hatom : ∀ w ∈ bad, Measure.infinitePi μ {x | U (fun i ↦ (x i).1) = w} = 0) :
    Measure.infinitePi μ
      {x | U (fun i ↦ (x i).1) = V (fun i ↦ (x i).2) ∧ U (fun i ↦ (x i).1) ∈ bad} = 0 := by
  classical
  let H : Set (∀ i, A i × B i) :=
    {x | U (fun i ↦ (x i).1) = V (fun i ↦ (x i).2) ∧ U (fun i ↦ (x i).1) ∈ bad}
  let J (which : ι → Bool) (ω : ∀ i, Ω i) (i : ι) := (L i (which i) (ω i), R i (ω i))
  let D (b : Bool) (ω : ∀ i, Ω i) (i : ι) := L i b (ω i)
  have hmU : Measurable (fun (x : ∀ i, A i × B i) ↦ U (fun i ↦ (x i).1)) := by fun_prop
  have hmV : Measurable (fun (x : ∀ i, A i × B i) ↦ V (fun i ↦ (x i).2)) := by fun_prop
  have hmH : MeasurableSet H := (measurableSet_eq_fun hmU hmV).inter (hmU hb)
  have hJ (which : ι → Bool) :
      MeasurePreserving (J which) (Measure.infinitePi κ) (Measure.infinitePi μ) :=
    pair_stream_law hpair which
  have hL (i : ι) (b : Bool) : Measurable (L i b) := (hpair i b).measurable.fst
  have hD (b : Bool) : Measurable (D b) :=
    measurable_pi_iff.mpr fun i ↦ (hL i b).comp (measurable_pi_apply i)
  have hatom' (w : O) (hw : w ∈ bad) :
      Measure.infinitePi κ {ω | U (D false ω) = w} = 0 := by
    have hm : MeasurableSet {x : ∀ i, A i × B i | U (fun i ↦ (x i).1) = w} :=
      measurableSet_eq_fun hmU measurable_const
    exact ((hJ fun _ ↦ false).measure_preimage hm.nullMeasurableSet).trans (hatom w hw)
  apply null_of_local_copies (hJ fun _ ↦ false) hmH
  intro I
  let which (i : ι) := if i ∈ I then false else true
  refine ⟨J which, hJ which, ?_, ?_⟩
  · intro ω i hi'
    simp [J, which, hi']
  · refine measure_mono_null ?_ (patched_bad_null (hD false) (hD true)
      (independent_streams hL hi) hU hb hatom' I)
    intro ω hω
    have hpatch : patch I (I.restrict (D false ω)) (D true ω) =
        fun i ↦ (J which ω i).1 := by
      ext i
      by_cases hi' : i ∈ I <;> simp [patch, J, D, which, hi']
    change U (D false ω) = U (patch I (I.restrict (D false ω)) (D true ω)) ∧
      U (D false ω) ∈ bad
    rw [hpatch]
    exact ⟨hω.1.1.trans hω.2.1.symm, hω.1.2⟩

/-- Almost surely the conclusion holds simultaneously for all pairs of
output functions in two given countable collections. -/
theorem ae_localization [∀ i, Countable (A i)] {I J : Type*} [Countable I] [Countable J]
    (hpair : ∀ i b, MeasurePreserving (fun u ↦ (L i b u, R i u)) (κ i) (μ i))
    (hi : ∀ i, IndepFun (L i false) (L i true) (κ i))
    {U : I → (∀ i, A i) → O} {V : J → (∀ i, B i) → O}
    (hU : ∀ i, Measurable (U i)) (hV : ∀ j, Measurable (V j))
    {bad : Set O} (hb : MeasurableSet bad)
    (hatom : ∀ i w, w ∈ bad → Measure.infinitePi μ {x | U i (fun l ↦ (x l).1) = w} = 0) :
    ∀ᵐ x ∂Measure.infinitePi μ, ∀ i j,
      U i (fun l ↦ (x l).1) = V j (fun l ↦ (x l).2) → U i (fun l ↦ (x l).1) ∉ bad := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  rw [ae_iff]
  simp only [not_forall, not_not, exists_prop]
  exact localization_independent_copy hpair hi (hU i) (hV j) hb (hatom i)

end Localize

end PFJ.Localization
