import IU481PotentialInterface

open Set Filter TopologicalSpace
open InvariantsUniversality.PrimeExtension

namespace InvariantsUniversality.Chapter4.HighSources

private theorem residual_continuity {G Z : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {f : G → Z} (hf : Measurable f) :
    ∃ D ∈ residual G, ContinuousOn f D := by
  choose V hV he using fun B : countableBasis Z =>
    (hf (isOpen_of_mem_countableBasis B.2).measurableSet).residualEq_isOpen
  let D := {x : G | ∀ B : countableBasis Z, f x ∈ B.1 ↔ x ∈ V B}
  have hD : D ∈ residual G :=
    eventually_countable_forall.mpr fun B => eventuallyEqSet_iff.mp (he B)
  refine ⟨D, hD, (isBasis_countableBasis Z).continuousOn_iff.mpr ?_⟩
  intro B hB
  refine ⟨V ⟨B,hB⟩, hV _, ?_⟩
  ext x
  exact ⟨fun h => ⟨(h.2 ⟨B,hB⟩).mp h.1, h.2⟩, fun h => ⟨(h.2 ⟨B,hB⟩).mpr h.1, h.2⟩⟩

private theorem occasionally_neg {G : Type*} [TopologicalSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] {U : Set G} (hU : IsOpen U)
    {P : G → Prop} (hp : MeasurableSet {t | P t}) :
    (¬ IsMeagre {t | t ∈ U ∧ ¬ P t}) ↔
    ∃ V : {V : countableBasis G // V.val ⊆ U}, IsMeagre {t | t ∈ V.val.val ∧ P t} := by
  constructor
  · intro hn
    obtain ⟨O, ho, he⟩ := hp.compl.residualEq_isOpen
    have hex : (U ∩ O).Nonempty := by
      by_contra hem
      apply hn
      change ∀ᶠ t in residual G, ¬ (t ∈ U ∧ ¬ P t)
      filter_upwards [eventuallyEqSet_iff.mp he] with t ht
      exact fun h => hem ⟨t, h.1, ht.mp h.2⟩
    obtain ⟨t, ht⟩ := hex
    obtain ⟨B,hB,_,hs⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open ht (hU.inter ho)
    refine ⟨⟨⟨B, hB⟩, fun _ h => (hs h).1⟩, ?_⟩
    change ∀ᶠ s in residual G, ¬ (s ∈ B ∧ P s)
    filter_upwards [eventuallyEqSet_iff.mp he] with s hs'
    exact fun h => hs'.mpr (hs h.1).2 h.2
  · rintro ⟨V,hV⟩ hm
    apply not_isMeagre_of_isOpen (isOpen_of_mem_countableBasis V.1.2)
      (nonempty_of_mem_countableBasis V.1.2)
    change ∀ᶠ t in residual G, t ∉ V.1.1
    change ∀ᶠ t in residual G, ¬ (t ∈ V.1.1 ∧ P t) at hV
    change ∀ᶠ t in residual G, ¬ (t ∈ U ∧ ¬ P t) at hm
    filter_upwards [hV, hm] with t ht ht'
    exact fun h => ht' ⟨V.2 h, fun h' => ht ⟨h, h'⟩⟩

private def frequentSection {X G Z : Type*} [TopologicalSpace G] (F : X × G → Z)
    (U : Set G) (S : Set Z) : Set X :=
  {x | ¬ IsMeagre {t | t ∈ U ∧ F (x,t) ∈ S}}

private theorem frequentSection_open {X G Z : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [BaireSpace G] [TopologicalSpace Z]
    {F : X × G → Z} {D : Set (X × G)} (hc : ContinuousOn F D)
    (hd : ∀ x, ∀ᶠ t in residual G, (x,t) ∈ D)
    {U : Set G} (hU : IsOpen U) {S : Set Z} (hS : IsOpen S) :
    IsOpen (frequentSection F U S) := by
  obtain ⟨O,ho,he⟩ := continuousOn_iff'.mp hc S hS
  suffices frequentSection F U S = Prod.fst '' (Prod.snd ⁻¹' U ∩ O) by
    rw [this]
    exact isOpenMap_fst _ ((hU.preimage continuous_snd).inter ho)
  ext x
  constructor
  · intro hx
    by_contra h
    apply hx
    change ∀ᶠ t in residual G, ¬ (t ∈ U ∧ F (x,t) ∈ S)
    filter_upwards [hd x] with t ht
    intro ht'
    have hp : (x,t) ∈ F ⁻¹' S ∩ D := ⟨ht'.2, ht⟩
    rw [he] at hp
    exact h ⟨(x,t), ⟨ht'.1, hp.1⟩, rfl⟩
  · rintro ⟨⟨x,t⟩, ⟨ht,ht'⟩, rfl⟩ hm
    apply not_isMeagre_of_isOpen (hU.inter (ho.preimage (Continuous.prodMk_right x)))
      ⟨t, ht, ht'⟩
    change ∀ᶠ s in residual G, ¬ (s ∈ U ∧ (x,s) ∈ O)
    change ∀ᶠ s in residual G, ¬ (s ∈ U ∧ F (x,s) ∈ S) at hm
    filter_upwards [hd x, hm] with s hs hm'
    intro h
    have hp : (x,s) ∈ O ∩ D := ⟨h.2, hs⟩
    rw [← he] at hp
    exact hm' ⟨h.1, hp.1⟩

private theorem frequentSection_iUnion {X G Z : Type*} [TopologicalSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Z]
    {F : X × G → Z} (hm : ∀ x, Measurable fun t => F (x,t))
    {U : Set G} (hU : IsOpen U) (S : ℕ → Set Z) (hs : ∀ i, MeasurableSet (S i)) :
    frequentSection F U (⋃ i, (S i)ᶜ) =
      ⋃ p : ℕ × {V : countableBasis G // V.val ⊆ U},
        (frequentSection F p.2.1.1 (S p.1))ᶜ := by
  ext x
  constructor
  · intro hx
    have he : ∃ i, ¬ IsMeagre {t | t ∈ U ∧ F (x,t) ∉ S i} := by
      by_contra! h
      apply hx
      refine (isMeagre_iUnion h).mono ?_
      rintro t ⟨ht,ht'⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht'
      exact mem_iUnion.mpr ⟨i,ht,hi⟩
    obtain ⟨i,hi⟩ := he
    obtain ⟨V,hV⟩ := (occasionally_neg hU (P := fun t => F (x,t) ∈ S i)
      (hm x (hs i))).mp hi
    exact mem_iUnion.mpr ⟨(i,V),fun h => h hV⟩
  · intro hx
    obtain ⟨⟨i,V⟩,hi⟩ := mem_iUnion.mp hx
    have hV : IsMeagre {t | t ∈ V.1.1 ∧ F (x,t) ∈ S i} := not_not.mp hi
    intro h
    apply (occasionally_neg hU (P := fun t => F (x,t) ∈ S i)
      (hm x (hs i))).mpr ⟨V,hV⟩
    change IsMeagre {t | t ∈ U ∧ F (x,t) ∈ ⋃ i, (S i)ᶜ} at h
    refine IsMeagre.mono ?_ h
    rintro t ⟨ht,ht'⟩
    exact ⟨ht,mem_iUnion.mpr ⟨i,ht'⟩⟩

/-- Taking a nonmeagre section preserves the additive rank when continuity holds
on a set meeting every vertical section in a comeagre set. -/
private theorem frequentSection_rank {X G Z : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {F : X × G → Z} {D : Set (X × G)} (hc : ContinuousOn F D)
    (hd : ∀ x, ∀ᶠ t in residual G, (x,t) ∈ D)
    (hm : ∀ x, Measurable fun t => F (x,t))
    {ξ : Ordinal.{0}} {S : Set Z} (hs : PrimeSigma ξ S) :
    ∀ U : Set G, IsOpen U → U.Nonempty → PrimeSigma ξ (frequentSection F U S) := by
  induction hs with
  | openSet a S ho =>
    exact fun _ hU _ => .openSet a _ (frequentSection_open hc hd hU ho)
  | countableUnion a b S hb hlt hS ih =>
    intro U hU hne
    rw [frequentSection_iUnion hm hU S (fun i => (hS i).measurableSet)]
    let I := ℕ × {V : countableBasis G // V.val ⊆ U}
    obtain ⟨t, ht⟩ := hne
    obtain ⟨B,hB,_,hs⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open ht hU
    have : Nonempty I := ⟨(0,⟨⟨B,hB⟩,hs⟩)⟩
    obtain ⟨e,he⟩ := exists_surjective_nat I
    rw [← he.iUnion_comp]
    exact PrimeSigma.countableUnion a (fun n => b (e n).1)
      (fun n => frequentSection F (e n).2.1.1 (S (e n).1))
      (fun n => hb _) (fun n => hlt _)
      (fun n => ih _ _ (isOpen_of_mem_countableBasis (e n).2.1.2)
        (nonempty_of_mem_countableBasis (e n).2.1.2))

/-- When homeomorphisms test membership uniformly at every base point, a
measurable reduction to a Polish Π graph bounds the rank of the test itself. -/
theorem potential_section.{v} {G : Type} [TopologicalSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Nonempty G] {X : Type} [TopologicalSpace X]
    {R : G → G → Prop} {K : Set X} {ξ : Ordinal.{0}}
    (T : X → G ≃ₜ G) (hc : Continuous (fun p : X × G => T p.1 p.2))
    (h : ∀ x t, R t (T x t) ↔ x ∈ K) (hp : PotentialPolishPi.{0,v} R ξ) :
    PrimePi ξ K := by
  obtain ⟨Z,τ,m,hZ,hB,Q,_,hQ,f,hf,hr⟩ := hp
  obtain ⟨C,hC,hfC⟩ := residual_continuity hf
  let F : X × G → Z × Z := fun p => (f p.2, f (T p.1 p.2))
  let D : Set (X × G) := {p | p.2 ∈ C ∧ T p.1 p.2 ∈ C}
  have hFD : ContinuousOn F D :=
    (hfC.comp continuous_snd.continuousOn (fun _ hp => hp.1)).prodMk
      (hfC.comp hc.continuousOn (fun _ hp => hp.2))
  have hd (x : X) : ∀ᶠ t in residual G, (x,t) ∈ D :=
    inter_mem hC (tendsto_residual_of_isOpenMap (T x).continuous (T x).isOpenMap hC)
  have hm (x : X) : Measurable fun t => F (x,t) :=
    hf.prodMk (hf.comp (T x).continuous.measurable)
  let S := {p : Z × Z | Q p.1 p.2}ᶜ
  have hrank := frequentSection_rank hFD hd hm (S := S) (ξ := ξ) hQ
    univ isOpen_univ univ_nonempty
  have he : frequentSection F univ S = Kᶜ := by
    ext x
    change (¬ IsMeagre {t : G | t ∈ univ ∧ ¬ Q (f t) (f (T x t))}) ↔ x ∉ K
    simp only [← hr, h, mem_univ, true_and]
    constructor
    · intro hn hx
      apply hn
      simpa only [hx, not_true_eq_false, ofPred_false] using (IsMeagre.empty (X := G))
    · intro hx
      simpa only [hx, not_false_eq_true, ofPred_true] using
        (not_isMeagre_of_isOpen (isOpen_univ (X := G)) univ_nonempty)
  rw [he] at hrank
  exact hrank

end InvariantsUniversality.Chapter4.HighSources
