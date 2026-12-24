import IUPrimeExtensionStructureCore
import IUPrimeExtensionCategoryRank
import IUPrimeExtensionProbabilityBase

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension

abbrev CountableRank := Iio (ω₁ : Ordinal.{0})

def nextCountableRank (a : CountableRank) : CountableRank :=
  ⟨Order.succ a.val,(Cardinal.isSuccLimit_omega 1).succ_lt a.property⟩

theorem real_bank_has_countable_stable_step {ι : Type*} [Countable ι]
    (v : ι → CountableRank → ℝ) (ant : ∀ i,Antitone (v i)) :
    ∃ a : CountableRank,∀ i,v i a=v i (nextCountableRank a) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨⟨0,Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩,fun i=>h.elim i⟩
  | inr h =>
    let := h
    let b0 : CountableRank := ⟨0,Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
    have existsBelow (i : ι×ℚ) : ∃ a : CountableRank,
        (∃ b : CountableRank,v i.1 b < (i.2 : ℝ)) → v i.1 a < (i.2 : ℝ) := by
      by_cases h : ∃ b : CountableRank,v i.1 b < (i.2 : ℝ)
      · obtain ⟨b,hb⟩ := h
        exact ⟨b,fun _=>hb⟩
      · exact ⟨b0,fun hf=>(h hf).elim⟩
    choose pick hp using existsBelow
    obtain ⟨enumerate,he⟩ := exists_surjective_nat (ι×ℚ)
    let a : CountableRank := ⟨⨆ n,(pick (enumerate n)).val,
      Ordinal.iSup_lt_omega_one (fun n=>(pick (enumerate n)).property)⟩
    refine ⟨a,fun i=> le_antisymm ?_ (ant i ?_)⟩
    · by_contra! hdrop
      obtain ⟨q,hq,hs⟩ := exists_rat_btwn hdrop
      obtain ⟨n,hn⟩ := he (i,q)
      have lo : pick (i,q) ≤ a := by
        change (pick (i,q)).val ≤ ⨆ n,(pick (enumerate n)).val
        rw [← hn]
        exact Ordinal.le_iSup (fun n=>(pick (enumerate n)).val) n
      have hnew := hp (i,q) ⟨nextCountableRank a,hq⟩
      exact hs.not_ge ((ant i lo).trans hnew.le)
    · exact (Order.le_succ a.val : a.val ≤ Order.succ a.val)

abbrev TuplePair := Σ k : ℕ,NatTuple k × NatTuple k

def tupleAgreement (f : Cantor→StructureTape) (a : CountableRank) (t : TuplePair) :
    Set CantorPair :=
  {p | backForth a.val (f p.1) t.2.1 (f p.2) t.2.2}

theorem tupleAgreement_borel {f : Cantor→StructureTape} (hf : Measurable f)
    (a : CountableRank) (t : TuplePair) : MeasurableSet (tupleAgreement f a t) :=
  (backForth_borel a.val a.property t.2.1 t.2.2).preimage
    ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))

theorem tupleAgreement_antitone (f : Cantor→StructureTape) (t : TuplePair) :
    Antitone (fun a=>tupleAgreement f a t) :=
  fun _ _ le _ h=>backForth_mono h le

def tupleStable (f : Cantor→StructureTape) (a : CountableRank) : Set CantorPair :=
  {p | ∀ (k : ℕ) (u v : NatTuple k),backForth a.val (f p.1) u (f p.2) v →
      backForth (Order.succ a.val) (f p.1) u (f p.2) v}

theorem stable_step_Haar {f : Cantor→StructureTape} (hf : Measurable f) :
    ∃ a : CountableRank,tupleStable f a ∈ ae fairPair := by
  let v (t : TuplePair) (a : CountableRank) := fairPair.real (tupleAgreement f a t)
  have ant (t : TuplePair) : Antitone (v t) := fun i j le=>measureReal_mono
    (tupleAgreement_antitone f t le)
  obtain ⟨a,ha⟩ := real_bank_has_countable_stable_step v ant
  refine ⟨a,?_⟩
  have each (t : TuplePair) : ∀ᵐ p∂fairPair,
      p∈tupleAgreement f a t → p∈tupleAgreement f (nextCountableRank a) t := by
    let A := tupleAgreement f a t
    let B := tupleAgreement f (nextCountableRank a) t
    have sub : B ⊆ A := tupleAgreement_antitone f t (Order.le_succ a.val)
    have mB := tupleAgreement_borel hf (nextCountableRank a) t
    have mass : fairPair.real (A\B)=0 := by
      rw [measureReal_sdiff (μ:=fairPair) sub mB]
      exact sub_eq_zero.mpr (ha t)
    have nul : fairPair (A\B)=0 := (measureReal_eq_zero_iff (measure_ne_top fairPair _)).mp mass
    have nil : (A \ B)ᶜ ∈ ae fairPair := by rwa [mem_ae_iff,compl_compl]
    exact (show ∀ᵐ p∂fairPair,p∉A\B from nil).mono (fun _ h ha=>by
      by_contra hb
      exact h ⟨ha,hb⟩)
  have h := eventually_countable_forall.mpr each
  exact h.mono (fun p hp k u v hp0 => hp ⟨k,u,v⟩ hp0)

theorem bp_same_basis_profile {A B : Set CantorPair} (_sub : B⊆A)
    (aB : BaireMeasurableSet A) (bB : BaireMeasurableSet B)
    {C : Set (Set CantorPair)} (hb : IsTopologicalBasis C) (h0 : ∅∉C)
    (h : ∀ U:C, (¬IsMeagre (A∩U.val)) ↔ ¬IsMeagre (B∩U.val)) :
    IsMeagre (A\B) := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  by_contra! hn
  have hBP : BaireMeasurableSet ((A\B)ᶜ) := (aB.inter bB.compl).compl
  have hC : ¬ IsMeagre (((A\B)ᶜ)ᶜ ∩ Set.univ) := by simpa using hn
  obtain ⟨U,_,hV⟩ :=
    (InvariantsUniversality.BorelCategory.complement_test hb h0 hBP isOpen_univ).mp hC
  have hN : U.val.Nonempty := nonempty_iff_ne_empty.mpr (fun he=>h0 (he ▸ U.property))
  have bSmall : IsMeagre (B∩U.val) := hV.mono (fun x hx=>
    show x∈(A\B)ᶜ∩U.val from ⟨fun ha=>ha.2 hx.1,hx.2⟩)
  have aLarge : ¬ IsMeagre (A∩U.val) := by
    intro ha
    apply not_isMeagre_of_isOpen (hb.isOpen U.property) hN
    refine (ha.union hV).mono ?_
    intro x hx
    by_cases hg : x∈A
    · exact Or.inl ⟨hg,hx⟩
    · exact Or.inr ⟨fun g=>hg g.1,hx⟩
  exact ((h U).mp aLarge) bSmall

theorem stable_step_category {f : Cantor→StructureTape} (hf : Measurable f) :
    ∃ a : CountableRank,tupleStable f a ∈ residual CantorPair := by
  obtain ⟨C,hcnt,h0,hC⟩ := exists_countable_basis CantorPair
  let : Countable C := hcnt.to_subtype
  let v (t : TuplePair×C) (a : CountableRank) : ℝ :=
    if ¬ IsMeagre (tupleAgreement f a t.1 ∩ t.2.val) then 1 else 0
  have ant (t : TuplePair×C) : Antitone (v t) := by
    intro a b h
    have inc := inter_subset_inter_left t.2.val (tupleAgreement_antitone f t.1 h)
    by_cases hl : ¬ IsMeagre (tupleAgreement f b t.1 ∩ t.2.val)
    · have hr : ¬ IsMeagre (tupleAgreement f a t.1 ∩ t.2.val) :=
        fun hm=>hl (hm.mono inc)
      simp only [v,ite_eq_left hl,ite_eq_left hr,le_refl]
    · by_cases hr : ¬ IsMeagre (tupleAgreement f a t.1 ∩ t.2.val)
      · simp only [v,ite_eq_right hl,ite_eq_left hr,zero_le_one]
      · simp only [v,ite_eq_right hl,ite_eq_right hr,le_refl]
  obtain ⟨a,ha⟩ := real_bank_has_countable_stable_step v ant
  refine ⟨a,?_⟩
  have each (t : TuplePair) : ∀ᶠ p in residual CantorPair,
      p∈tupleAgreement f a t → p∈tupleAgreement f (nextCountableRank a) t := by
    let A := tupleAgreement f a t
    let B := tupleAgreement f (nextCountableRank a) t
    have sub : B⊆A := tupleAgreement_antitone f t (Order.le_succ a.val)
    have hm : IsMeagre (A\B) := by
      refine bp_same_basis_profile sub (tupleAgreement_borel hf a t).baireMeasurableSet
        (tupleAgreement_borel hf (nextCountableRank a) t).baireMeasurableSet hC h0 ?_
      intro U
      have eq := ha (t,U)
      by_cases hA : ¬ IsMeagre (A∩U.val) <;> by_cases hB : ¬ IsMeagre (B∩U.val)
      · exact iff_of_true hA hB
      · change (if ¬IsMeagre (A∩U.val) then (1:ℝ) else 0) =
          (if ¬IsMeagre (B∩U.val) then (1:ℝ) else 0) at eq
        simp [hA,hB] at eq
      · change (if ¬IsMeagre (A∩U.val) then (1:ℝ) else 0) =
          (if ¬IsMeagre (B∩U.val) then (1:ℝ) else 0) at eq
        simp [hA,hB] at eq
      · exact iff_of_false hA hB
    exact (show ∀ᶠ p in residual CantorPair,p∉A\B from hm).mono (fun _ h ha=>by
      by_contra hb
      exact h ⟨ha,hb⟩)
  exact (eventually_countable_forall.mpr each).mono
    (fun p hp k u v hp0=>hp ⟨k,u,v⟩ hp0)

end InvariantsUniversality.PrimeExtension
