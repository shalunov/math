module

public import CountableAnchors
public import E0Category

@[expose] public section

open Set Function Filter MeasureTheory

namespace InvariantsUniversality.AnchorLookup

open JPCube (Cantor)
open CubeTrace (E0)

/-- Local smoothness in actual raw fibers. No joint family of classifiers,
and not even a parameterization of the individual classifiers, is supplied. -/
def FiberSmooth {Y P : Type*} [MeasurableSpace P] (S : Set (Y × P))
    (E : P → P → Prop) : Prop :=
  ∀ y, ∃ c : Fiber S y → Cantor, Measurable c ∧
    ∀ p q : Fiber S y, c p = c q ↔ E p.val q.val

/-- The exact contradiction in the proof of the book's anchored lookup.
If the whole fibers are smooth, no Borel map can reduce eventual equality
to the equivalence with the same anchor and E-equivalent object. -/
theorem no_e0_reduction_to_smooth_fiber_anchor
    {Y P : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace P]
    {S : Set (Y × P)} {E : P → P → Prop} (hsm : FiberSmooth S E) :
    ¬ ∃ r : Cantor → S, Measurable r ∧
      ∀ x z, E0 x z ↔ anchoredCompare E (r x) (r z) := by
  rintro ⟨r,hr,hR⟩
  let a (x : Cantor) : Y := (r x).val.1
  have ha : Measurable a := measurable_fst.comp (measurable_subtype_coe.comp hr)
  have hu : (univ : Set Cantor) ∈ residual Cantor := Filter.univ_mem
  obtain ⟨y,hy⟩ := e0_generically_constant_on_residual MeasurableSet.univ hu
    (ha.comp measurable_subtype_coe) (fun x z h => ((hR _ _).mp h).1)
  let C : Set Cantor := {x | a x = y}
  have hc : C ∈ residual Cantor := by
    filter_upwards [hy] with x hx
    obtain ⟨_,hxy⟩ := hx
    exact hxy
  have hcB : MeasurableSet C := ha (measurableSet_singleton y)
  let b (x : C) : Fiber S y :=
    ⟨(r x.val).val.2, (show (r x.val).val.1 = y from x.property) ▸ (r x.val).property⟩
  have hb : Measurable b :=
    (measurable_snd.comp ((measurable_subtype_coe.comp hr).comp measurable_subtype_coe)).subtype_mk
  obtain ⟨c,hcM,hcR⟩ := hsm y
  apply e0_nonsmooth_on_residual hcB hc (c ∘ b) (hcM.comp hb)
  intro x z
  rw [hR]
  change c (b x) = c (b z) ↔ (r x.val).val.1 = (r z.val).val.1 ∧ E (b x).val (b z).val
  rw [hcR]
  exact ⟨fun he => ⟨x.property.trans z.property.symm,he⟩, fun h => h.2⟩

private def natMarker (n : ℕ) : Cantor := fun k => decide (k = n)

private theorem natMarker_injective : Injective natMarker := by
  intro n m h
  have hm : (decide (n = n) : Bool) = decide (n = m) := congrFun h n
  simpa using hm

/-- Positive anchored lookup without HKL whenever one shared Borel family
provides a countable collection of class witnesses at each anchor. This is
not a claim that separate, uncountable smooth fibers furnish such a family. -/
theorem exists_anchored_classifier_of_countable_witnesses
    {Y P : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace P] [StandardBorelSpace P]
    {S W : Set (Y × P)} (hW : MeasurableSet W)
    (hc : ∀ y, {p | (y,p) ∈ W}.Countable)
    (E : P → P → Prop) (hE : Equivalence E)
    (hEB : MeasurableSet {v : P × P | E v.1 v.2})
    (hCover : ∀ q : S, ∃ r, (q.val.1,r) ∈ W ∧ E q.val.2 r) :
    ∃ c : S → Cantor, Measurable c ∧
      ∀ a b : S, a.val.1 = b.val.1 → (c a = c b ↔ E a.val.2 b.val.2) := by
  obtain ⟨f,hf,hsep⟩ := exists_countable_witness_nat_classifier hW hc E hE hEB hCover
  exact ⟨natMarker ∘ f, (measurable_of_countable natMarker).comp hf,
    fun a b hab => natMarker_injective.eq_iff.trans (hsep a b hab)⟩

theorem exists_anchored_classifier_of_countable_sections
    {Y P : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace P] [StandardBorelSpace P]
    {S : Set (Y × P)} (hS : MeasurableSet S)
    (hc : ∀ y, {p | (y,p) ∈ S}.Countable)
    (E : P → P → Prop) (hE : Equivalence E)
    (hEB : MeasurableSet {v : P × P | E v.1 v.2}) :
    ∃ c : S → Cantor, Measurable c ∧
      ∀ a b : S, a.val.1 = b.val.1 → (c a = c b ↔ E a.val.2 b.val.2) :=
  exists_anchored_classifier_of_countable_witnesses hS hc E hE hEB
    (fun q => ⟨q.val.2,q.property,hE.refl _⟩)

/-- The literal same-anchor relation is a Borel equivalence. -/
theorem anchoredCompare_borel_equivalence
    {Y P : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace P]
    (S : Set (Y × P)) (E : P → P → Prop) (hE : Equivalence E)
    (hEB : MeasurableSet {v : P × P | E v.1 v.2}) :
    Equivalence (anchoredCompare (S := S) E) ∧
      MeasurableSet {v : S × S | anchoredCompare E v.1 v.2} := by
  refine ⟨⟨fun x => ⟨rfl,hE.refl x.val.2⟩,
    fun h => ⟨h.1.symm,hE.symm h.2⟩,
    fun h h' => ⟨h.1.trans h'.1,hE.trans h.2 h'.2⟩⟩, ?_⟩
  let a (v : S) : Y := v.val.1
  let b (v : S) : P := v.val.2
  have ha : Measurable a := measurable_fst.comp measurable_subtype_coe
  have hb : Measurable b := measurable_snd.comp measurable_subtype_coe
  exact (measurableSet_eq_fun (ha.comp measurable_fst) (ha.comp measurable_snd)).inter
    (hEB.preimage ((hb.comp measurable_fst).prodMk (hb.comp measurable_snd)))

/-- Anchorwise classification is equivalent to smoothness of the anchored
comparison, not to smoothness of the original relation. -/
theorem anchor_classifier_iff_smooth_comparison
    {Y P : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] [MeasurableSpace P]
    (S : Set (Y × P)) (E : P → P → Prop) :
    (∃ c : S → Cantor, Measurable c ∧
      ∀ a b : S, a.val.1 = b.val.1 → (c a = c b ↔ E a.val.2 b.val.2)) ↔
    (∃ c : S → Cantor, Measurable c ∧
      ∀ a b : S, c a = c b ↔ anchoredCompare E a b) := by
  constructor
  · rintro ⟨c,hc,hsep⟩
    obtain ⟨i,hi,hiI⟩ :=
      MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
    let a0 (a : S) := i a.val.1
    have ha0 : Measurable a0 := hi.comp (measurable_fst.comp measurable_subtype_coe)
    let L (a : S) (n : ℕ) : Bool := if n % 2 = 0 then a0 a (n/2) else c a (n/2)
    have hL : Measurable L := by
      apply measurable_pi_iff.mpr
      intro n
      by_cases hn : n % 2 = 0
      · simpa [L,hn,Function.comp_def] using (measurable_pi_apply (n/2)).comp ha0
      · simpa [L,hn,Function.comp_def] using (measurable_pi_apply (n/2)).comp hc
    have hleft (a : S) (k : ℕ) : L a (2*k) = a0 a k := by
      have hd : (2*k)/2 = k := by omega
      have hm : (2*k)%2 = 0 := by omega
      simp [L,hd,hm]
    have hright (a : S) (k : ℕ) : L a (2*k+1) = c a k := by
      have hd : (2*k+1)/2 = k := by omega
      simp [L,hd]
    refine ⟨L,hL,fun a b => ?_⟩
    constructor
    · intro h
      have hy : a.val.1 = b.val.1 := hiI (funext fun k => by
        simpa [hleft] using congrFun h (2*k))
      have hcb : c a = c b := funext fun k => by
        simpa [hright] using congrFun h (2*k+1)
      exact ⟨hy,(hsep a b hy).mp hcb⟩
    · intro h
      have ha : a0 a = a0 b := congrArg i h.1
      have hcb : c a = c b := (hsep a b h.1).mpr h.2
      funext k
      simp [L,ha,hcb]
  · rintro ⟨c,hc,hsep⟩
    exact ⟨c,hc,fun a b hab => (hsep a b).trans ⟨And.right,fun he => ⟨hab,he⟩⟩⟩

end InvariantsUniversality.AnchorLookup

end

