import Generic

open Set Filter Function
open scoped Classical
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryFragment

namespace Pins.ChainLift
noncomputable section

universe u v w
variable {I : Type u} {J : Type v} {X : Type w}

/-- The poset of uncountable sets of indices, ordered by inclusion. -/
abbrev Big (I : Type u) := {s : Set I // ¬s.Countable}

theorem big_nonempty (p : Big I) : p.val.Nonempty :=
  nonempty_iff_ne_empty.mpr (fun h => p.property (h.symm ▸ countable_empty))

/-- Generic paths decide every ground set by containment. -/
theorem decide_set (s : Set I) :
    ∀ᶠ a in gen (Big I), ∃ n, (a.val n).val ⊆ s ∨ (a.val n).val ⊆ sᶜ := by
  apply gen_hit (s := {p : Big I | p.val ⊆ s ∨ p.val ⊆ sᶜ})
  refine ⟨fun _ _ h h' => h'.imp (fun l => Set.Subset.trans h l) (fun l => Set.Subset.trans h l),?_⟩
  intro p
  by_cases h : (p.val ∩ s).Countable
  · have hc : ¬ (p.val ∩ sᶜ).Countable := by
      intro c
      apply p.property
      exact (h.union c).mono (fun i hi => by
        by_cases h' : i ∈ s
        · exact Or.inl ⟨hi,h'⟩
        · exact Or.inr ⟨hi,h'⟩)
    exact ⟨⟨_,hc⟩,inter_subset_left,Or.inr inter_subset_right⟩
  · exact ⟨⟨_,h⟩,inter_subset_left,Or.inl inter_subset_right⟩

theorem decide_union (s : ℕ → Set I) :
    ∀ᶠ a in gen (Big I), ∃ n, (∃ k, (a.val n).val ⊆ s k) ∨ (a.val n).val ⊆ (⋃ k, s k)ᶜ := by
  apply gen_hit (s := {p : Big I | (∃ k, p.val ⊆ s k) ∨ p.val ⊆ (⋃ k, s k)ᶜ})
  refine ⟨?_,?_⟩
  · rintro p q h (⟨k,hk⟩|hc)
    · exact Or.inl ⟨k, Set.Subset.trans h hk⟩
    · exact Or.inr (Set.Subset.trans h hc)
  intro p
  by_cases h : ∀ k, (p.val ∩ s k).Countable
  · have hc : ¬ (p.val ∩ (⋃ k, s k)ᶜ).Countable := by
      intro c
      apply p.property
      apply ((countable_iUnion h).union c).mono
      intro i hi
      by_cases h' : i ∈ ⋃ k, s k
      · obtain ⟨k,hk⟩ := mem_iUnion.mp h'
        exact Or.inl (mem_iUnion.mpr ⟨k,hi,hk⟩)
      · exact Or.inr ⟨hi,h'⟩
    exact ⟨⟨_,hc⟩,inter_subset_left,Or.inr inter_subset_right⟩
  · obtain ⟨k,hk⟩ := not_forall.mp h
    exact ⟨⟨_,hk⟩,inter_subset_left,Or.inl ⟨k,inter_subset_right⟩⟩

theorem meet (a : Path (Big I)) (n m : ℕ) :
    ∃ i, i ∈ (a.val n).val ∧ i ∈ (a.val m).val := by
  obtain ⟨i,hi⟩ := big_nonempty (a.val (max n m))
  exact ⟨i,(show (a.val (max n m)).val ⊆ _ from a.down (le_max_left n m)) hi,
    (show (a.val (max n m)).val ⊆ _ from a.down (le_max_right n m)) hi⟩

/-- A test holds on a name exactly as on all indices in some condition.
The countable-union axiom is where uncountability of the conditions matters. -/
abbrev model (r : I → X) (t : Path (Big I) → X) : MeasurableSpace X where
  MeasurableSet' s := ∀ᶠ a in gen (Big I), ∃ n, ∀ i ∈ (a.val n).val, t a ∈ s ↔ r i ∈ s
  measurableSet_empty := Eventually.of_forall fun a => ⟨0,fun _ _ => Iff.rfl⟩
  measurableSet_compl s hs := hs.mono fun _ ⟨n,h⟩ => ⟨n,fun i hi => not_congr (h i hi)⟩
  measurableSet_iUnion s hs := by
    filter_upwards [eventually_countable_forall.mpr hs, decide_union (fun k => r ⁻¹' s k)] with a h d
    obtain ⟨n,hn⟩ := d
    refine ⟨n,fun i hi => ?_⟩
    rcases hn with ⟨k,hk⟩|hc
    · obtain ⟨m,hm⟩ := h k
      obtain ⟨j,hj,hj'⟩ := meet a n m
      exact iff_of_true (mem_iUnion.mpr ⟨k,(hm j hj').mpr (hk hj)⟩)
        (mem_iUnion.mpr ⟨k,hk hi⟩)
    · constructor
      · intro ht
        obtain ⟨k,hk⟩ := mem_iUnion.mp ht
        obtain ⟨m,hm⟩ := h k
        obtain ⟨j,hj,hj'⟩ := meet a n m
        exact (hc hj (mem_iUnion.mpr ⟨k,(hm j hj').mp hk⟩)).elim
      · intro hr
        obtain ⟨k,hk⟩ := mem_iUnion.mp hr
        exact (hc hi (mem_iUnion.mpr ⟨k,hk⟩)).elim

def Reads [MeasurableSpace X] (r : I → X) (t : Path (Big I) → X) :=
  ∀ s : Set X, MeasurableSet s → ∀ᶠ a in gen (Big I), ∃ n, ∀ i ∈ (a.val n).val, t a ∈ s ↔ r i ∈ s

theorem Reads.prod {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {r : I → X} {t : Path (Big I) → X} {q : I → Y} {u : Path (Big I) → Y}
    (h : Reads r t) (k : Reads q u) : Reads (fun i => (r i,q i)) (fun a => (t a,u a)) := by
  let m := model (fun i => (r i,q i)) (fun a => (t a,u a))
  have h₁ : @Measurable (X × Y) X m _ Prod.fst := fun s hs => h s hs
  have h₂ : @Measurable (X × Y) Y m _ Prod.snd := fun s hs => k s hs
  exact fun s hs => (h₁.prodMk h₂) hs

theorem tape_reads (r : I → ValueList) : ∃ t, Reads r t := by
  let t (a : Path (Big I)) (j k : ℕ) : Bool :=
    decide (∃ n, ∀ i ∈ (a.val n).val, r i j k = true)
  have bit (j k : ℕ) :
      ∀ᶠ a in gen (Big I), ∃ n, ∀ i ∈ (a.val n).val, t a j k = r i j k := by
    filter_upwards [decide_set {i | r i j k = true}] with a ha
    obtain ⟨n,h⟩ := ha
    refine ⟨n,fun i hi => ?_⟩
    rcases h with hp|hn
    · exact (decide_eq_true (show ∃ n, ∀ i ∈ (a.val n).val, r i j k = true from ⟨n,fun _ hj => hp hj⟩)).trans
        (show r i j k = true from hp hi).symm
    · have neg : ¬∃ m, ∀ i ∈ (a.val m).val, r i j k = true := by
        rintro ⟨m,hm⟩
        obtain ⟨l,hl,hl'⟩ := meet a n m
        exact hn hl (hm l hl')
      exact (decide_eq_false neg).trans (Bool.eq_false_iff.mpr (hn hi)).symm
  let base : MeasurableSpace ValueList := inferInstance
  let m := model r t
  have hm : @Measurable ValueList ValueList m base id := by
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro k s _
    exact (bit j k).mono fun _ ⟨n,hn⟩ => ⟨n,fun i hi => by
      change t _ j k ∈ s ↔ r i j k ∈ s
      rw [hn i hi]⟩
  exact ⟨t,fun s hs => hm hs⟩

theorem exists_reads [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] (r : I → X) :
    ∃ t, Reads r t := by
  let C := HostBorelCoding.make X
  obtain ⟨t,h⟩ := tape_reads (C.code ∘ r)
  refine ⟨C.back ∘ t,fun s hs => ?_⟩
  filter_upwards [h (C.back ⁻¹' s) (C.backBorel hs)] with a ha
  obtain ⟨n,hn⟩ := ha
  exact ⟨n,fun i hi => by simpa only [mem_preimage,comp_apply,C.back_code (r i)] using hn i hi⟩

end
end Pins.ChainLift
#print axioms Pins.ChainLift.exists_reads
