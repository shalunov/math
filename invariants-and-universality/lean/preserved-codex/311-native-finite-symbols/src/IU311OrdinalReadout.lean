import IU311OrderedWindows

open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryCollapse
open IU311FiniteSymbols IU311MarkedBank IU311OrderedWindows
open scoped Classical IU311FiniteSymbols

namespace IU311OrdinalReadout

abbrev Tuple (n : ℕ) := Fin n ↪ X
abbrev PaddedTuple (n : ℕ) := Fin n → Padded

def Presents {n : ℕ} (q : PaddedTuple n) (s : Tuple n) : Prop :=
  ∀ i, denote (q i) = (s i).val

theorem presents_unique {n : ℕ} {q : PaddedTuple n} {s t : Tuple n}
    (hs : Presents q s) (ht : Presents q t) : s = t := by
  apply Function.Embedding.ext
  intro i
  exact Subtype.ext ((hs i).symm.trans (ht i))

def fiberRead {n : ℕ} {T : Type*} (g : Tuple n → T) (d : T) : Set (PaddedTuple n) :=
  {q | ∃ s, Presents q s ∧ g s = d}

def readable {n : ℕ} {T : Type*} (g : Tuple n → T) : Prop :=
  (range g).Countable ∧ ∀ d, MeasurableSet (fiberRead g d)

noncomputable def answer {n : ℕ} {T : Type*} (g : Tuple n → T) (d₀ : T) (q : PaddedTuple n) : T :=
  if h : ∃ s, Presents q s then g (Classical.choose h) else d₀

theorem answer_of_presents {n : ℕ} {T : Type*} {g : Tuple n → T} {d₀ : T}
    {q : PaddedTuple n} {s : Tuple n} (h : Presents q s) :
    answer g d₀ q = g s := by
  rw [answer,dite_eq_left (show ∃ t, Presents q t from ⟨s,h⟩)]
  exact congrArg g (presents_unique (Classical.choose_spec (show ∃ t, Presents q t from ⟨s,h⟩)) h)

theorem answer_ext {n : ℕ} {T : Type*} (g : Tuple n → T) (d₀ : T)
    {q q' : PaddedTuple n} (h : ∀ i, denote (q i) = denote (q' i)) :
    answer g d₀ q = answer g d₀ q' := by
  by_cases e : ∃ s, Presents q s
  · obtain ⟨s,hs⟩ := e
    rw [answer_of_presents hs,answer_of_presents (fun i => (h i).symm.trans (hs i))]
  · have e' : ¬ ∃ s, Presents q' s := by
      rintro ⟨s,hs⟩
      exact e ⟨s,fun i => (h i).trans (hs i)⟩
    simp only [answer,dite_eq_right e,dite_eq_right e']

theorem answer_countable {n : ℕ} {T : Type*} {g : Tuple n → T} {d₀ : T}
    (h : readable g) : (range (answer g d₀)).Countable := by
  apply (h.1.insert d₀).mono
  rintro _ ⟨q,rfl⟩
  by_cases he : ∃ s, Presents q s
  · obtain ⟨s,hs⟩ := he
    exact mem_insert_of_mem _ ⟨s,(answer_of_presents hs).symm⟩
  · exact mem_insert_iff.mpr (Or.inl (dite_eq_right he))

theorem answer_measurable_fiber {n : ℕ} {T : Type*} {g : Tuple n → T} {d₀ : T}
    (h : readable g) (d : T) : MeasurableSet {q | answer g d₀ q = d} := by
  let P : Set (PaddedTuple n) := {q | ∃ s, Presents q s}
  have pe : P = ⋃ t : range g, fiberRead g t.val := by
    ext q
    constructor
    · rintro ⟨s,hs⟩
      exact mem_iUnion.mpr ⟨⟨g s,mem_range_self s⟩,s,hs,rfl⟩
    · intro hq
      obtain ⟨_,s,hs,_⟩ := mem_iUnion.mp hq
      exact ⟨s,hs⟩
  have hm : MeasurableSet P := by
    rw [pe]
    let inst : Countable (range g) := h.1
    exact MeasurableSet.iUnion fun t => h.2 t.val
  have e : {q | answer g d₀ q = d} = fiberRead g d ∪ (if d₀ = d then Pᶜ else ∅) := by
    ext q
    by_cases v : q ∈ P
    · obtain ⟨s,hs⟩ := v
      constructor
      · intro hq
        exact Or.inl ⟨s,hs,(answer_of_presents hs).symm.trans hq⟩
      · rintro (⟨t,ht,e⟩|hv)
        · exact (answer_of_presents ht).trans e
        · split at hv
          · exact (hv ⟨s,hs⟩).elim
          · exact hv.elim
    · have eq : answer g d₀ q = d₀ := dite_eq_right v
      constructor
      · intro hq
        exact Or.inr (by rw [ite_eq_left (eq.symm.trans hq)]; exact v)
      · rintro (⟨s,hs,_⟩|hv)
        · exact (v ⟨s,hs⟩).elim
        · split at hv
          · rename_i h
            exact eq.trans h
          · exact hv.elim
  rw [e]
  apply (h.2 d).union
  split
  · exact hm.compl
  · exact MeasurableSet.empty

noncomputable def packed {ι : Type*} {n : ℕ} (e : ℕ ≃ ι × ℕ)
    (A : ι → Set (Fin n)) (x : IU311OrderedWindows.Array ι) : PaddedTuple n :=
  fun i k => if i ∈ A (e k).1 then some (x (e k)) else none

theorem packed_measurable {ι : Type*} {n : ℕ} (e : ℕ ≃ ι × ℕ)
    (A : ι → Set (Fin n)) : Measurable (packed e A) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => ?_
  change Measurable (fun x : IU311OrderedWindows.Array ι => if i ∈ A (e k).1 then some (x (e k)) else none)
  by_cases h : i ∈ A (e k).1
  · simp only [ite_eq_left h]
    change Measurable (some ∘ (fun x : IU311OrderedWindows.Array ι => x (e k)))
    exact measurable_some.comp (measurable_pi_apply (e k))
  · simp only [ite_eq_right h]
    exact measurable_const

theorem denote_packed {ι : Type*} {n : ℕ} (e : ℕ ≃ ι × ℕ)
    (A : ι → Set (Fin n)) (x : IU311OrderedWindows.Array ι) (i : Fin n) :
    denote (packed e A x i) = {y | ∃ a : ι, i ∈ A a ∧ y ∈ rowRange x a} := by
  ext y
  constructor
  · rintro ⟨k,hk⟩
    change (if i ∈ A (e k).1 then some (x (e k)) else none) = some y at hk
    split at hk
    · rename_i h
      exact ⟨(e k).1,h,(e k).2,Option.some.inj hk⟩
    · cases hk
  · rintro ⟨a,ha,k,rfl⟩
    refine ⟨e.symm (a,k),?_⟩
    simp [packed,ha]

noncomputable def observation {ι : Type*} {n : ℕ} {T : Type*}
    (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n)) (g : Tuple n → T) (d₀ : T) :
    IU311OrderedWindows.Array ι → T := fun x => answer g d₀ (packed e A x)

theorem observation_countable {ι : Type*} {n : ℕ} {T : Type*}
    (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n)) {g : Tuple n → T} (d₀ : T) (h : readable g) :
    (range (observation e A g d₀)).Countable :=
  by
  apply (answer_countable (d₀ := d₀) h).mono
  intro v hv
  rcases hv with ⟨x,hx⟩
  exact ⟨packed e A x,hx⟩

theorem observation_invariant {ι : Type*} {n : ℕ} {T : Type*}
    (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n)) (g : Tuple n → T) (d₀ : T)
    {x y : IU311OrderedWindows.Array ι} (h : ∀ a, rowRange x a = rowRange y a) :
    observation e A g d₀ x = observation e A g d₀ y := by
  apply answer_ext
  intro i
  rw [denote_packed,denote_packed]
  simp only [h]

theorem observation_measurable_fibers {ι : Type*} {n : ℕ} {T : Type*}
    (e : ℕ ≃ ι × ℕ) (A : ι → Set (Fin n)) {g : Tuple n → T} (d₀ d : T) (hg : readable g) :
    MeasurableSet {x | observation e A g d₀ x = d} :=
  (answer_measurable_fiber (d₀ := d₀) hg d).preimage (packed_measurable e A)

end IU311OrdinalReadout

#print axioms IU311OrdinalReadout.observation_countable
#print axioms IU311OrdinalReadout.observation_invariant
#print axioms IU311OrdinalReadout.observation_measurable_fibers

namespace IU311OrdinalReadout

/-- The same closed under finite meets *labeled* family as in the printed shape. -/
def shape {n : ℕ} (s : Fin n → Xh) : Set (Set (Fin n)) :=
  insert ∅ (range (meetColumn (fun i => (s i).val)))

abbrev Pattern (n : ℕ) :=
  {D : Set (Set (Fin n)) // ∃ A ∈ D, (A : Set (Fin n)).Nonempty}

abbrev Tag {n : ℕ} (p : Pattern n) :=
  {A : Set (Fin n) // A ∈ p.val ∧ A.Nonempty}

instance {n : ℕ} : Countable (Pattern n) := inferInstance

instance {n : ℕ} (p : Pattern n) : Nonempty (Tag p) := by
  obtain ⟨A,hA,hne⟩ := p.property
  exact ⟨⟨A,hA,hne⟩⟩

noncomputable def tagIndices {n : ℕ} (p : Pattern n) : ℕ ≃ Tag p × ℕ := by
  letI : Encodable (Tag p × ℕ) := Encodable.ofCountable _
  let a : Tag p := Classical.choice inferInstance
  exact Classical.choice (Function.Embedding.antisymm
    ⟨fun i => (a,i), fun _ _ h => (Prod.mk.inj h).2⟩
    ⟨Encodable.encode,Encodable.encode_injective⟩)

theorem pattern_realized {n : ℕ} (s : Fin n → Xh) (hn : 0 < n) :
    ∃ A ∈ shape s, (A : Set (Fin n)).Nonempty := by
  use univ
  constructor
  · exact mem_insert_of_mem _ ⟨∅, by ext i; simp [meetColumn]⟩
  · exact ⟨⟨0,hn⟩,Set.mem_univ _⟩

theorem tag_named {n : ℕ} {s : Fin n → Xh} {p : Pattern n} (hp : p.val = shape s)
    (a : Tag p) : a.val ∈ range (meetColumn (fun i => (s i).val)) := by
  have hm : a.val ∈ shape s := by rw [← hp]; exact a.property.1
  rcases mem_insert_iff.mp hm with e | h
  · exact False.elim (by simpa [e] using a.property.2)
  · exact h

variable {U : ℕ → Set ValueList}

noncomputable def blank {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) : Collared B :=
  ⟨CollapseCondition.empty,fun i => Fin.elim0 i⟩

theorem true_tag_rows {n : ℕ} (B : ActualThreeColumnBank U) (r : ℕ)
    (s : Fin n → Xh) (p : Pattern n) (hp : p.val = shape s) :
    ∃ x : IU311OrderedWindows.Array (Tag p),
      ∀ a, rowRange x a = columnSupply B r (fun i => (s i).val) a.val := by
  let e := tagIndices p
  let S (i : Fin n) := (s i).val
  obtain ⟨z,_,_,_,h⟩ := actual_marked_enumeration B r S (fun i => (s i).property)
    Subtype.val (tag_named hp) (fun a => a.property.2) Subtype.val_injective
    (fun k => (e (k-0)).1) (schedule_cofinal e 0) (blank B) (fun i => Fin.elim0 i)
  refine ⟨physicalTail e 0 z,fun a => ?_⟩
  rw [physicalTail_range]
  exact h a

theorem actual_presents {n : ℕ} (B : ActualThreeColumnBank U) (r : ℕ)
    (s : Fin n ↪ Xh) (p : Pattern n) (hp : p.val = shape s)
    (x : IU311OrderedWindows.Array (Tag p))
    (hx : ∀ a, rowRange x a = columnSupply B r (fun i => (s i).val) a.val) :
    Presents (packed (tagIndices p) Subtype.val x) (s.trans (embedding (remaining B r))) := by
  intro i
  rw [denote_packed]
  change {y | ∃ a : Tag p, i ∈ a.val ∧ y ∈ rowRange x a} =
    stock (remaining B r) (s i).val
  ext y
  constructor
  · rintro ⟨a,hia,hy⟩
    rw [hx a] at hy
    obtain ⟨F,hF,hyF⟩ := hy
    have hmeet : i ∈ meetColumn (fun i => (s i).val) F := by rw [hF]; exact hia
    exact ⟨F,hmeet,hyF⟩
  · rintro ⟨F,hF,hyF⟩
    let A := meetColumn (fun i => (s i).val) F
    have hiA : i ∈ A := hF
    have ha : A ∈ p.val := hp.symm ▸ (mem_insert_of_mem _ (mem_range_self F))
    let a : Tag p := ⟨A,ha,⟨i,hiA⟩⟩
    exact ⟨a,hiA,(hx a).symm ▸ ⟨F,rfl,hyF⟩⟩

/-- Ordinary countable-test clause, on one actual Borel-liftable family.
The target type is arbitrary; countable-valued ordinal tests are a specialization. -/
theorem simultaneous_ordinary_ordinal_tests {J : Type} [Countable J]
    (n : J → ℕ) (T : J → Type) (d₀ : ∀ j, T j)
    (g : ∀ j, Tuple (n j) → T j) (hg : ∀ j, readable (g j)) :
    ∃ e : Xh ↪ X,
      (∃ L : Padded → Padded, Measurable L ∧
        ∀ q : Padded, denote (L q) = (e ⟨denote q,denote_countable q⟩).val) ∧
      (∀ (m : ℕ) (s : Fin m → Xh),
        insert ∅ (range (meetColumn (fun i => (e (s i)).val))) = shape s) ∧
      ∀ j (s t : Fin (n j) ↪ Xh), shape s = shape t →
        g j (s.trans e) = g j (t.trans e) := by
  let P := (j : J) × Pattern (n j)
  let inds (p : P) := tagIndices p.2
  let f (p : P) := observation (inds p) Subtype.val (g p.1) (d₀ p.1)
  obtain ⟨U,B,d,_,fixed⟩ := same_bank_colors inds (fun _ => 0) f
    (fun p => observation_countable (inds p) Subtype.val (d₀ p.1) (hg p.1))
    (fun p _ _ h => observation_invariant (inds p) Subtype.val (g p.1) (d₀ p.1) h)
    (fun p a => (observation_measurable_fibers (inds p) Subtype.val (d₀ p.1) a (hg p.1)).baireMeasurableSet)
  let D := remaining B 0
  let e := embedding D
  refine ⟨e,⟨lifted D,measurable_lifted D,denote_lifted D⟩,
    fun m s => stock_shape D (fun i => (s i).val),?_⟩
  intro j s t eq
  by_cases zero : n j = 0
  · have hst : s = t := by
      apply Function.Embedding.ext
      intro i
      exact Fin.elim0 (zero ▸ i)
    exact congrArg (fun z : Fin (n j) ↪ Xh => g j (z.trans e)) hst
  · let p : P := ⟨j,⟨shape s,pattern_realized s (Nat.pos_of_ne_zero zero)⟩⟩
    have reads (u : Fin (n j) ↪ Xh) (hu : p.2.val = shape u) : g j (u.trans e) = d p := by
      obtain ⟨x,hx⟩ := true_tag_rows B 0 u p.2 hu
      have ht := fixed p (Fin (n j)) 0 (fun i => (u i).val) (fun i => (u i).property)
        Subtype.val (tag_named hu) (fun a => a.property.2) Subtype.val_injective (blank B) rfl
        (fun i => Fin.elim0 i) x hx
      exact (answer_of_presents (actual_presents B 0 u p.2 hu x hx)).symm.trans ht
    exact (reads s rfl).trans (reads t eq).symm

end IU311OrdinalReadout

#print axioms IU311OrdinalReadout.true_tag_rows
#print axioms IU311OrdinalReadout.actual_presents
#print axioms IU311OrdinalReadout.simultaneous_ordinary_ordinal_tests
