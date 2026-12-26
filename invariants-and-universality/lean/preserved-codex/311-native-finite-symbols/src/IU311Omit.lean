import IU311OrdinalReadout

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.Chapter4.Interval1873Gregory
open InvariantsUniversality.Chapter4.CategoryNames
open IU311FiniteSymbols IU311MarkedBank IU311OrderedWindows IU311OrdinalReadout
open scoped Classical IU311FiniteSymbols Topology

namespace IU311Omit

theorem singleton_meager (x : Cantor) : IsMeagre ({x} : Set Cantor) := by
  apply residual_of_dense_open isOpen_compl_singleton
  apply dense_iff_inter_open.mpr
  intro O ho hn
  obtain ⟨y,hy⟩ := hn
  by_cases e : y = x
  · subst y
    obtain ⟨z,hz,ne⟩ := printedCantor_ne_in_open x O ho hy
    exact ⟨z,hz,ne⟩
  · exact ⟨y,hy,e⟩

theorem denote_meager (q : Padded) : IsMeagre (denote q) := by
  let W (i : ℕ) : Set Cantor := {x | q i = some x}
  have he : denote q = ⋃ i, W i := Set.ext fun x => by
    change (∃ i : ℕ, q i = some x) ↔ x ∈ ⋃ i, W i
    exact ⟨fun ⟨i,h⟩ => mem_iUnion.mpr ⟨i,h⟩, fun h => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,hi⟩⟩
  rw [he]
  apply isMeagre_iUnion
  intro i
  cases hq : q i with
  | none =>
    have heq : W i = ∅ := by ext x; simp [W,hq]
    rw [heq]
    change (∅ : Set Cantor)ᶜ ∈ residual Cantor
    rw [compl_empty]
    exact Filter.univ_mem
  | some z =>
    apply IsMeagre.mono _ (singleton_meager z)
    intro x hx
    change q i = some x at hx
    rw [hq] at hx
    exact (Option.some.inj hx).symm

def tagged (x : Cantor) : Cantor
  | 0 => true
  | k+1 => x k

theorem tagged_measurable : Measurable tagged := by
  apply measurable_pi_iff.mpr
  intro k
  cases k with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply k

def encodeOptional : Option Cantor → Cantor :=
  Sum.elim tagged (fun _ => fun _ => false) ∘ (Equiv.optionEquivSumPUnit.{0} Cantor)

theorem encodeOptional_measurable : Measurable encodeOptional := by
  apply (tagged_measurable.sumElim measurable_const).comp
  rw [measurable_iff_comap_le]
  exact le_rfl

theorem encodeOptional_injective : Injective encodeOptional := by
  intro a b e
  cases a <;> cases b
  · rfl
  · exact False.elim (by have h := congrFun e (0 : ℕ); simp [encodeOptional,tagged] at h)
  · exact False.elim (by have h := congrFun e (0 : ℕ); simp [encodeOptional,tagged] at h)
  · apply congrArg some
    funext k
    exact congrFun e (k+1)

theorem memberBorel {X : Type*} [MeasurableSpace X]
    (L : X → Padded) (hl : Measurable L) :
    MeasurableSet {p : X × Cantor | p.2 ∈ denote (L p.1)} := by
  let W (i : ℕ) : Set (X × Cantor) := {p |
    encodeOptional (L p.1 i) = encodeOptional (some p.2)}
  have he : {p : X × Cantor | p.2 ∈ denote (L p.1)} = ⋃ i, W i := by
    ext p
    exact ⟨fun ⟨i,h⟩ => mem_iUnion.mpr ⟨i,congrArg encodeOptional h⟩,
      fun h => let ⟨i,hi⟩ := mem_iUnion.mp h; ⟨i,encodeOptional_injective hi⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => measurableSet_eq_fun
    (encodeOptional_measurable.comp ((measurable_pi_apply i).comp (hl.comp measurable_fst)))
    (encodeOptional_measurable.comp (measurable_some.comp measurable_snd))

theorem omitPair {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [BaireSpace X] [BorelSpace (X × Cantor)] [BaireSpace (X × Cantor)] (L : X → Padded)
    (hl : Measurable L) :
    {p : X × Cantor | p.2 ∉ denote (L p.1)} ∈ residual (X × Cantor) :=
  comeager_of_comeager_sections (memberBorel L hl).compl.baireMeasurableSet
    (Eventually.of_forall fun x => denote_meager (L x))

end IU311Omit

#print axioms IU311Omit.memberBorel
#print axioms IU311Omit.omitPair

namespace IU311Omit

def splitMarker : ValueList ≃ₜ ValueList × Cantor :=
  (actualArrayPrefixHomeo 1).symm.trans
    (((Homeomorph.funUnique (Fin 1) Cantor).prodCongr (Homeomorph.refl ValueList)).trans
      (Homeomorph.prodComm Cantor ValueList))

theorem omitFlat {ι : Type} (e : ℕ ≃ ι × ℕ) (L : IU311OrderedWindows.Array ι → Padded)
    (hL : Measurable L) :
    {z | z 0 ∉ denote (L (physicalTail e 1 z))} ∈ residual ValueList := by
  let cPair : Countable (ι × ℕ) := Countable.of_equiv ℕ e
  let cTag : Countable ι := Function.Injective.countable (f := fun a : ι => (a,(0 : ℕ)))
    (fun _ _ h => (Prod.mk.inj h).1)
  let F : ValueList → Padded := L ∘ flattenHomeo e
  have hF : Measurable F := hL.comp (flattenHomeo e).continuous.measurable
  exact residual_preimage_of_openQuotientMap splitMarker.isOpenQuotientMap (omitPair F hF)

theorem markerAvoidConstant (q : Padded) : {z : ValueList | z 0 ∉ denote q} ∈ residual ValueList := by
  exact residual_preimage_of_openQuotientMap
    ((isOpenQuotientMap_snd : IsOpenQuotientMap (Prod.snd : ValueList × Cantor → Cantor)).comp
      splitMarker.isOpenQuotientMap) (denote_meager q)

theorem makeBankWith {R : Set ValueList} (hr : R ∈ residual ValueList) :
    ∃ (U : ℕ → Set ValueList) (_ : ActualThreeColumnBank U), ∀ z,
      (∀ n, z ∈ U n) → z ∈ R := by
  obtain ⟨G,hG,gd,den⟩ := mem_residual.mp hr
  obtain ⟨W,hW,eq⟩ := isGδ_iff_eq_iInter_nat.mp gd
  have good (n : ℕ) : IsOpen (W n) ∧ Dense (W n) := ⟨hW n,den.mono (eq ▸ iInter_subset W n)⟩
  obtain ⟨B⟩ := actual_threeColumn_bank_exists W good
  refine ⟨W,B,fun z hz => hG ?_⟩
  rw [eq]
  exact mem_iInter.mpr hz

def reservedPrefix {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (r : ℕ)
    (a : Cantor) : Collared B :=
  ⟨⟨1,fun _ => B.point r a, fun i j _ => Subsingleton.elim i j⟩,fun _ => ⟨r,a,rfl⟩⟩

theorem tagRowsAt {U : ℕ → Set ValueList} {n : ℕ} (B : ActualThreeColumnBank U) (r : ℕ)
    (s : Fin n → Xh) (p : Pattern n) (hp : p.val = shape s) (a : Cantor) :
    ∃ z : ValueList, z 0 = B.point r a ∧ (∀ j, z ∈ U j) ∧
      ∀ i : Tag p,
        rowRange (physicalTail (tagIndices p) 1 z) i =
          columnSupply B r (fun i => (s i).val) i.val := by
  let e := tagIndices p
  let S (i : Fin n) := (s i).val
  obtain ⟨z,_,mark,good,h⟩ := actual_marked_enumeration B r S (fun i => (s i).property)
    Subtype.val (tag_named hp) (fun a => a.property.2) Subtype.val_injective
    (fun k => (e (k-1)).1) (schedule_cofinal e 1) (reservedPrefix B r a) (fun _ => ⟨a,rfl⟩)
  refine ⟨z,mark (0 : Fin 1),good,fun i => ?_⟩
  rw [physicalTail_range]
  exact h i

theorem hit_marker {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (r : ℕ) (a : Cantor) :
    ∃ z : ValueList, z 0 = B.point r a ∧ (∀ j, z ∈ U j) := by
  let s : Fin 1 → Xh := fun _ => ⟨∅, countable_empty⟩
  let p : Pattern 1 := ⟨shape s,pattern_realized s (by decide)⟩
  obtain ⟨z,e,h,_⟩ := tagRowsAt B r s p rfl a
  exact ⟨z,e,h⟩

/-- The literal ordinary data: a Borel lift on padded representations of distinct arguments.
It computes the indicated lists on all presentations of valid argument tuples. -/
structure ListObservation (n : ℕ) where
  value : Tuple n → Xh
  lift : PaddedTuple n → Padded
  borel : Measurable lift
  computes : ∀ {q : PaddedTuple n} {t : Tuple n}, Presents q t → denote (lift q) = (value t).val

theorem omitTests {J : Type} [Countable J] (n : J → ℕ) (H : ∀ j, ListObservation (n j)) :
    {z : ValueList |
      (∀ (j : J) (p : Pattern (n j)),
        z 0 ∉ denote ((H j).lift (packed (tagIndices p) Subtype.val
          (physicalTail (tagIndices p) 1 z)))) ∧
      (∀ (j : J), n j = 0 → z 0 ∉ denote ((H j).lift (fun _ _ => none)))} ∈ residual ValueList := by
  have e : ∀ᶠ z : ValueList in residual ValueList,
      ∀ (j : J) (p : Pattern (n j)),
        z 0 ∉ denote ((H j).lift (packed (tagIndices p) Subtype.val
          (physicalTail (tagIndices p) 1 z))) :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun p =>
      omitFlat (tagIndices p) ((H j).lift ∘ packed (tagIndices p) Subtype.val)
        ((H j).borel.comp (packed_measurable (tagIndices p) Subtype.val))
  have f : ∀ᶠ z : ValueList in residual ValueList,
      ∀ j : J, n j = 0 → z 0 ∉ denote ((H j).lift (fun _ _ => none)) :=
    eventually_countable_forall.mpr fun j => by
      have h : ∀ᶠ z : ValueList in residual ValueList,
          z 0 ∉ denote ((H j).lift (fun _ _ => none)) :=
        markerAvoidConstant ((H j).lift (fun _ _ => none))
      exact h.mono (fun _ hh _ => hh)
  exact e.and f

theorem omitOnBank {J : Type} (n : J → ℕ) (H : ∀ j, ListObservation (n j))
    {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (r : ℕ)
    (valid : ∀ z : ValueList, (∀ j, z ∈ U j) →
      (∀ (j : J) (p : Pattern (n j)),
        z 0 ∉ denote ((H j).lift (packed (tagIndices p) Subtype.val
          (physicalTail (tagIndices p) 1 z)))) ∧
      (∀ (j : J), n j = 0 → z 0 ∉ denote ((H j).lift (fun _ _ => none)))) :
    ∀ (j : J) (s : Fin (n j) ↪ Xh),
      Disjoint (range (B.point r)) ((H j).value (s.trans (embedding (remaining B r)))).val := by
  intro j s
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩
  by_cases h0 : n j = 0
  · obtain ⟨z,hz,good⟩ := hit_marker B r a
    rw [← hz]
    have hp : Presents (fun _ _ => none) (s.trans (embedding (remaining B r))) :=
      fun i => Fin.elim0 (h0 ▸ i)
    rw [← (H j).computes hp]
    exact (valid z good).2 j h0
  · let p : Pattern (n j) := ⟨shape s,pattern_realized s (Nat.pos_of_ne_zero h0)⟩
    obtain ⟨z,hz,good,hr⟩ := tagRowsAt B r s p rfl a
    rw [← hz, ← (H j).computes (actual_presents B r s p rfl _ hr)]
    exact (valid z good).1 j p

end IU311Omit

#print axioms IU311Omit.omitFlat
#print axioms IU311Omit.omitTests
#print axioms IU311Omit.omitOnBank

namespace IU311Omit

/-- Both kinds of prescribed tests go onto the *same* copy: every Borel
list misses the same homeomorphic Cantor set, while every countably
valued Borel test is fixed on actual finite-meet shapes. This does not
yet impose least support or the free-block conclusion for the lists. -/
theorem ordinary_ordinal_tests_and_common_omission {J K : Type} [Countable J] [Countable K]
    (n : J → ℕ) (T : J → Type) (d₀ : ∀ j, T j)
    (g : ∀ j, Tuple (n j) → T j) (hg : ∀ j, readable (g j))
    (m : K → ℕ) (H : ∀ k, ListObservation (m k)) :
    ∃ (e : Xh ↪ X) (M : Set Cantor), Nonempty (Cantor ≃ₜ M) ∧
      (∃ L : Padded → Padded, Measurable L ∧
        ∀ q : Padded, denote (L q) = (e ⟨denote q,denote_countable q⟩).val) ∧
      (∀ (l : ℕ) (s : Fin l → Xh),
        insert ∅ (range (meetColumn (fun i => (e (s i)).val))) = shape s) ∧
      (∀ j (s t : Fin (n j) ↪ Xh), shape s = shape t →
        g j (s.trans e) = g j (t.trans e)) ∧
      ∀ k (s : Fin (m k) ↪ Xh), Disjoint M ((H k).value (s.trans e)).val := by
  let P := (j : J) × Pattern (n j)
  let inds (p : P) := tagIndices p.2
  let f (p : P) := observation (inds p) Subtype.val (g p.1) (d₀ p.1)
  obtain ⟨d,W,hw,read⟩ := physical_color_bank inds (fun _ => 1) f
    (fun p => observation_countable (inds p) Subtype.val (d₀ p.1) (hg p.1))
    (fun p _ _ h => observation_invariant (inds p) Subtype.val (g p.1) (d₀ p.1) h)
    (fun p a => (observation_measurable_fibers (inds p) Subtype.val (d₀ p.1) a (hg p.1)).baireMeasurableSet)
  have he : ∀ᶠ z : ValueList in residual ValueList, ∀ l, z ∈ W l :=
    eventually_countable_forall.mpr fun l => residual_of_dense_open (hw l).1 (hw l).2
  obtain ⟨U,B,good⟩ := makeBankWith (Filter.inter_mem he (omitTests m H))
  let D := remaining B 0
  let e := embedding D
  refine ⟨e,range (B.point 0),⟨reservedCantor B 0⟩,
    ⟨lifted D,measurable_lifted D,denote_lifted D⟩,
    fun l s => stock_shape D (fun i => (s i).val), ?_, omitOnBank m H B 0 (fun z hz => (good z hz).2)⟩
  intro j s t eq
  by_cases zero : n j = 0
  · have hst : s = t := by
      apply Function.Embedding.ext
      intro i
      exact Fin.elim0 (zero ▸ i)
    exact congrArg (fun z : Fin (n j) ↪ Xh => g j (z.trans e)) hst
  · let p : P := ⟨j,⟨shape s,pattern_realized s (Nat.pos_of_ne_zero zero)⟩⟩
    have reads (u : Fin (n j) ↪ Xh) (hu : p.2.val = shape u) : g j (u.trans e) = d p := by
      obtain ⟨z,_,hz,hz'⟩ := tagRowsAt B 0 u p.2 hu (fun _ => false)
      exact (answer_of_presents (actual_presents B 0 u p.2 hu _ hz')).symm.trans (read z (good z hz).1 p)
    exact (reads s rfl).trans (reads t eq).symm

end IU311Omit

#print axioms IU311Omit.ordinary_ordinal_tests_and_common_omission
