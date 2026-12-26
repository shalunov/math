import IU311UnaryBlocks

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311MarkedBank IU311OrdinalReadout IU311Omit
open IU311NativeList IU311BoardLaw IU311ActualSupport IU311UnaryBlocks
open scoped Classical IU311FiniteSymbols Topology

namespace IU311UnaryTests

def pairTuple {W : Type} (s t : W) (ne : s ≠ t) : Fin 2 ↪ W where
  toFun i := if i=0 then s else t
  inj' i j h := by
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact hi.trans hj.symm
    · exact (ne (by simpa only [ite_eq_left hi,ite_eq_right hj] using h)).elim
    · exact (ne (by simpa only [ite_eq_left hj,ite_eq_right hi] using h.symm)).elim
    · apply Fin.ext
      have il := i.isLt
      have jl := j.isLt
      simp only [Fin.ext_iff,Fin.val_zero] at hi hj
      omega

theorem pairTuple_zero {W : Type} (s t : W) (ne : s ≠ t) : pairTuple s t ne 0 = s := rfl

theorem pairTuple_one {W : Type} (s t : W) (ne : s ≠ t) : pairTuple s t ne 1 = t := rfl

theorem ne_of_nonempty_disjoint {s t : Xh} (hs : s.val.Nonempty) (d : Disjoint s.val t.val) :
    s ≠ t := by
  rintro rfl
  exact (Set.disjoint_left.mp d hs.choose_spec) hs.choose_spec

theorem pair_shape_full {s t : Xh} (hs : s.val.Nonempty) (ht : t.val.Nonempty)
    (d : Disjoint s.val t.val) :
    shape (pairTuple s t (ne_of_nonempty_disjoint hs d)) = univ := by
  let p := pairTuple s t (ne_of_nonempty_disjoint hs d)
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have first : pointColumn (fun i => (p i).val) x = ({0} : Set (Fin 2)) := by
    ext i
    have h : i=0 ∨ i=1 := by
      by_cases q : i=0
      · exact Or.inl q
      · right; apply Fin.ext; simp only [Fin.ext_iff,Fin.val_zero] at q
        have il := i.isLt
        omega
    rcases h with rfl|rfl
    · exact ⟨fun _ => mem_singleton _,fun _ => hx⟩
    · have hn := Set.disjoint_left.mp d hx
      exact ⟨fun v => (hn v).elim,fun he => (by decide : (1 : Fin 2) ≠ 0) he |>.elim⟩
  have second : pointColumn (fun i => (p i).val) y = ({1} : Set (Fin 2)) := by
    ext i
    have h : i=0 ∨ i=1 := by
      by_cases q : i=0
      · exact Or.inl q
      · right; apply Fin.ext; simp only [Fin.ext_iff,Fin.val_zero] at q
        have il := i.isLt
        omega
    rcases h with rfl|rfl
    · have hn := Set.disjoint_right.mp d hy
      exact ⟨fun v => (hn v).elim,fun he => (by decide : (0 : Fin 2) ≠ 1) he |>.elim⟩
    · exact ⟨fun _ => mem_singleton _,fun _ => hy⟩
  have un : (univ : Set (Fin 2)) ∈ shape p := by
    exact mem_insert_of_mem _ ⟨∅,Set.eq_univ_of_forall (fun _ => by simp [meetColumn])⟩
  apply Set.eq_univ_of_forall
  intro A
  have poss : ∀ i : Fin 2, i=0 ∨ i=1 := by
    intro i
    by_cases q : i=0
    · exact Or.inl q
    · right; apply Fin.ext; simp only [Fin.ext_iff,Fin.val_zero] at q
      have il := i.isLt
      omega
  by_cases h0 : (0:Fin 2) ∈ A <;> by_cases h1 : (1:Fin 2) ∈ A
  · have e : A = univ := Set.eq_univ_of_forall (fun i => (poss i).elim (fun e => e.symm ▸ h0) (fun e => e.symm ▸ h1))
    exact e.symm ▸ un
  · have e : A = ({0} : Set (Fin 2)) := Set.ext (fun i => by
      rcases poss i with rfl|rfl <;> simp [h0,h1])
    rw [e,← first]
    exact IU311ShapeExtension.point_belongs_to_shape p x
  · have e : A = ({1} : Set (Fin 2)) := Set.ext (fun i => by
      rcases poss i with rfl|rfl <;> simp [h0,h1])
    rw [e,← second]
    exact IU311ShapeExtension.point_belongs_to_shape p y
  · have e : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun i => (poss i).elim (fun e => e.symm ▸ h0) (fun e => e.symm ▸ h1))
    exact e.symm ▸ mem_insert ∅ _

noncomputable def inclusionRead {n : ℕ} (one : n = 1) (L : ListObservation n) (z : Tuple 2) : Bool :=
  decide ((L.value (unaryTuple one (z 0))).val ⊆ (L.value (unaryTuple one (z 1))).val)

theorem inclusion_readable {n : ℕ} (one : n = 1) (L : ListObservation n) :
    readable (inclusionRead one L) := by
  let liftAt (i : Fin 2) (q : PaddedTuple 2) := L.lift (fun _ => q i)
  have ml (i : Fin 2) : Measurable (liftAt i) :=
    L.borel.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply i)
  let Q (q : PaddedTuple 2) : Prop := CodeSubset (liftAt 0 q) (liftAt 1 q)
  have hQ : MeasurableSet {q | Q q} := codeSubset_borel (ml 0) (ml 1)
  have c : Measurable (fun q => if Q q then (true : Bool) else false) :=
    Measurable.ite hQ measurable_const measurable_const
  have same (q : PaddedTuple 2) (z : Tuple 2) (p : Presents q z) :
      inclusionRead one L z = if Q q then true else false := by
    have a0 : denote (liftAt 0 q) = (L.value (unaryTuple one (z 0))).val := L.computes (fun _ => p 0)
    have a1 : denote (liftAt 1 q) = (L.value (unaryTuple one (z 1))).val := L.computes (fun _ => p 1)
    have iff : Q q ↔ (L.value (unaryTuple one (z 0))).val ⊆ (L.value (unaryTuple one (z 1))).val := by
      change CodeSubset (liftAt 0 q) (liftAt 1 q) ↔ _
      rw [codeSubset_iff,a0,a1]
    unfold inclusionRead
    by_cases h : Q q
    · simp [h,iff.mp h]
    · have no : ¬ (L.value (unaryTuple one (z 0))).val ⊆ (L.value (unaryTuple one (z 1))).val :=
        fun z => h (iff.mpr z)
      exact (decide_eq_false no).trans (ite_eq_right h).symm
  refine ⟨to_countable _,fun d => ?_⟩
  have h : fiberRead (inclusionRead one L) d =
      {q | Valid q} ∩ {q | (if Q q then true else false) = d} := by
    ext q
    constructor
    · rintro ⟨z,p,e⟩
      exact ⟨(valid_iff q).mpr ⟨z,p⟩,(same q z p).symm.trans e⟩
    · rintro ⟨valid,e⟩
      obtain ⟨z,p⟩ := (valid_iff q).mp valid
      exact ⟨z,p,(same q z p).trans e⟩
  rw [h]
  exact valid_borel.inter (measurableSet_eq_fun c measurable_const)

end IU311UnaryTests

#print axioms IU311UnaryTests.pair_shape_full
#print axioms IU311UnaryTests.inclusion_readable

namespace IU311UnaryTests

variable {K : Type} {m : K → ℕ} {H : ∀ k, ListObservation (m k)} {U : ℕ → Set ValueList}

noncomputable def answerOf (B : ActualThreeColumnBank U) (k : K) (one : m k = 1) (s : Xh) : Set Cantor :=
  (H k).value ((unaryTuple one s).trans (embedding (remaining B 0))) |>.val

def UniformInclusion (B : ActualThreeColumnBank U) (H : ∀ k, ListObservation (m k)) : Prop :=
  ∀ k (one : m k = 1) (s t x y : Xh),
    s.val.Nonempty → t.val.Nonempty → x.val.Nonempty → y.val.Nonempty →
    Disjoint s.val t.val → Disjoint x.val y.val →
    (answerOf (H := H) B k one s ⊆ answerOf (H := H) B k one t ↔
      answerOf (H := H) B k one x ⊆ answerOf (H := H) B k one y)

/-- The genuinely Borel comparisons of all unary maps are admitted among
the ordinary ordered tests, on the *same* already verified copy. -/
theorem actual_bank_with_unary_inclusions {J K : Type} [Countable J] [Countable K]
    (n : J → ℕ) (T : J → Type) (d₀ : ∀ j, T j)
    (g : ∀ j, Tuple (n j) → T j) (hg : ∀ j, readable (g j))
    (m : K → ℕ) (H : ∀ k, ListObservation (m k)) :
    ∃ (U : ℕ → Set ValueList) (B : ActualThreeColumnBank U),
      GoodBank m H B ∧ UniformInclusion B H ∧
      (∀ j (s t : Fin (n j) ↪ Xh), shape s = shape t →
        g j (s.trans (embedding (remaining B 0))) = g j (t.trans (embedding (remaining B 0)))) ∧
      (∀ k (s : Fin (m k) ↪ Xh), Disjoint (range (B.point 0))
        ((H k).value (s.trans (embedding (remaining B 0)))).val) := by
  let I := {k : K // m k = 1}
  let ar : J ⊕ I → ℕ := Sum.elim n (fun _ => 2)
  let Ty : J ⊕ I → Type := Sum.elim T (fun _ => Bool)
  let defaultRead (i : J ⊕ I) : Ty i :=
    match i with
    | Sum.inl j => d₀ j
    | Sum.inr _ => false
  let obs (i : J ⊕ I) : Tuple (ar i) → Ty i :=
    match i with
    | Sum.inl j => g j
    | Sum.inr k => inclusionRead k.property (H k.val)
  have reads (i : J ⊕ I) : readable (obs i) := by
    cases i with
    | inl j => exact hg j
    | inr k => exact inclusion_readable k.property (H k.val)
  obtain ⟨U,B,bank,colors,hOmit⟩ := actual_good_bank ar Ty defaultRead obs reads m H
  refine ⟨U,B,bank,?_,fun j => colors (Sum.inl j),hOmit⟩
  intro k one s t x y hs ht hx hy dis dis'
  have e := colors (Sum.inr ⟨k,one⟩)
    (pairTuple s t (ne_of_nonempty_disjoint hs dis))
    (pairTuple x y (ne_of_nonempty_disjoint hx dis'))
    ((pair_shape_full hs ht dis).trans (pair_shape_full hx hy dis').symm)
  change decide (answerOf (H := H) B k one s ⊆ answerOf (H := H) B k one t) =
    decide (answerOf (H := H) B k one x ⊆ answerOf (H := H) B k one y) at e
  exact ⟨fun h => of_decide_eq_true (e.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (e.trans (decide_eq_true h))⟩

end IU311UnaryTests

#print axioms IU311UnaryTests.actual_bank_with_unary_inclusions
