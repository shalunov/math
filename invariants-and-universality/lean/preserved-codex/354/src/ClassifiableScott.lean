import HostScott

/-! The Scott-level step of the perfect transversal argument for §3.5.4.
Countability of the total range of every invariant countable roster forces
each tuple approximation to have a countable collection of types. -/

namespace InvariantsUniversality.HomogeneousHost

open Set Function MeasureTheory Scott
open scoped Classical

private def SmallRosters {X : Type*} [MeasurableSpace X] (F : Setoid X) : Prop :=
  ∀ R : X → ℕ → ℕ → Bool, Measurable R →
    (∀ x y, F.r x y → Set.range (R x) = Set.range (R y)) →
      (Set.range (fun p : X × ℕ => R p.1 p.2)).Countable

section
variable {X : Type*} [MeasurableSpace X] {F : Setoid X}

/-- Index a countable family of tuple tests by the reals giving their truth tables.
Only the *set* of tables at a point has to be invariant under F. -/
private theorem numberTables (small : SmallRosters F)
    {J : Type*} [Countable J] [Nonempty J] (P : X → Word → J → Prop)
    (mP : ∀ u j, MeasurableSet {x | P x u j})
    (inv : ∀ x y, F.r x y → ∀ u, ∃ v, ∀ j, P x u j ↔ P y v j) :
    ∃ f : X → Word → ℕ, (∀ u, Measurable fun x => f x u) ∧
      ∀ x u y v, f x u = f y v ↔ ∀ j, P x u j ↔ P y v j := by
  obtain ⟨probe,onto⟩ := exists_surjective_nat J
  obtain ⟨word,covers⟩ := exists_surjective_nat Word
  let t (x : X) (u : Word) (k : ℕ) := decide (P x u (probe k))
  have mt (u : Word) : Measurable fun x => t x u := by
    refine measurable_pi_iff.mpr fun k => measurable_to_countable' fun b => ?_
    change MeasurableSet {x | t x u k = b}
    cases b
    · simp only [t,decide_eq_false_iff_not]
      exact (mP u (probe k)).compl
    · simp only [t,decide_eq_true_eq]
      exact mP u (probe k)
  have read (x : X) (u : Word) (y : X) (v : Word) :
      t x u = t y v ↔ ∀ j, P x u j ↔ P y v j := by
    constructor
    · intro h j
      obtain ⟨k,rfl⟩ := onto j
      have e := congrFun h k
      simpa only [t,decide_eq_true_eq] using (show t x u k = true ↔ t y v k = true by rw [e])
    · intro h
      funext k
      exact Bool.eq_iff_iff.mpr (by simp only [t,decide_eq_true_eq,h])
  let R (x : X) (n : ℕ) := t x (word n)
  have sub (x y : X) (h : F.r x y) : range (R x) ⊆ range (R y) := by
    rintro _ ⟨n,rfl⟩
    obtain ⟨v,hv⟩ := inv x y h (word n)
    obtain ⟨m,rfl⟩ := covers v
    exact ⟨m,((read _ _ _ _).mpr hv).symm⟩
  let S := range (fun p : X × ℕ => R p.1 p.2)
  have hc : S.Countable := small R (measurable_pi_iff.mpr fun n => mt (word n))
    (fun x y h => Subset.antisymm (sub _ _ h) (sub _ _ (F.symm h)))
  let _ : Countable S := hc.to_subtype
  obtain ⟨code,inj⟩ := exists_injective_nat S
  have mem (x : X) (u : Word) : t x u ∈ S := by
    obtain ⟨n,rfl⟩ := covers u
    exact ⟨(x,n),rfl⟩
  refine ⟨fun x u => code ⟨t x u,mem x u⟩, fun u =>
    (measurable_of_countable code).comp ((mt u).subtype_mk), fun x u y v => ?_⟩
  rw [inj.eq_iff, Subtype.mk.injEq, read]

variable {I : Type*} [LinearOrder I] [WellFoundedLT I] [Countable I]
    {M : X → Diagram}

/-- At level i record the atomic tests and, at every earlier level,
which tuple types occur among the one-point extensions. -/
private theorem numberApprox (small : SmallRosters F) (m : Measurable M)
    (respect : ∀ x y, F.r x y → ∀ i : I, leLayer M i x y) (i : I) :
    ∃ f : X → Word → ℕ, (∀ u, Measurable fun x => f x u) ∧
      ∀ x u y v, f x u = f y v ↔ Approx i (M x) u (M y) v := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    choose f mf hf using fun j : Set.Iio i => ih j.val j.property
    let P (x : X) (u : Word) : Probe ⊕ (Set.Iio i × ℕ) → Prop
      | .inl z => test (M x) u z
      | .inr (j,k) => ∃ a : ℕ, f j x (a :: u) = k
    have mP (u : Word) (z) : MeasurableSet {x | P x u z} := by
      rcases z with z | ⟨j,k⟩
      · exact test_borel m u z
      · exact exB fun a => (mf j (a :: u)) (measurableSet_singleton k)
    have read (x : X) (u : Word) (y : X) (v : Word) :
        (∀ z, P x u z ↔ P y v z) ↔ Approx i (M x) u (M y) v := by
      rw [approx_eq]
      constructor
      · intro h
        refine ⟨fun z => h (.inl z),fun j => ⟨fun a => ?_,fun b => ?_⟩⟩
        · obtain ⟨b,hb⟩ := (h (.inr (j,f j x (a :: u)))).mp ⟨a,rfl⟩
          exact ⟨b,(hf j _ _ _ _).mp hb.symm⟩
        · obtain ⟨a,ha⟩ := (h (.inr (j,f j y (b :: v)))).mpr ⟨b,rfl⟩
          exact ⟨a,(hf j _ _ _ _).mp ha⟩
      · rintro ⟨atom,ext⟩ (z | ⟨j,k⟩)
        · exact atom z
        · constructor
          · rintro ⟨a,ha⟩
            obtain ⟨b,hb⟩ := (ext j).1 a
            exact ⟨b,((hf j _ _ _ _).mpr hb).symm.trans ha⟩
          · rintro ⟨b,hb⟩
            obtain ⟨a,ha⟩ := (ext j).2 b
            exact ⟨a,((hf j _ _ _ _).mpr ha).trans hb⟩
    obtain ⟨g,mg,hg⟩ := numberTables small P mP (by
      intro x y h u
      obtain ⟨v,hv⟩ := respect x y h i u
      exact ⟨v,(read x u y v).mpr hv⟩)
    exact ⟨g,mg,fun x u y v => (hg x u y v).trans (read x u y v)⟩

end

/-- All the layers together determine the original quotient. The test
whose bit is (i,k) asks whether the level-i code k occurs anywhere. -/
theorem countable_of_invariant_rosters {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (cls : Scott.Classifiable F)
    (small : ∀ R : X → ℕ → ℕ → Bool, Measurable R →
      (∀ x y, F.r x y → Set.range (R x) = Set.range (R y)) →
      (Set.range (fun p : X × ℕ => R p.1 p.2)).Countable) : Countable (Quotient F) := by
  obtain ⟨M,m,c⟩ := cls
  obtain ⟨κ,count,wf,eq⟩ := layers F mF m c
  choose f mf hf using numberApprox (F:=F) small m
    (fun x y h (i : WithTop κ) => ((eq x y).mp h i).1)
  let P (x : X) (_ : Word) (z : WithTop κ × ℕ) := ∃ u : Word, f z.1 x u = z.2
  have mP (u : Word) (z) : MeasurableSet {x | P x u z} :=
    exB fun v => (mf z.1 v) (measurableSet_singleton z.2)
  have sub (x y : X) (h : F.r x y) (z) : P x [] z → P y [] z := by
    rintro ⟨u,hu⟩
    obtain ⟨v,hv⟩ := ((eq x y).mp h z.1).1 u
    exact ⟨v,((hf z.1 _ _ _ _).mpr hv).symm.trans hu⟩
  obtain ⟨g,_,hg⟩ := numberTables (F:=F) small P mP (fun x y h _ =>
    ⟨[],fun z => ⟨sub x y h z,sub y x (F.symm h) z⟩⟩)
  have le (x y : X) (e : g x [] = g y []) (i : WithTop κ) : leLayer M i x y := by
    intro u
    obtain ⟨v,hv⟩ := ((hg x [] y []).mp e (i,f i x u)).mp ⟨u,rfl⟩
    exact ⟨v,(hf i _ _ _ _).mp hv.symm⟩
  apply Function.Injective.countable (f := fun q : Quotient F => g q.out [])
  intro a b h
  exact Quotient.out_equiv_out.mp ((eq _ _).mpr fun i => ⟨le _ _ h i,le _ _ h.symm i⟩)

#print axioms countable_of_invariant_rosters

end InvariantsUniversality.HomogeneousHost
