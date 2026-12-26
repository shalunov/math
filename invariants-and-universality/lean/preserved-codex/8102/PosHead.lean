import PosContinue
import PosCover
open Set
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {D : Small X} {E : ∀ i, Setoid (X i)} {h : ℕ}

def Inner (D : Small X) (S : Set (Part X univ)) : Prop :=
  ∃ W : ℕ → Set (Part X univ), (∀ i, IsGδ (W i) ∧ W i ⊆ S) ∧ D.N univ (S \ ⋃ i, W i)

def Fixed (D : Small X) (E : ∀ i, Setoid (X i)) (h : ℕ) (R : Set (Q E univ)) :=
  ∀ r : Part X (Iio h), D.N (Ici h) {t | q E ((splitAtN X h).symm (r,t)) ∈ R}

theorem fixed_union {ι : Type} [Countable ι] {R : ι → Set (Q E univ)}
    (a : ∀ i, Fixed D E h (R i)) : Fixed D E h (⋃ i, R i) := by
  intro r
  refine D.mono (T := ⋃ i, {t | q E ((splitAtN X h).symm (r,t)) ∈ R i}) ?_
    (D.union fun i => a i r)
  intro t ht
  change q E ((splitAtN X h).symm (r,t)) ∈ ⋃ i, R i at ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  exact mem_iUnion.mpr ⟨i,hi⟩

/-- One side of the separation, using the failures for its own witnesses. -/
structure Side (D : Small X) (E : ∀ i, Setoid (X i)) (h : ℕ)
    (S : Set (Q E univ)) (H : Set (Q E (Iio h))) (R : Set (Q E univ)) : Prop where
  borel : MeasurableSet (q E ⁻¹' H)
  errors : Cover D E R
  fixed : Fixed D E h R
  sound : ∀ u, u ∉ R → proj E h u ∈ H → u ∈ S
  misses : D.N univ ((q E ⁻¹' S) \ pre h ⁻¹' (q E ⁻¹' H))

variable [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

theorem witness (b : CBE E) (er : ∀ i ≥ h, Erg D E {i})
    {W : Set (Part X univ)} (hw : IsGδ W) :
    ∃ R : Set (Q E univ), Cover D E R ∧ Fixed D E h R ∧
      ∀ u, u ∉ R → proj E h u ∈ q E '' Good D W h → ∃ x ∈ W, q E x = u := by
  obtain ⟨O,ho,hd,he⟩ := decreasing hw
  refine ⟨Errors D E h W O, Cover.iUnion ?_, fixed_union ?_, continuing ho hd he⟩
  · intro i
    obtain ⟨hm,hz,_⟩ := failure b er hw.measurableSet (O i.val.1) i.property.1 i.property.2
    exact Cyl.cover ⟨i.val.2,_,hm,hz,rfl⟩
  · exact fun i => (failure b er hw.measurableSet (O i.val.1) i.property.1 i.property.2).2.2

theorem head_side (b : CBE E) (er : ∀ i ≥ h, Erg D E {i})
    {S : Set (Q E univ)} (hs : Inner D (q E ⁻¹' S)) :
    ∃ H R, Side D E h S H R := by
  obtain ⟨W,hw,hz⟩ := hs
  choose R hc hf hy using fun i => witness b er (hw i).1
  let H := ⋃ i, q E '' Good D (W i) h
  have hb : MeasurableSet (q E ⁻¹' H) := by
    unfold H
    rw [preimage_iUnion]
    apply MeasurableSet.iUnion
    intro i
    have he : q E ⁻¹' (q E '' Good D (W i) h) = sat E (Good D (W i) h) := by
      ext x
      exact ⟨fun ⟨y,hy,e⟩ => ⟨y,e.symm,hy⟩,fun ⟨y,e,hy⟩ => ⟨y,hy,e.symm⟩⟩
    rw [he]
    exact b.sat_borel (finite_Iio h) (good_test D (hw i).1.measurableSet h).1
  refine ⟨H, ⋃ i, R i, hb, Cover.iUnion hc, fixed_union hf, ?_, ?_⟩
  · intro u hu hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    obtain ⟨x,hx,rfl⟩ := hy i u (fun a => hu (mem_iUnion.mpr ⟨i,a⟩)) hi
    exact (hw i).2 hx
  · let M := pre h ⁻¹' (q E ⁻¹' H)
    have hm : MeasurableSet M := hb.preimage (f := pre h) (by unfold pre rest; fun_prop)
    have hmiss (i : ℕ) : D.N univ (W i \ M) := by
      have hwm : MeasurableSet (W i \ M) := (hw i).1.measurableSet.inter hm.compl
      apply (good_test D hwm h).2.mpr
      refine D.mono ?_ (D.empty _)
      intro r hr
      have g : r ∈ Good D (W i) h := fun hn => hr (D.mono (fun _ ht => ht.1) hn)
      apply False.elim
      apply hr
      refine D.mono ?_ (D.empty _)
      intro t ht
      apply False.elim
      apply ht.2
      have e : pre h ((splitAtN X h).symm (r,t)) = r :=
        congrArg Prod.fst ((splitAtN X h).apply_symm_apply (r,t))
      change q E (pre h _) ∈ H
      rw [e]
      exact mem_iUnion.mpr ⟨i,r,g,rfl⟩
    apply D.mono _ (D.pair hz (D.union hmiss))
    rintro x ⟨hx,hx'⟩
    by_cases hxw : x ∈ ⋃ i, W i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hxw
      exact Or.inr (mem_iUnion.mpr ⟨i,hi,hx'⟩)
    · exact Or.inl ⟨hx,hxw⟩

#print axioms fixed_union
#print axioms witness
#print axioms head_side
end FD
