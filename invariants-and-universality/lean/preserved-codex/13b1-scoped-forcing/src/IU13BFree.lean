import IU13BStock

namespace IU13B
open scoped Classical
noncomputable section

def Assignment.put (a : Assignment) (x y : C) (free : a.val x = none) : Assignment where
  val z := if z = x then some y else a.val z
  small := by
    apply (a.small.insert x).mono
    intro z hz
    by_cases e : z = x
    · exact Or.inl e
    · exact Or.inr (by simpa [e] using hz)
  fixed z hz := by
    have ne : z ≠ x := by
      rintro rfl
      rw [a.fixed z hz] at free
      contradiction
    simp [ne,a.fixed z hz]

theorem Assignment.put_ext (a : Assignment) (x y : C) (free : a.val x = none) :
    (a.put x y free).Ext a ∧ (a.put x y free).val x = some y := by
  refine ⟨?_,by simp [Assignment.put]⟩
  intro z t k
  have ne : z ≠ x := by
    rintro rfl
    rw [free] at k
    contradiction
  simp [Assignment.put,ne,k]

theorem Assignment.forbidden (a : Assignment) (x : C) (hx : a.val x = none) : ¬E x := by
  intro h
  rw [a.fixed x h] at hx
  contradiction

theorem Assignment.free_off_countable {ι : Type*} (a : Assignment) (x : ι → C)
    (hx : Function.Injective x) : {i | a.val (x i) ≠ none}.Countable :=
  a.small.preimage hx

namespace Internal
open IUActualGroundForcing IU13B.First.Ground ZFSet

theorem put_graph (a : Assignment) (x y : C) (free : a.val x = none) :
    graph (a.put x y free) = insert (pair (tape x) (tape y)) (graph a) := by
  obtain ⟨ext,eq⟩ := a.put_ext x y free
  apply ZFSet.ext
  intro t
  rw [mem_insert_iff]
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := mem_range.mp h
    have k := v.property
    by_cases e : v.val.1 = x
    · rw [e,eq] at k
      rw [e,← Option.some.inj k]
      exact Or.inl rfl
    · exact Or.inr (mem_graph.mpr (by simpa [Assignment.put,e] using k))
  · rintro (rfl | h)
    · exact mem_graph.mpr eq
    · exact graph_ext.mpr ext h

variable {M : Z} {P : InternalForcing M}
  {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}

theorem put_mem {a : Assignment} (ha : a ∈ (stock A B U V).A) {x y : C}
    (hx : tape x ∈ M) (hy : tape y ∈ M) (free : a.val x = none) :
    a.put x y free ∈ (stock A B U V).A := by
  have b := B.checkFragment P
  obtain ⟨hm,he,_⟩ := (A.carrier (graph a)).mp ha
  obtain ⟨h,e⟩ := adjoin_enum P b U (read_separation P B V) hm (b.pair hx hy) he
  change graph (a.put x y free) ∈ P.carrier
  rw [put_graph]
  exact (A.carrier _).mpr ⟨h,e,_,put_graph a x y free⟩

/-- Assign an arbitrary old value off the countable excluded set without
changing either the stem or a single commitment. -/
theorem free_column {p : R} (hp : p ∈ (stock A B U V).pool)
    {x y : C} (hx : tape x ∈ M) (hy : tape y ∈ M) (free : p.a.val x = none) :
    ¬E x ∧ ∃ q ∈ (stock A B U V).pool, q.Ext p ∧ q.b = p.b ∧ q.a.val x = some y := by
  obtain ⟨he,h⟩ := p.a.put_ext x y free
  have dom (z : C) (hz : z ∈ p.b.H) : (p.a.put x y free).val z ≠ none := by
    rw [he z _ (p.data hz)]
    simp
  exact ⟨p.a.forbidden x free, ⟨_,p.b,dom⟩,put_mem (A := A) (B := B) (U := U) (V := V) hp hx hy free,
    ⟨he,Second.ext_refl _ _⟩,rfl,h⟩

/-- A dense set for an old family of prescribed values. The first hypothesis
states that no internally countable assignment covers its entire domain. -/
theorem agreement_dense {ι : Type*} (x y : ι → C)
    (hx : ∀ i, tape (x i) ∈ M) (hy : ∀ i, tape (y i) ∈ M)
    (hlarge : ∀ a ∈ (stock A B U V).A, ∃ i, a.val (x i) = none) :
    (stock A B U V).Dense {p | ∃ i, p.a.val (x i) = some (y i)} := by
  intro p hp
  obtain ⟨i,hi⟩ := hlarge _ hp
  obtain ⟨_,q,hq,e,_,k⟩ := free_column (A := A) (B := B) (U := U) (V := V) hp (hx i) (hy i) hi
  exact ⟨q,hq,e,i,k⟩

end Internal
end
end IU13B
