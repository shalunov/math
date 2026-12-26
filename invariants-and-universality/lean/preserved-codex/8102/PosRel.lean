import PosQ
import LNEnumerate
open Set MeasureTheory
namespace FD

variable {X : ℕ → Type} {E : ∀ i, Setoid (X i)} {A B : Set ℕ}

structure CBE (E : ∀ i, Setoid (X i)) [∀ i, MeasurableSpace (X i)] : Prop where
  borel : ∀ i, MeasurableSet {p : X i × X i | (E i).r p.1 p.2}
  ct : ∀ i x, {y | (E i).r x y}.Countable

theorem q_eq {x y : Part X A} :
    q E x = q E y ↔ ∀ i : A, (E i.val).r (x i) (y i) :=
  ⟨fun h i => Quotient.exact (congrFun h i), fun h => funext fun i => Quotient.sound (h i)⟩

theorem q_rest {x y : Part X A} (h : q E x = q E y) (b : B ⊆ A) :
    q E (rest b x) = q E (rest b y) :=
  funext fun i => congrFun h ⟨i.val, b i.property⟩

def Inv (E : ∀ i, Setoid (X i)) (S : Set (Part X A)) :=
  ∀ ⦃x y⦄, q E x = q E y → x ∈ S → y ∈ S

def sat (E : ∀ i, Setoid (X i)) (S : Set (Part X A)) :=
  {x | ∃ y, q E x = q E y ∧ y ∈ S}

theorem inv_sat (S : Set (Part X A)) : Inv E (sat E S) := by
  rintro x y e ⟨z,hz,h⟩
  exact ⟨z,e.symm.trans hz,h⟩

theorem pull_image {S : Set (Part X A)} (h : Inv E S) :
    q E ⁻¹' (q E '' S) = S := by
  ext x
  exact ⟨fun ⟨_,hy,e⟩ => h e hy,fun hx => ⟨x,hx,rfl⟩⟩

variable [∀ i, MeasurableSpace (X i)] [∀ i, TopologicalSpace (X i)]
  [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

theorem CBE.enumerate (b : CBE E) (a : A.Finite) :
    ∃ e : ℕ → Part X A → Part X A, (∀ k, Measurable (e k)) ∧
      ∀ x y, q E x = q E y ↔ ∃ k, e k x = y := by
  let := a.to_subtype
  have hm : MeasurableSet {p : Part X A × Part X A | q E p.1 = q E p.2} := by
    simp only [q_eq, ofPred_forall]
    exact MeasurableSet.iInter fun i => (b.borel i.val).preimage
      (f := fun p : Part X A × Part X A => (p.1 i,p.2 i)) (by fun_prop)
  apply LusinNovikov.exists_total_borel_enumerator hm
  · intro x
    simp only [mem_ofPred_eq, q_eq]
    exact countable_pi (s := fun i : A => {y | (E i.val).r (x i) y}) fun i => b.ct _ _
  · exact fun x => ⟨x,rfl⟩

theorem CBE.sat_borel (b : CBE E) (a : A.Finite) {S : Set (Part X A)}
    (h : MeasurableSet S) : MeasurableSet (sat E S) := by
  obtain ⟨e,hm,he⟩ := b.enumerate a
  have : sat E S = ⋃ k, e k ⁻¹' S := by
    ext x
    simp [sat, he]
  rw [this]
  exact MeasurableSet.iUnion fun k => h.preimage (hm k)

#print axioms q_eq
#print axioms q_rest
#print axioms inv_sat
#print axioms pull_image
#print axioms CBE.enumerate
#print axioms CBE.sat_borel
end FD
