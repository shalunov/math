import IUPrimeExtensionRelabel

open Set Function MeasureTheory MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

def extendedRelation {X : Type*} (e : X→Cantor) (E : X→X→Prop) (a b : Cantor) : Prop :=
  (∃ x y,E x y ∧ e x=a ∧ e y=b) ∨ (a=b ∧ a∉range e)

theorem extendedRelation_measurable {X : Type*} [MeasurableSpace X] {e : X→Cantor}
    (he : MeasurableEmbedding e) {E : X→X→Prop} (hE : MeasurableSet {p : X×X | E p.1 p.2}) :
    MeasurableSet {p : Cantor×Cantor | extendedRelation e E p.1 p.2} := by
  have eq : {p : Cantor×Cantor | extendedRelation e E p.1 p.2} =
      Prod.map e e '' {p : X×X | E p.1 p.2} ∪
      ({p : Cantor×Cantor | p.1=p.2} ∩ Prod.fst ⁻¹' (range e)ᶜ) := by
    ext p
    constructor
    · rintro (⟨x,y,h,hx,hy⟩|h)
      · exact Or.inl ⟨(x,y),h,Prod.ext hx hy⟩
      · exact Or.inr h
    · rintro (⟨⟨x,y⟩,h,he⟩|h)
      · exact Or.inl ⟨x,y,h,congrArg Prod.fst he,congrArg Prod.snd he⟩
      · exact Or.inr h
  rw [eq]
  exact ((he.prodMap he).measurableSet_image.mpr hE).union
    (((measurable_fst : Measurable (Prod.fst : Cantor×Cantor → Cantor)).eq measurable_snd).setOf.inter
      (measurable_fst he.measurableSet_range.compl))

theorem extendedRelation_refl {X : Type*} (e : X→Cantor) (E : X→X→Prop)
    (h : ∀ x,E x x) (a : Cantor) : extendedRelation e E a a := by
  by_cases ha : a ∈ range e
  · obtain ⟨x,rfl⟩ := ha
    exact Or.inl ⟨x,x,h x,rfl,rfl⟩
  · exact Or.inr ⟨rfl,ha⟩

theorem extendedRelation_symm {X : Type*} (e : X→Cantor) (E : X→X→Prop)
    (h : ∀ x y,E x y→E y x) (a b : Cantor) :
    extendedRelation e E a b → extendedRelation e E b a := by
  rintro (⟨x,y,hxy,hx,hy⟩|⟨rfl,hn⟩)
  · exact Or.inl ⟨y,x,h _ _ hxy,hy,hx⟩
  · exact Or.inr ⟨rfl,hn⟩

theorem extendedRelation_trans {X : Type*} {e : X→Cantor} (he : Injective e) (E : X→X→Prop)
    (h : ∀ x y z,E x y→E y z→E x z) (a b c : Cantor) :
    extendedRelation e E a b → extendedRelation e E b c → extendedRelation e E a c := by
  rintro (⟨x,y,hxy,hx,hy⟩|⟨rfl,_⟩) hbc
  · rcases hbc with ⟨u,v,huv,hu,hv⟩|⟨rfl,_⟩
    · obtain rfl : u=y := he (hu.trans hy.symm)
      exact Or.inl ⟨x,v,h _ _ _ hxy huv,hx,hv⟩
    · exact Or.inl ⟨x,y,hxy,hx,hy⟩
  · exact hbc

theorem extendedRelation_read {X : Type*} {e : X→Cantor} (he : Injective e) (E : X→X→Prop)
    (x y : X) : extendedRelation e E (e x) (e y) ↔ E x y := by
  constructor
  · rintro (⟨u,v,huv,hu,hv⟩|⟨_,hn⟩)
    · obtain rfl : u=x := he hu
      obtain rfl : v=y := he hv
      exact huv
    · exact False.elim (hn (mem_range_self _))
  · exact fun h=>Or.inl ⟨x,y,h,rfl,rfl⟩

/-- Absolute inner-ideal construction of printed Theorem 4.9.2.
In particular no analytic completeness or reflection theorem is assumed. -/
theorem standard_borel_equivalence_reduces_to_proper_ideal
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] (E : X→X→Prop)
    (hE : MeasurableSet {p : X×X | E p.1 p.2})
    (hrefl : ∀ x,E x x) (hsymm : ∀ x y,E x y→E y x)
    (htrans : ∀ x y z,E x y→E y z→E x z) :
    ∃ (J : BitIdeal ℕ) (f : X→Cantor),J.Proper ∧ J.ContainsFinite ∧ J.Borel ∧
      Measurable f ∧ ∀ x y,J.Rel (f x) (f y) ↔ E x y := by
  obtain ⟨e,me,he⟩ := measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨J,g,mJ,cg,hg⟩ :=
    cantor_borel_equivalence_reduces_to_borel_ideal
      (extendedRelation_measurable (me.measurableEmbedding he) hE)
      (extendedRelation_refl e E hrefl) (extendedRelation_symm e E hsymm)
      (extendedRelation_trans he E htrans)
  let : Nonempty PrimeAddress := ⟨⟨0,Fin.elim0,fun _=>0⟩⟩
  obtain ⟨d,hd⟩ := exists_surjective_nat PrimeAddress
  let K := reservedRelabel d J
  let f : X→Cantor := replicateBlock ∘ reservedTape d ∘ g ∘ e
  refine ⟨thickenIdeal K,f,thickenIdeal_proper (reservedRelabel_proper d J),
    thickenIdeal_containsFinite K,thickenIdeal_borel (reservedRelabel_borel mJ),?_,?_⟩
  · exact continuous_replicateBlock.measurable.comp
      ((continuous_reservedTape d).measurable.comp (cg.measurable.comp me))
  · intro x y
    exact (thickenIdeal_replicate K _ _).trans ((reservedRelabel_equiv hd J _ _).trans
      ((hg (e x) (e y)).trans (extendedRelation_read he E x y)))

end InvariantsUniversality.PrimeExtension
