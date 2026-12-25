import GroundCount

open Set Function Cardinal
open scoped Classical
namespace Pins
universe u x

/-- In the countable case, test membership in each of the ground F-classes.
A single bit real classifies the entire enumerated set of classes. -/
theorem countable_smooth {X : Type x} [MeasurableSpace X] [StandardBorelSpace X]
    {F : Setoid X} (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (h : vCard.{u,x} F ≤ ℵ₀) :
    Countable (Quotient F) ∧
      ∃ f : (ℕ → X) → ℕ → Bool, Measurable f ∧ ∀ a b, (jump F).r a b ↔ f a = f b := by
  obtain ⟨c⟩ := has_catalogue.{u,x} mF
  obtain ⟨e⟩ := c.ground_injection mF
  rw [c.v_eq mF] at h
  let _ : Countable c.I := mk_le_aleph0_iff.mp h
  let _ : Countable (Quotient F) := e.injective.countable
  refine ⟨inferInstance,?_⟩
  rcases isEmpty_or_nonempty X with emp|ne
  · exact ⟨fun _ _ => false,measurable_const,fun a => emp.elim (a 0)⟩
  let _ : Nonempty (Quotient F) := ne.map (Quotient.mk F)
  obtain ⟨q,hq⟩ := exists_surjective_nat (Quotient F)
  let hit (a : ℕ → X) (i : ℕ) := ∃ j, F.r (a j) (q i).out
  let f (a : ℕ → X) (i : ℕ) := decide (hit a i)
  have mf : Measurable f := by
    refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
    have eq : {a : ℕ → X | f a i = true} = ⋃ j, {a | F.r (a j) (q i).out} := by
      ext a
      simp only [f,hit,mem_ofPred_eq,decide_eq_true_eq,mem_iUnion]
    change MeasurableSet {a : ℕ → X | f a i = true}
    rw [eq]
    exact MeasurableSet.iUnion fun j =>
      mF.preimage (f := fun a : ℕ → X => (a j,(q i).out)) ((measurable_pi_apply j).prodMk measurable_const)
  have transfer {a b} (inc : Incl F a b) (i : ℕ) : hit a i → hit b i := by
    rintro ⟨j,hj⟩
    obtain ⟨k,hk⟩ := inc j
    exact ⟨k,F.trans (F.symm hk) hj⟩
  have recover {a b} (eq : f a = f b) : Incl F a b := by
    intro j
    obtain ⟨i,hi⟩ := hq (Quotient.mk F (a j))
    have hx : F.r (a j) (q i).out := Quotient.exact (hi.symm.trans (q i).out_eq.symm)
    have ha : f a i = true := decide_eq_true (show hit a i from ⟨j,hx⟩)
    rw [eq] at ha
    obtain ⟨k,hk⟩ : hit b i := of_decide_eq_true ha
    exact ⟨k,F.trans hx (F.symm hk)⟩
  refine ⟨f,mf,fun a b => ⟨fun h' => ?_,fun eq => ⟨recover eq,recover eq.symm⟩⟩⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [f,decide_eq_true_eq]
  exact ⟨transfer h'.1 i,transfer h'.2 i⟩

end Pins
#print axioms Pins.countable_smooth
