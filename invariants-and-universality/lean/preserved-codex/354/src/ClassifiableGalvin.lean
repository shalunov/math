import ClassifiableOpen
import ClassifiablePullback
import IUGregoryActualGenericBorelHostPins

/-! The perfect homogeneous set argument in Corollary 3.5.4.
Lusin–Souslin gives Borelness of the actual image in the host. -/

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory

theorem cantor_pair_galvin (V : Set ((ℕ → Bool) × (ℕ → Bool))) (m : MeasurableSet V)
    (symm : ∀ x y, x ≠ y → ((x,y) ∈ V ↔ (y,x) ∈ V)) :
    ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ Injective f ∧
      ∃ t : Prop, ∀ x y, x ≠ y → ((f x,f y) ∈ V ↔ t) := by
  obtain ⟨g,cg,ig,U,o,eq⟩ := borel_pair_pullback V m
  have s (x y) (ne : x ≠ y) : (x,y) ∈ U ↔ (y,x) ∈ U :=
    (eq _ _ ne).symm.trans ((symm _ _ (mt (@ig x y) ne)).trans (eq _ _ ne.symm))
  obtain ⟨f,cf,inj,t,all⟩ := open_pair_galvin U o s
  refine ⟨g ∘ f,cg.comp cf,ig.comp inj,t,fun x y ne => ?_⟩
  exact (eq _ _ (mt (@inj x y) ne)).trans (all x y ne)

theorem arrow_via_cantor {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y)
    (e : (ℕ → Bool) → X) (me : Measurable e) (he : ∀ x y, E.r (e x) (e y) ↔ x = y)
    (d : Y → ℕ → Bool) (md : Measurable d) (hd : ∀ x y, F.r x y ↔ d x = d y) :
    BorelHostArrow E F := by
  intro col mc sym _
  let V := {p : (ℕ → Bool) × (ℕ → Bool) | col (e p.1) (e p.2)}
  have m : MeasurableSet V :=
    mc.preimage ((me.comp measurable_fst).prodMk (me.comp measurable_snd))
  obtain ⟨g,cg,inj,t,all⟩ := cantor_pair_galvin V m (fun _ _ _ => sym _ _)
  let f := e ∘ g
  have mf : Measurable f := me.comp cg.measurable
  have exactF (x y) : E.r (f x) (f y) ↔ x = y :=
    (he _ _).trans inj.eq_iff
  have fi : Injective f := fun x y h => (exactF x y).mp (h ▸ E.refl (f x))
  have color (a b) (ne : ¬ E.r (f a) (f b)) : col (f a) (f b) ↔ t :=
    all a b (mt (exactF a b).mpr ne)
  refine ⟨range f,(mf.measurableEmbedding fi).measurableSet_range,?_,f ∘ d,
    mf.comp md,fun _ => mem_range_self _,fun x y => (hd x y).trans (exactF _ _).symm⟩
  by_cases h : t
  · right
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
    exact (color a b ne).mpr h
  · left
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
    exact mt (color a b ne).mp h

theorem cantor_equality_weakly_compact :
    BorelHostArrow (Setoid.ker (id : (ℕ → Bool) → (ℕ → Bool)))
      (Setoid.ker (id : (ℕ → Bool) → (ℕ → Bool))) :=
  arrow_via_cantor _ _ id measurable_id (fun _ _ => Iff.rfl) id measurable_id
    (fun _ _ => Iff.rfl)

#print axioms cantor_pair_galvin
#print axioms arrow_via_cantor
#print axioms cantor_equality_weakly_compact
end InvariantsUniversality.HomogeneousHost
