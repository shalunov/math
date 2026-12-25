import IUChapter4HeadlineFiberTests
import CommonSolutions

open Set Function MeasureTheory Ordinal
open scoped Classical

namespace InvariantsUniversality.EndModel
open Chapter4.Interval Chapter4.FiberTests
open Chapter1.Common (classOf classOf_eq)

universe u v w z x y n p o

/-- The actual whole-cut Borel kernel bank, with the printed singleton
label tasks. Local solvability is for the stated desired relation L,
not changed to the potential F-copy. Nonetheless fixing those labels
on any map forces its entire image into one original E-class. -/
theorem original1873_whole_cut_singleton_labels
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0 < a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type x} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} {V : Type w} {Tgt : V → Type z}
    [∀ i, MeasurableSpace (Tgt i)] [∀ i, Nonempty (Tgt i)]
    (S T : V → Set J) (Q : ∀ i, Chapter1.Relation (Tgt i)) (hQ : ∀ i y, Q i y y)
    (E : Setoid X) (down : Chapter1.Reduces E.r (FS M.L a).rel)
    (j : J → Ordinal.{u}) (hj : CutAdmissible (a := a) M.L S T Q j)
    (whole : Chapter1.cut j Set.univ = a)
    {Z : Type y} [MeasurableSpace Z] (L : Chapter1.Relation Z) :
    ∃ (K : J → Setoid X)
      (A : Chapter1.Common.Problem.{max v n,x,x,p} (fun _ : ULift.{n} J => X)
        (fun i => (K i.down).r) (fun _ => id)),
      (∀ i, MeasurableSet {p : X × X | (K i).r p.1 p.2}) ∧
      (∀ i x y, E.r x y → (K i).r x y) ∧
      Chapter1.satisfiesKernelRules S T Q (fun i => (K i).r) ∧
      A.Local E.r L ∧
      ∀ {W : Type o} (f : W → X),
        (∀ i, ∃ answer : A.Answer i, ∀ w, answer ∈ A.good i (f w)) →
        ∀ p q, E.r (f p) (f q) := by
  let := upgradeStandardBorel X
  have hzero : ResidualCut a M.L S T Q Set.univ = 0 := by
    have h := Chapter1.minResidual_le hj a (univ : Set J)
    change ResidualCut a M.L S T Q Set.univ ≤ Chapter1.tail a (Chapter1.cut j Set.univ) at h
    rw [whole, Chapter1.tail, Ordinal.sub_self] at h
    exact le_antisymm h zero_le
  obtain ⟨K,hK,mK,rule,upper⟩ := actual_conditional_upper hc ha M E.r S T Q hQ down univ
  let K' (i : J) : Setoid X := ⟨K i,hK.equivalence i⟩
  obtain ⟨enc,_,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let label (c : Set X) : Chapter1.Common.Cantor :=
    if h : c.Nonempty then enc h.some else fun _ => false
  let one (_ : ULift.{n} J) (c : Set X) : Set (ULift.{p} Chapter1.Common.Cantor) :=
    {ULift.up (label c)}
  let A : Chapter1.Common.Problem.{max v n,x,x,p} (fun _ : ULift.{n} J => X)
      (fun i => (K' i.down).r) (fun _ => id) :=
    { Answer := fun _ => ULift.{p} Chapter1.Common.Cantor
      carrier := one
      ms := fun _ _ => ⊤
      std := fun i c => by
        let _ : MeasurableSpace (one i c) := ⊤
        let _ : Subsingleton (one i c) :=
          ⟨fun p q => Subtype.ext
            ((Set.mem_singleton_iff.mp p.property).trans (Set.mem_singleton_iff.mp q.property).symm)⟩
        let _ : DiscreteMeasurableSpace (one i c) := ⟨fun _ => trivial⟩
        exact inferInstanceAs (StandardBorelSpace (one i c))
      good := fun i x => one i (classOf (K' i.down).r x)
      nonempty := fun _ _ => singleton_nonempty _
      eligible := fun _ _ => Subset.rfl }
  have localA : A.Local E.r L := by
    intro i f _ y hy
    let d : A.carrier i (classOf (K' i.down).r y) := ⟨ULift.up (label (classOf (K' i.down).r y)),rfl⟩
    refine ⟨fun _ => d,measurable_const,fun _ _ _ => rfl,fun t => ?_⟩
    change d.val ∈ one i (classOf (K' i.down).r (f t))
    rw [(classOf_eq (K' i.down).iseqv (f t) y).mpr (hy t)]
    exact d.property
  refine ⟨K',A,mK,hK.coarser,rule,localA,?_⟩
  intro W f good p q
  have same (i : J) : K i (f p) (f q) := by
    obtain ⟨d,hd⟩ := good (ULift.up i)
    have hp : d = ULift.up (label (classOf (K' i).r (f p))) := Set.mem_singleton_iff.mp (hd p)
    have hq : d = ULift.up (label (classOf (K' i).r (f q))) := Set.mem_singleton_iff.mp (hd q)
    have he : label (classOf (K' i).r (f p)) = label (classOf (K' i).r (f q)) :=
      congrArg ULift.down (hp.symm.trans hq)
    have h₁ : (classOf (K' i).r (f p)).Nonempty := ⟨f p,(K' i).refl _⟩
    have h₂ : (classOf (K' i).r (f q)).Nonempty := ⟨f q,(K' i).refl _⟩
    have hrep : h₁.some = h₂.some :=
      inj (by simpa only [label,dite_eq_left h₁,dite_eq_left h₂] using he)
    have hp' : (K' i).r h₁.some (f p) := h₁.some_mem
    have hq' : (K' i).r h₂.some (f q) := h₂.some_mem
    exact (K' i).trans ((K' i).symm hp') (hrep.symm ▸ hq')
  let H := Chapter1.pointClass (Chapter1.joint K univ) (f p)
  let p' : H := ⟨f p,fun i _ => (K' i).refl _⟩
  let q' : H := ⟨f q,fun i _ => same i⟩
  have ub : Chapter1.Reduces (Chapter1.restrictRel E.r H) Trivial.rel := by
    have m := upper (f p)
    rw [hzero, IntervalCode, ite_eq_left rfl] at m
    exact m
  obtain ⟨r,_,hr⟩ := ub
  exact (hr p' q').mpr trivial

#print axioms original1873_whole_cut_singleton_labels

end InvariantsUniversality.EndModel
