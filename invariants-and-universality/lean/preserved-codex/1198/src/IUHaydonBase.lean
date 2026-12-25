import IUHaydonChain

/-! Construction of the actual input space and its law before each split. -/

open Set MeasureTheory TopologicalSpace
namespace Haydon
noncomputable section

abbrev Calendar := (Index × BorelCode) ↪ Index

variable {i : Index} (V : Iio i → Node)

structure IsBase (s : Stage) (q : ∀ a, C(s.X,(V a).out.X)) : Prop where
  start : IsEmpty (Iio i) → s = Stage.cantor
  onto : ∀ a, Function.Surjective (q a)
  push : ∀ a, s.μ.map (q a) = (V a).out.μ
  comp : ∀ a b, a < b → ∀ x, link a.val (V a) (V b) (q b x) = q a x
  sep : Nonempty (Iio i) → ∀ x y, (∀ a, q a x = q a y) → x = y

theorem make_base (hV : Coherent Subtype.val V) :
    ∃ (s : Stage) (q : ∀ a, C(s.X,(V a).out.X)), IsBase V s q := by
  classical
  cases isEmpty_or_nonempty (Iio i) with
  | inl h =>
    exact ⟨Stage.cantor, isEmptyElim, fun _ => rfl, isEmptyElim, isEmptyElim,
      isEmptyElim, fun he => isEmptyElim (Classical.choice he)⟩
  | inr h =>
    let p := bond Subtype.val V
    let _ : SecondCountableTopology (∀ a, (V a).out.X) := inferInstance
    let _ : SecondCountableTopology (Limit p) := Topology.IsInducing.subtypeVal.secondCountableTopology
    let : MeasurableSpace (Limit p) := borel _
    let : BorelSpace (Limit p) := ⟨rfl⟩
    obtain ⟨ν,⟨hp,_,hm⟩,_⟩ := hV.law
    let a := Classical.arbitrary (Iio i)
    let s : Stage :=
      { X := Limit p
        μ := ν
        root := (V a).out.root.comp (proj p a)
        rootLaw := by
          change ν.map ((V a).out.root ∘ proj p a) = _
          rw [← Measure.map_map (V a).out.root.continuous.measurable
            (proj p a).continuous.measurable, hm a, (V a).out.rootLaw] }
    refine ⟨s, proj p, fun he => (he.false a).elim,
      proj_surjective p (bond_self _ _) hV.trans hV.surj, hm, ?_, ?_⟩
    · intro u v huv x
      rw [← bond_lt Subtype.val V huv]
      exact x.property u v huv.le
    · exact fun _ x y he => Subtype.ext (funext he)

variable (c : Calendar) (s : Stage) (q : ∀ a, C(s.X,(V a).out.X))

def Avoid (F : Set s.X) : Prop :=
  ∀ a (E : Set (V a).out.X) (hm : MeasurableSet E), (V a).out.μ E = 0 →
    c (a.val,(V a).out.code ⟨E,hm⟩) ≤ i → Disjoint F (q a ⁻¹' E)

theorem choose_closed (hb : IsBase V s q) :
    ∃ F : Set s.X, IsClosed F ∧ IsNowhereDense F ∧ 3/4 ≤ s.μ F ∧ Avoid V c s q F := by
  let R := Σ a : Iio i, {E : Set (V a).out.X // MeasurableSet E ∧ (V a).out.μ E = 0}
  let key : R → Index × BorelCode := fun r =>
    (r.1.val, (V r.1).out.code ⟨r.2.val, r.2.property.1⟩)
  have inj : Function.Injective key := by
    rintro ⟨a, E⟩ ⟨b, G⟩ he
    have hab : a = b := Subtype.ext (congrArg Prod.fst he)
    subst b
    have hEG : E = G := Subtype.ext (Subtype.mk.inj ((V a).out.code.injective
      (show (V a).out.code ⟨E.val,E.property.1⟩ = (V a).out.code ⟨G.val,G.property.1⟩
        from congrArg Prod.snd he)))
    rw [hEG]
  let D := {r : R // c (key r) ≤ i}
  let := countable_calendar c i
  let : Countable D := Function.Injective.countable
    (f := fun r : D => (⟨key r.1, r.2⟩ : {z : Index × BorelCode // c z ≤ i}))
    (fun _ _ he => Subtype.ext (inj (Subtype.mk.inj he)))
  let N (d : D) := q d.1.1 ⁻¹' d.1.2.val
  have null (d : D) : s.μ (N d) = 0 := by
    unfold N
    rw [← Measure.map_apply (q d.1.1).continuous.measurable d.1.2.property.1, hb.push]
    exact d.1.2.property.2
  obtain ⟨F,hf,ht,hm,ha⟩ := exists_closed_avoiding s.μ N null
  exact ⟨F,hf,ht,hm,fun a E he hz hd => ha ⟨⟨a,E,he,hz⟩,hd⟩⟩

#print axioms make_base
#print axioms choose_closed
end
end Haydon
