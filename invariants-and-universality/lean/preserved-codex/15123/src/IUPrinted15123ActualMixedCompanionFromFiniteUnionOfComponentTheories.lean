import IUPrinted15123ActualMixedExistentialClosureIsDisjointMaximalComponents

/-! Finite union of independently axiomatized components in the same
original operation language. This derives the mixed axiom theory from the
actual component theories, and never assumes that the mixed theory is
complete. Existence of the component theories remains the Burris input. -/

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v w

noncomputable section

variable {L : FirstOrder.Language.{v,0}} {I : Type w} [Finite I]

/-- One disjunction for every choice of one axiom per actual component.
The index may even be empty: then the chosen disjunction is false. -/
def finiteComponentUnionTheory (T : I → L.Theory) : L.Theory :=
  {φ | ∃ p : I → L.Sentence, (∀ i,p i ∈ T i) ∧ φ = FirstOrder.Language.Formula.iSup p}

theorem model_finiteComponentUnionTheory_iff (T : I → L.Theory)
    (X : Type u) [L.Structure X] :
    FirstOrder.Language.Theory.Model X (finiteComponentUnionTheory T) ↔
      ∃ i, FirstOrder.Language.Theory.Model X (T i) := by
  classical
  constructor
  · intro h
    by_contra hn
    have miss (i : I) : ∃ φ ∈ T i, ¬ FirstOrder.Language.Sentence.Realize X φ := by
      by_contra hm
      apply hn
      refine ⟨i,⟨?_⟩⟩
      intro φ hφ
      by_contra hr
      exact hm ⟨φ,hφ,hr⟩
    let p (i : I) : L.Sentence := Classical.choose (miss i)
    have hp (i : I) : p i ∈ T i ∧ ¬ FirstOrder.Language.Sentence.Realize X (p i) :=
      Classical.choose_spec (miss i)
    have hread := h.realize_of_mem (FirstOrder.Language.Formula.iSup p) ⟨p,fun i=>(hp i).1,rfl⟩
    change FirstOrder.Language.Formula.Realize (FirstOrder.Language.Formula.iSup p)
      (default : Empty → X) at hread
    obtain ⟨i,hi⟩ := FirstOrder.Language.Formula.realize_iSup.mp hread
    exact (hp i).2 hi
  · rintro ⟨i,hi⟩
    refine ⟨?_⟩
    intro φ hφ
    obtain ⟨p,hp,rfl⟩ := hφ
    change FirstOrder.Language.Formula.Realize (FirstOrder.Language.Formula.iSup p)
      (default : Empty→X)
    exact FirstOrder.Language.Formula.realize_iSup.mpr ⟨i,hi.realize_of_mem _ (hp i)⟩

variable {σ : Signature.{v}} {m : ℕ}
variable (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)]

theorem actualMaximalProfileClasses_finite : Finite (MaximalProfileClasses (σ:=σ) A) := by
  let _ : Finite (ProfileClasses (σ:=σ) A) := Finite.of_surjective (profileClass (σ:=σ) A)
    (fun p => ⟨profileRepresentative (σ:=σ) A p,profileClass_rep (σ:=σ) A p⟩)
  infer_instance

def actualMixedCompanionOfComponentTheories
    (T : MaximalProfileClasses (σ:=σ) A → σ.actualFirstOrderLanguage.Theory) : σ.actualFirstOrderLanguage.Theory :=
  let _ : Finite (MaximalProfileClasses (σ:=σ) A) := actualMaximalProfileClasses_finite A
  finiteComponentUnionTheory T

theorem actualMixedCompanionOfComponentTheories_models_iff_ec [Finite σ.Op]
    (T : MaximalProfileClasses (σ:=σ) A → σ.actualFirstOrderLanguage.Theory)
    (hT : ∀ (q : MaximalProfileClasses (σ:=σ) A) (X : Type u) [AlgebraOf σ X],
      FirstOrder.Language.Theory.Model X (T q) ↔
        ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) D) X)
    (X : Type u) [AlgebraOf σ X] :
    FirstOrder.Language.Theory.Model X (actualMixedCompanionOfComponentTheories A T) ↔
      ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) X := by
  let _ : Finite (MaximalProfileClasses (σ:=σ) A) := actualMaximalProfileClasses_finite A
  rw [actualMixedCompanionOfComponentTheories, model_finiteComponentUnionTheory_iff]
  constructor
  · rintro ⟨p,hp⟩
    have hP := (hT p X).mp hp
    apply (mixed_ec_iff_unique_maximal_component A X).mpr
    refine ⟨p,hP,?_⟩
    intro q hQ
    let e : Hom σ X X := { toFun := id, preserves := fun _ _ => rfl }
    exact no_embedding_between_distinct_maximal_components A hQ hP.1 e (fun _ _ h => h)
  · intro hX
    obtain ⟨p,hp,_⟩ := (mixed_ec_iff_unique_maximal_component A X).mp hX
    exact ⟨p,(hT p X).mpr hp⟩

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
