import IUPrinted15123ActualFiniteExistentialProfileDiagram

/-!
Existential closure of the actual mixed residual class is exactly the
disjoint union of existential closure in its maximal profile components.
This is the intrinsic comparison of the actual classes. It supplies no
axiom that they have a companion or that the component cost is known.
-/
namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable {σ : Signature.{v}}

/-- The reflection condition for actual existential formulas, with all
parameters transported by the given actual algebra embedding. Free-variable
sorts of universe zero suffice (each finite formula uses finitely many). -/
def ProfileExistentiallyClosed (C : (D : Type u) → [AlgebraOf σ D] → Prop)
    (G : Type u) [AlgebraOf σ G] : Prop :=
  C G ∧ ∀ (Y : Type u) [AlgebraOf σ Y], C Y →
    ∀ (f : Hom σ G Y), Function.Injective f.toFun →
      ∀ {α : Type} (φ : σ.actualFirstOrderLanguage.Formula α), φ.IsExistential →
        ∀ x : α → G, φ.Realize (f.toFun ∘ x) → φ.Realize x

/-- Adjoin the actual finite coefficient algebra to the same nonempty
residual power; its original nullary operations still occur in the diagram. -/
theorem profile_ec_contains_coefficients (P G : Type u)
    [AlgebraOf σ P] [Finite P] [Finite σ.Op] [AlgebraOf σ G]
    (hG : ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ P D) G) :
    ∃ c : Hom σ P G, Function.Injective c.toFun := by
  obtain ⟨I,hI,f,hf⟩ := hG.1
  let diagonal : Hom σ P (I→P) :=
    { toFun := fun p _ => p, preserves := fun _ _ => rfl }
  have hdiag : Function.Injective diagonal.toFun := by
    intro a b h
    exact congrFun h (Classical.choice hI)
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin P
  let φ := profileDiagramSentence (σ:=σ) P e
  have hφ : φ.IsExistential := profileDiagramSentence_isExistential (σ:=σ) P e
  have hreal : FirstOrder.Language.Sentence.Realize (I→P) φ :=
    (profileDiagramSentence_iff_embedding (σ:=σ) P e (I→P)).mpr ⟨diagonal,hdiag⟩
  have hreal' : FirstOrder.Language.Formula.Realize φ (f.toFun ∘ (default : Empty→G)) := by
    have heq : f.toFun ∘ (default : Empty→G) = (default : Empty→I→P) := by
      funext a
      exact a.elim
    rw [heq]
    exact hreal
  have hpower : IsResidualOf σ P (I→P) :=
    ⟨I,hI,⟨id,fun _ _ => rfl⟩,Function.injective_id⟩
  have hback := hG.2 (I→P) hpower f hf φ hφ (default : Empty→G) hreal'
  exact (profileDiagramSentence_iff_embedding (σ:=σ) P e G).mp hback

variable {m : ℕ} (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)]

theorem mixed_has_maximal_profile {G : Type u} [AlgebraOf σ G]
    (hG : IsMixedResidual (σ:=σ) A G) :
    ∃ q : MaximalProfileClasses (σ:=σ) A, IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) G := by
  obtain ⟨S,hS⟩ := (isMixedResidual_iff_some_profile (σ:=σ) A).mp hG
  let T : OrderedProfile (σ:=σ) A := S
  obtain ⟨q,hq⟩ := everyProfile_below_maximal_class (σ:=σ) A T
  exact ⟨q,residual_trans hS (profile_residual_in_maximal A T q hq)⟩

theorem residual_maximal_is_mixed (q : MaximalProfileClasses (σ:=σ) A)
    {G : Type u} [AlgebraOf σ G] (hG : IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) G) :
    IsMixedResidual (σ:=σ) A G :=
  (isMixedResidual_iff_some_profile (σ:=σ) A).mpr ⟨profileRepresentative (σ:=σ) A q.val,hG⟩

/-- A genuinely mixed extension carrying the actual finite coefficient copy
stays in the original maximal class even when the mixed theory is incomplete. -/
theorem maximal_profile_persists (q : MaximalProfileClasses (σ:=σ) A)
    {Y : Type u} [AlgebraOf σ Y] (hY : IsMixedResidual (σ:=σ) A Y)
    (c : Hom σ (MaximalProfileBase (σ:=σ) A q) Y) (hc : Function.Injective c.toFun) :
    IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) Y := by
  obtain ⟨S,hS⟩ := (isMixedResidual_iff_some_profile (σ:=σ) A).mp hY
  let T : OrderedProfile (σ:=σ) A := S
  let Q := profileRepresentative (σ:=σ) A q.val
  have hcopy : IsResidualOf σ (ProfileProduct (σ:=σ) A T) (ProfileProduct (σ:=σ) A Q) :=
    residual_restrict c hc hS
  have hQT : profileClass (σ:=σ) A Q ≤ profileClass (σ:=σ) A T :=
    (profileClass_le_iff (σ:=σ) A Q T).mpr ((profileDominates_iff_residual (σ:=σ) A Q T).mpr hcopy)
  have hle : q.val ≤ profileClass (σ:=σ) A T := by
    simpa only [Q,profileClass_rep] using hQT
  exact residual_trans hS (profile_residual_in_maximal A T q (q.property hle))

theorem no_embedding_between_distinct_maximal_components
    [Finite σ.Op] {p q : MaximalProfileClasses (σ:=σ) A}
    {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]
    (hx : ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) D) X)
    (hy : IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) Y)
    (f : Hom σ X Y) (hf : Function.Injective f.toFun) : p = q := by
  obtain ⟨c,hc⟩ := profile_ec_contains_coefficients (MaximalProfileBase (σ:=σ) A p) X hx
  let P := profileRepresentative (σ:=σ) A p.val
  let Q := profileRepresentative (σ:=σ) A q.val
  have hr : IsResidualOf σ (ProfileProduct (σ:=σ) A Q) (ProfileProduct (σ:=σ) A P) :=
    residual_restrict (BooleanPower.compose f c) (hf.comp hc) hy
  have hp' : profileClass (σ:=σ) A P ≤ profileClass (σ:=σ) A Q :=
    (profileClass_le_iff (σ:=σ) A P Q).mpr ((profileDominates_iff_residual (σ:=σ) A P Q).mpr hr)
  have hpq : p.val ≤ q.val := by
    simpa only [P,Q,profileClass_rep] using hp'
  apply Subtype.ext
  exact le_antisymm hpq (p.property hpq)

/-- The original class-level necessity and sufficiency on actual models.
No completeness of the mixed class is imposed. In particular no algebra
from one existentially closed component embeds into a different component. -/
theorem mixed_ec_iff_unique_maximal_component [Finite σ.Op]
    (G : Type u) [AlgebraOf σ G] :
    ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) G ↔
      ∃! q : MaximalProfileClasses (σ:=σ) A,
        ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) D) G := by
  constructor
  · intro hG
    obtain ⟨q,hq⟩ := mixed_has_maximal_profile A hG.1
    have hqEC : ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) D) G := by
      refine ⟨hq,?_⟩
      intro Y _ hY f hf α φ hφ x hreal
      exact hG.2 Y (residual_maximal_is_mixed A q hY) f hf φ hφ x hreal
    refine ⟨q,hqEC,?_⟩
    intro p hp
    let e : Hom σ G G := { toFun := id, preserves := fun _ _ => rfl }
    exact no_embedding_between_distinct_maximal_components A hp hq e (fun _ _ h => h)
  · rintro ⟨q,hq,_⟩
    refine ⟨residual_maximal_is_mixed A q hq.1,?_⟩
    intro Y _ hY f hf α φ hφ x hreal
    obtain ⟨c,hc⟩ := profile_ec_contains_coefficients (MaximalProfileBase (σ:=σ) A q) G hq
    have hY' := maximal_profile_persists A q hY (BooleanPower.compose f c) (hf.comp hc)
    exact hq.2 Y hY' f hf φ hφ x hreal

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
