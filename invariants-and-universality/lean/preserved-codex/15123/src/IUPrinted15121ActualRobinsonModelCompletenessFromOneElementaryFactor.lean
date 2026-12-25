import IUPrinted15123ActualFiniteExistentialProfileDiagram
import Mathlib.ModelTheory.ElementaryMaps

/-! Robinson's elementary-factor mechanism on the unchanged original
operation language. Only one elementary-extension factorization is needed
in the induction on a formula. No infinite elementary chain is assumed
or used in this part of the proof. -/

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v w
noncomputable section

variable {σ : Signature.{v}} (T : σ.actualFirstOrderLanguage.Theory)

def ActualElementaryExtensionFactorization (_universe : Type u) : Prop :=
  ∀ (X Y : Type u) [AlgebraOf σ X] [AlgebraOf σ Y],
    FirstOrder.Language.Theory.Model X T →
    FirstOrder.Language.Theory.Model Y T →
    ∀ (f : Hom σ X Y), Function.Injective f.toFun →
      ∃ (Z : Type u) (aZ : AlgebraOf σ Z),
        @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage Z
          (@actualFirstOrderStructure σ Z aZ) T ∧
        ∃ (g : @Hom σ Y Z _ aZ), Function.Injective g.toFun ∧
          ∃ h : @FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Z
            (inferInstance : σ.actualFirstOrderLanguage.Structure X) (@actualFirstOrderStructure σ Z aZ),
          ∀ x, g.toFun (f.toFun x) = h x

/-- Pointwise formula transport derived from the factorization, not supplied
as a premise. The universal step uses persistent original valuations. -/
theorem actual_realize_boundedFormula_of_elementary_extension_factorization
    (factor : ActualElementaryExtensionFactorization T (PUnit.{u+1}))
    {α : Type w} {n : ℕ} (φ : σ.actualFirstOrderLanguage.BoundedFormula α n) :
    ∀ (X Y : Type u) [AlgebraOf σ X] [AlgebraOf σ Y],
      FirstOrder.Language.Theory.Model X T → FirstOrder.Language.Theory.Model Y T →
      ∀ (f : Hom σ X Y), Function.Injective f.toFun →
      ∀ (a : α→X) (s : Fin n→X), φ.Realize (f.toFun ∘ a) (f.toFun ∘ s) ↔ φ.Realize a s := by
  induction φ with
  | falsum =>
    intro X Y _ _ _ _ _ _ _ _
    rfl
  | equal l r =>
    intro X Y _ _ _ _ f hf a s
    exact (FirstOrder.Language.BoundedFormula.IsAtomic.equal l r).isQF.realize_embedding
      (asProfileLanguageEmbedding f hf)
  | rel r _ =>
    exact Empty.elim r
  | imp φ ψ ihφ ihψ =>
    intro X Y _ _ hX hY f hf a s
    simp only [FirstOrder.Language.BoundedFormula.realize_imp,
      ihφ X Y hX hY f hf a s,ihψ X Y hX hY f hf a s]
  | all φ ih =>
    intro X Y _ _ hX hY f hf a s
    simp only [FirstOrder.Language.BoundedFormula.realize_all]
    constructor
    · intro h x
      apply (ih X Y hX hY f hf a (Fin.snoc s x)).mp
      rw [Fin.comp_snoc]
      exact h (f.toFun x)
    · intro h y
      obtain ⟨Z,aZ,hZ,g,hg,k,hk⟩ := factor X Y hX hY f hf
      let _ : AlgebraOf σ Z := aZ
      have hmap : φ.all.Realize (k ∘ a) (k ∘ s) :=
        (k.map_boundedFormula φ.all a s).mpr h
      have huw := (FirstOrder.Language.BoundedFormula.realize_all.mp hmap) (g.toFun y)
      apply (ih Y Z hY hZ g hg (f.toFun ∘ a) (Fin.snoc (f.toFun ∘ s) y)).mp
      have hA : g.toFun ∘ (f.toFun ∘ a) = k ∘ a := funext fun i => hk (a i)
      have hS : g.toFun ∘ (f.toFun ∘ s) = k ∘ s := funext fun i => hk (s i)
      rw [hA,Fin.comp_snoc,hS]
      exact huw

/-- Every actual original embedding is itself elementary, with the same
underlying function, once the one-step original factor has been produced. -/
def actualElementaryEmbeddingOfFactorization
    (factor : ActualElementaryExtensionFactorization T (PUnit.{u+1}))
    {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]
    (hX : FirstOrder.Language.Theory.Model X T) (hY : FirstOrder.Language.Theory.Model Y T)
    (f : Hom σ X Y) (hf : Function.Injective f.toFun) :
    σ.actualFirstOrderLanguage.ElementaryEmbedding X Y where
  toFun := f.toFun
  map_formula' := by
    intro n φ a
    change FirstOrder.Language.BoundedFormula.Realize φ (f.toFun ∘ a) (default : Fin 0→Y) ↔
      FirstOrder.Language.BoundedFormula.Realize φ a (default : Fin 0→X)
    have heq : f.toFun ∘ (default : Fin 0→X) = (default : Fin 0→Y) := by
      funext i
      exact i.elim0
    rw [←heq]
    exact actual_realize_boundedFormula_of_elementary_extension_factorization T factor φ
      X Y hX hY f hf a default

theorem actualElementaryEmbeddingOfFactorization_apply
    (factor : ActualElementaryExtensionFactorization T (PUnit.{u+1}))
    {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]
    (hX : FirstOrder.Language.Theory.Model X T) (hY : FirstOrder.Language.Theory.Model Y T)
    (f : Hom σ X Y) (hf : Function.Injective f.toFun) (x : X) :
    actualElementaryEmbeddingOfFactorization T factor hX hY f hf x = f.toFun x :=
  rfl

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
