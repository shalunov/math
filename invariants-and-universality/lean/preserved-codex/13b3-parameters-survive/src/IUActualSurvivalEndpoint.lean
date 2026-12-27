import IUActualSurvivalGeneric
import IUActualSurvivalSemantic
import IUActualSurvivalSigned

/-!
# The parameters survive (geo:card-l:force, §13.B.3)

For every transitive ground of the indicated ordinary set-theoretic
fragment and every internal preorder, the same pure membership sentence
holds in the extension by any actual generic filter. Its sharp convention
uses uniformly presented good indiscernibles and complete signed diagrams.
See SetUniverse.sentence_iff_ordinalSharps for the reduction of the ground
hypothesis, and semantic_preservation for the presentation-independent
version with actual blocks.
-/
noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}


open IndiscernibleTerms
open Silver (Code Fits)

/-- Consequences at every accepting input, including independently
proposed signed sets. The two direct systems have set graphs. -/
def Verified (p : Certificate M θ x s) :=
  Uniform M θ p.C ∧
  (∃ F : Selectors x (levels x θ), ∀ γ (hγ : γ < p.c)
      (t : Bank.Test skolemLanguage.{u} (γ+1).ToType),
    ∃ k : ℕ, ∃ (ψ : language.Formula (Fin k)) (v : Fin k → ↥(levels x p.b)),
      Fits (levels x p.c) p.R v ∧
      (Code ψ.not v ∈ s ↔ Code ψ v ∉ s) ∧
      ∀ (e : Fin t.1 → Ordinal.{u}) (_ : StrictMono e) (_ : ∀ i, p.c ≤ e i)
        (he : ∀ i, p.C (e i).toZFSet),
        (Code ψ v ∈ s ↔ p.testAt F hγ t e he) ∧
        (Code ψ.not v ∈ s ↔ ¬ p.testAt F hγ t e he)) ∧
  ∀ D ∈ M, ∀ E ∈ M, InternalWellOrder M D E →
    WellFounded (fun i j : D => ZFSet.pair i.val j.val ∈ E) ∧
    ∃ α < θ, ∃ f : ↥D ≃ α.ToType,
      (∀ i j : D, ZFSet.pair i.val j.val ∈ E ↔ f i < f j) ∧
      (∃ F ∈ M, ZFSet.IsFunc D α.toZFSet F ∧
        ∀ i : D, ∀ z, ZFSet.pair i.val z ∈ F ↔ (f i : Ordinal).toZFSet = z) ∧
      ∃ u : Block p α,
        Direct M x θ p.c p.b p.R s u.letters ∧
        Direct M p.B θ p.c p.b p.R
          (Silver.DiagramSet p.B (levels p.B p.c) p.R (levels p.B p.b)) u.coded ∧
        (∀ i, initialRange u.letters i.val ⊆ levels x (u.index i) ∧
          initialRange u.coded i.val ⊆ levels p.B (u.index i)) ∧
        (∀ (i : Set.Iio α) (t : Expression x θ p.c (Set.Iio α)), Before i.val t →
          (t.eval u.letters).val.IsOrdinal → (t.eval u.letters).val ∈ (u.index i).toZFSet) ∧
        (∀ i (t : Expression x θ p.c (Set.Iio α)) (w : Fin t.arity → ↥(levels x θ)),
          Silver.Align p.C (levels x (u.index i)) (Subtype.val ∘ (u.letters ∘ t.slots))
            (Subtype.val ∘ w) →
          (t.eval u.letters).val ∈ (u.index i).toZFSet → t.eval u.letters = t.fn w) ∧
        (∀ j < p.c, ∀ d, j.toZFSet ∈ initialRange u.letters d ∧
          j.toZFSet ∈ initialRange u.coded d) ∧
        ∀ d, x ∈ initialRange u.coded d

theorem Certificate.verified (p : Certificate M θ x s) (u : Uniform M θ p.C)
    (cov : Ambient.Covered M θ) (hx : x ∈ M) : Verified p := by
  obtain ⟨F⟩ := p.selectors
  exact ⟨u,⟨F,fun _ => p.signed_test F⟩,fun _ hd _ he => p.arbitrary_order cov hx hd he⟩

theorem sharpFormula_verified (W : Ambient.World.{u}) (h : Satisfies W.X) (x s : W.X) :
    @Formula.Realize Silver.membership _ (Silver.memberStructure W.X) _
      sharpFormula.{u} ![x,s] ↔ ∃ p : Certificate W.X W.θ x.val s.val, Verified p := by
  rw [sharpFormula_iff W]
  have all := (sentence_iff W).mp h
  have cov := all.forget.covers (W.ground all) W.tr
  exact ⟨fun ⟨p,u⟩ => ⟨p,p.verified u cov x.prop⟩,fun ⟨p,v⟩ => ⟨p,v.1⟩⟩

variable (Z : SetUniverse M) (P : InternalForcing M) {G : Set P.Conditions}
  (hg : Generic P G) (ground : Satisfies M)

include Z hg ground

theorem ordinals_preserved : ordinals (extension P G) = ordinals M := by
  let W := Z.world (groundTransitive P)
  have h := (sentence_iff W).mp ground
  let V := W.genericExtension h P hg
  apply ZFSet.ext
  intro z
  rw [ordinals,ordinals,ZFSet.mem_sep,ZFSet.mem_sep]
  refine and_congr_left fun hz => ?_
  have e : z.rank.toZFSet ∈ V.X ↔ z.rank.toZFSet ∈ W.X :=
    (V.ord _).trans (W.ord _).symm
  rwa [hz.toZFSet_rank_eq] at e

/-- Every accepting extension candidate admits the actual term tests
and direct systems. No witnessing origin for the candidate is assumed. -/
theorem extension_test (x s : extension P G) :
    @Formula.Realize Silver.membership _ (Silver.memberStructure (extension P G)) _
      sharpFormula.{u} ![x,s] ↔
      ∃ p : Certificate (extension P G) (ordinals M).rank x.val s.val, Verified p := by
  let W := Z.world (groundTransitive P)
  have h := (sentence_iff W).mp ground
  exact sharpFormula_verified (W.genericExtension h P hg) (W.preserve_sentence ground P hg) x s

/-- The signed set can be taken beyond any ordinal in the extension.
The fixed segment on the ordinal-code side contains the generic filter
and the entire transitive closure with its distinguished element. -/
theorem extension_parameter (x : extension P G) (hγ : γ.toZFSet ∈ extension P G) :
    ∃ s : extension P G,
      @Formula.Realize Silver.membership _ (Silver.memberStructure (extension P G)) _
        sharpFormula.{u} ![x,s] ∧
      ∃ p : Certificate (extension P G) (ordinals M).rank x.val s.val,
        Verified p ∧ γ < p.c ∧ Presentation.carrier x.val ∈ levels p.B p.c ∧
        Presentation.carrier x.val ⊆ levels p.B p.c ∧ filterSet P G ∈ levels p.B p.c := by
  let W := Z.world (groundTransitive P)
  have h := (sentence_iff W).mp ground
  let V := W.genericExtension h P hg
  obtain ⟨s,p,u,lo,ht,sub,hg'⟩ :=
    candidate_above P hg (W.ground h) h x.prop ((V.ord _).mp hγ)
  have z := p.verified u (h.forget.extension_covered P hg (W.ground h)) x.prop
  exact ⟨⟨s,p.internal⟩,(extension_test Z P hg ground x _).mpr ⟨p,z⟩,p,z,lo,ht,sub,hg'⟩

omit ground in
/-- The parameters survive. The preorder and filter are arbitrary. -/
theorem geo_card_l_force
    (h : @Sentence.Realize Silver.membership M (Silver.memberStructure M)
      everySetHasASharp.{u}) :
    @Sentence.Realize Silver.membership (extension P G) (Silver.memberStructure (extension P G))
      everySetHasASharp.{u} :=
  (Z.world (groundTransitive P)).preserve_sentence h P hg

end IU.CardinalFoundation.Survival
