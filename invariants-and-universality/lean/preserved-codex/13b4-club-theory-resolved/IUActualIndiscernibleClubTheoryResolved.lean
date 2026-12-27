import IUActualIndiscernibleClubTheory
import IUActualRelativeCoherentOrder

/-!
# The club theory with its relative graph and order discharged

Invariants and Universality, §13.B.4. For the bounded ordinal track returned
by ClubTheory, apply the graph and well-order theorems to that same track
and bound. The decoded predicate retains its original reflection clauses.
-/

namespace IU.CardinalFoundation
open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside
open IndiscernibleClub
open scoped Ordinal Cardinal
universe u
noncomputable section

/-- The original ClubTheory witnesses with the Skolem conclusion available
directly for the coding predicate on its level at κ. -/
theorem IUActualIndiscernibleClubTheoryResolved
    {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Cardinal.{u}}
    (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord) (x : V κ) :
    ∃ (T : ZFSet.{u}) (_ : T ∈ V κ), T.IsTransitive ∧ x.val ∈ T ∧
      (∀ Y : ZFSet.{u}, Y.IsTransitive → x.val ∈ Y → T ⊆ Y) ∧
      ∃ (γ : Ordinal.{u}) (hg : γ < κ.ord), γ = T.card.ord ∧
      ∃ (e : γ.ToType ≃ ↥T) (r : γ.ToType) (D : γ.ToType → γ.ToType → Prop),
        (e r).val = x.val ∧ (∀ i j, D i j ↔ (e i).val ∈ (e j).val) ∧
        (∀ y : V κ, Holds κ rootFormula
          ![⟨_,ord_mem hg⟩,⟨_,ordRelation_mem hκ hg D⟩,⟨_,position_mem hg r⟩,y] ↔ y = x) ∧
      ∃ (A : ZFSet.{u}) (δ : Ordinal.{u}) (hδ : δ < κ.ord) (hA : A ∈ V κ),
        A = ordinalTrack D r ∧ δ = tag (γ * γ) γ ∧ A ⊆ δ.toZFSet ∧
        Club κ (reflecting level x.val κ) ∧
        (∀ b ∈ reflecting level x.val κ,
          Elementary x.val (level x.val b) x.val (level x.val κ.ord) ∧
          ∃ (s : level x.val b ⊆ level x.val κ.ord) (hd : level x.val b ∈ V κ),
          ∀ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
            (v : Fin m → ↥(level x.val b)) (w : Fin k → ↥(level x.val b)),
            Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd φ v w) ↔
              @BoundedFormula.Realize language _ (structureOn x.val (level x.val κ.ord)) _ _ φ
                (inclusion s ∘ v) (inclusion s ∘ w)) ∧
        (∀ β < κ.ord, ordinalTheory κ x.val (level x.val κ.ord) β ∈ V κ ∧
          ∀ q : Query β,
            (testCode β q.asTest ∈ ordinalTheory κ x.val (level x.val κ.ord) β ↔
              q.stages level hκ hg hA x) ∧
            (q.stages level hκ hg hA x ↔ q.full κ x.val (level x.val κ.ord)) ∧
            (q.neg.stages level hκ hg hA x → ¬q.stages level hκ hg hA x)) ∧
        (∃ p, EarlyPoints level A δ κ.ord p ∧
          ∀ c, TailOver A (level A κ.ord) (p c).val (cutsOf p) (p c).val.rank) ∧
        (∃ F : Selectors A (level A κ.ord), let := F.interpret
          ∃ (E : SourceExpansion skolemLanguage (level A κ.ord) A level)
            (B : Bank skolemLanguage (level A κ.ord) (δ+1).ToType) (U : B.Unary A),
            HullConclusions E B U ∧
            (∀ a i j, (pairIndex i j).toZFSet ∈ U.predImage a ↔ (e i).val ∈ (e j).val) ∧
            (∀ a (i : γ.ToType), (tag (γ * γ) i).toZFSet ∈ U.predImage a ↔ i = r) ∧
            B.hull κ.ord = level A κ.ord ∧ Club κ (jointCuts B x) ∧
            (∀ a ∈ jointCuts B x, δ < a ∧ B.hull a = level A a ∧
              A ∩ a.toZFSet = A ∧ Elementary A (level A a) A (level A κ.ord) ∧
              Elementary x.val (level x.val a) x.val (level x.val κ.ord) ∧
              TailOver A (level A κ.ord) (level A a) (jointCuts B x) a) ∧
            (∀ q : Query δ,
              (q.neg.full κ A (level A κ.ord) ↔ ¬q.full κ A (level A κ.ord)) ∧
              ∀ f : Fin q.n → Ordinal.{u}, StrictMono f → (∀ i, f i ∈ jointCuts B x) →
              ∀ v : Fin q.m → ↥(level A κ.ord), (∀ j, (v j).val = q.input f j) →
                (q.full κ A (level A κ.ord) ↔
                  @Formula.Realize language _ (structureOn A (level A κ.ord)) _ q.φ v)) ∧
            ordinalTheory κ A (level A κ.ord) δ ∈ V κ ∧ reductions E.graphs δ ∈ V κ ∧
            ∃ S : V κ, S.val = clubTheory κ A (level A κ.ord) δ ∧ S.val = testTruth B A ∧
              (∀ t : TestIndex δ, testCode δ t ∈ S.val ↔
                ∃ z ∈ ordinalTheory κ A (level A κ.ord) δ,
                  ZFSet.pair (testCode δ t) z ∈ reductions E.graphs δ) ∧
              Holds κ (allLengthsFormula hκ) (parameters hκ hδ hA S) ∧
              ∀ (a : Ordinal.{u}) (ha : a < κ.ord),
                Holds κ (stageFormula hκ) (stageEnv (parameters hκ hδ hA S)
                  ⟨_,ord_mem ha⟩ (witnesses B hκ hδ ha)) ∧
                ∀ (t : TestIndex δ) (p : Fin t.1 → a.ToType), StrictMono p →
                  (testCode δ t ∈ S.val ↔ ClubTruth κ A (level A κ.ord) t) ∧
                  (ClubTruth κ A (level A κ.ord) t ↔ Holds κ (satFormula hκ)
                    ![⟨_,small_hull B hκ hδ ha⟩,⟨_,hA⟩,⟨_,testRow_mem B hκ hδ ha t p⟩])) := by
  obtain ⟨T,hT,ht,hx,minT,γ,hg,width,e,r,D,hr,he,root,A,δ,hδ,hAV,code,tagged,hA,
    club,reflection,queries,early,finish⟩ := IUActualIndiscernibleClubTheory H hκ good x
  exact ⟨T,hT,ht,hx,minT,γ,hg,width,e,r,D,hr,he,root,A,δ,hδ,hAV,code,tagged,hA,
    club,reflection,queries,early,
    finish (H.levelGraph hκ good hA hδ) (H.definableOrder hκ good hA hδ)⟩

end
end IU.CardinalFoundation
