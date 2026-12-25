import IUGregoryActualCanonicalDirectSetTruth
import IUGregoryActualRawAtomUniqueness
import IUGregoryActualCanonicalOmegaStandard

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

theorem DirectSetTruth.cases_exact {A : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {atom neg binder all base d x : ℕ} {I : RelationTape A} {t : Fin (base+d)→A} {b : Bool}
    (h : DirectSetTruth (E:=E) nums atom neg binder all base I d x t b) :
    (∃ (k sym : ℕ) (e : Fin k→Fin (base+d)), TypedRawAtomTape (E:=E) nums x atom sym e ∧
      (b=true ↔ I k sym (t ∘ e))) ∨
    (∃ a b', ModelsSetPair (rawMem E) x neg a ∧ b=(!b') ∧
      DirectSetTruth (E:=E) nums atom neg binder all base I d a t b') ∨
    (∃ a, ModelsSetPair (rawMem E) x binder a ∧
      ((b=true ∧ ∃ v, DirectSetTruth (E:=E) nums atom neg binder all base I (d+1) a (Fin.snoc t v) true) ∨
        (b=false ∧ ∀ v, DirectSetTruth (E:=E) nums atom neg binder all base I (d+1) a (Fin.snoc t v) false))) ∨
    (∃ c, ModelsSetPair (rawMem E) x all c ∧
      ((b=true ∧ ∀ a, rawMem E a c → DirectSetTruth (E:=E) nums atom neg binder all base I d a t true) ∨
        (b=false ∧ ∃ a, rawMem E a c ∧ DirectSetTruth (E:=E) nums atom neg binder all base I d a t false))) := by
  cases h with
  | atomNode ha hb => exact Or.inl ⟨_,_,_,ha,hb⟩
  | negNode hp hT => exact Or.inr (Or.inl ⟨_,_,hp,rfl,hT⟩)
  | binderYes hp hT => exact Or.inr (Or.inr (Or.inl ⟨_,hp,Or.inl ⟨rfl,_,hT⟩⟩))
  | binderNo hp hT _ => exact Or.inr (Or.inr (Or.inl ⟨_,hp,Or.inr ⟨rfl,hT⟩⟩))
  | allYes hp hT => exact Or.inr (Or.inr (Or.inr ⟨_,hp,Or.inl ⟨rfl,hT⟩⟩))
  | allNo hp ha hT _ => exact Or.inr (Or.inr (Or.inr ⟨_,hp,Or.inr ⟨rfl,_,ha,hT⟩⟩))

/-- All typed truth readings of the same raw code agree; duplicate
occurrences and duplicate moved conjuncts cannot introduce ambiguity. -/
theorem DirectSetTruth.value_unique {A : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {ω atom neg binder unary all base d x : ℕ} (H : OmegaStandard E nums ω)
    (T : DirectSyntaxTags (rawMem E) atom unary all)
    (hn : rawMem E neg unary) (hb : rawMem E binder unary) (hnb : neg≠binder)
    {I : RelationTape A} {t : Fin (base+d)→A} {b : Bool}
    (h : DirectSetTruth (E:=E) nums atom neg binder all base I d x t b) :
    ∀ b', DirectSetTruth (E:=E) nums atom neg binder all base I d x t b' → b=b' := by
  have ane : atom≠neg := fun e => T.atom_not_unary (e.symm ▸ hn)
  have abe : atom≠binder := fun e => T.atom_not_unary (e.symm ▸ hb)
  have nall : neg≠all := fun e => T.all_not_unary (e ▸ hn)
  have ball : binder≠all := fun e => T.all_not_unary (e ▸ hb)
  induction h with
  | @atomNode d x k sym e t b hA hB =>
    intro z hz
    obtain ⟨p,hp⟩ := hA.has_tag
    rcases hz.cases_exact with ⟨k',sym',e',hA',hB'⟩|⟨a,_,ha,_,_⟩|⟨a,ha,_⟩|⟨c,hc,_⟩
    · have ep := hA.same_interpretation H I t hA'
      have eq := hB.trans (ep.trans hB'.symm)
      cases b <;> cases z <;> simp_all
    · exact False.elim (ane (hp.components_unique ha).1)
    · exact False.elim (abe (hp.components_unique ha).1)
    · exact False.elim (T.atom_ne_all (hp.components_unique hc).1)
  | negNode hp _ ih =>
    intro z hz
    rcases hz.cases_exact with ⟨_,_,_,hA,_⟩|⟨a,b',ha,rfl,hT⟩|⟨a,ha,_⟩|⟨c,hc,_⟩
    · obtain ⟨p,ha⟩ := hA.has_tag
      exact False.elim (ane (ha.components_unique hp).1)
    · have e := (hp.components_unique ha).2
      subst a
      exact congrArg Bool.not (ih b' hT)
    · exact False.elim (hnb (hp.components_unique ha).1)
    · exact False.elim (nall (hp.components_unique hc).1)
  | @binderYes d x a t v hp _ ih =>
    intro z hz
    rcases hz.cases_exact with ⟨_,_,_,hA,_⟩|⟨a',_,ha,_,_⟩|⟨a',ha,hAlt⟩|⟨c,hc,_⟩
    · obtain ⟨p,ha⟩ := hA.has_tag
      exact False.elim (abe (ha.components_unique hp).1)
    · exact False.elim (hnb (ha.components_unique hp).1)
    · have e := (hp.components_unique ha).2
      subst a'
      rcases hAlt with ⟨rfl,_⟩|⟨rfl,hT⟩
      · rfl
      · exact ih false (hT v)
    · exact False.elim (ball (hp.components_unique hc).1)
  | binderNo hp _ _ ih =>
    intro z hz
    rcases hz.cases_exact with ⟨_,_,_,hA,_⟩|⟨a',_,ha,_,_⟩|⟨a',ha,hAlt⟩|⟨c,hc,_⟩
    · obtain ⟨p,ha⟩ := hA.has_tag
      exact False.elim (abe (ha.components_unique hp).1)
    · exact False.elim (hnb (ha.components_unique hp).1)
    · have e := (hp.components_unique ha).2
      subst a'
      rcases hAlt with ⟨rfl,v,hT⟩|⟨rfl,_⟩
      · exact ih v true hT
      · rfl
    · exact False.elim (ball (hp.components_unique hc).1)
  | allYes hp _ ih =>
    intro z hz
    rcases hz.cases_exact with ⟨_,_,_,hA,_⟩|⟨a,_,ha,_,_⟩|⟨a,ha,_⟩|⟨c',hc,hAlt⟩
    · obtain ⟨p,ha⟩ := hA.has_tag
      exact False.elim (T.atom_ne_all (ha.components_unique hp).1)
    · exact False.elim (nall (ha.components_unique hp).1)
    · exact False.elim (ball (ha.components_unique hp).1)
    · have e := (hp.components_unique hc).2
      subst c'
      rcases hAlt with ⟨rfl,_⟩|⟨rfl,a,ha,hT⟩
      · rfl
      · exact ih a ha false hT
  | @allNo d x c a t hp ha _ _ ih =>
    intro z hz
    rcases hz.cases_exact with ⟨_,_,_,hA,_⟩|⟨a',_,ha',_,_⟩|⟨a',ha',_⟩|⟨c',hc,hAlt⟩
    · obtain ⟨p,ha'⟩ := hA.has_tag
      exact False.elim (T.atom_ne_all (ha'.components_unique hp).1)
    · exact False.elim (nall (ha'.components_unique hp).1)
    · exact False.elim (ball (ha'.components_unique hp).1)
    · have e := (hp.components_unique hc).2
      subst c'
      rcases hAlt with ⟨rfl,hT⟩|⟨rfl,_⟩
      · exact ih true (hT a ha)
      · rfl

end InvariantsUniversality.GregoryFragment
