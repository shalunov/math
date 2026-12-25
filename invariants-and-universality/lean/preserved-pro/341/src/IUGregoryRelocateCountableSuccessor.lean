import IUGregoryMaximalElementaryModel
import Mathlib.Logic.Equiv.Set

open Set Function
open scoped Classical
universe u v w w'

namespace InvariantsUniversality.GregoryFragment

variable {D : Type u} {P : SubformulaFragment}

theorem countable_same_domain_embedding_relocates {A : Set D} (hD : ¬ Countable D)
    (hA : A.Countable) (f : A → A) (hf : Injective f) (hnot : ¬ Surjective f) :
    ∃ g : A ↪ D, (∀ a : A, g (f a)=a.val) ∧ A ⊂ range g := by
  have hu : ¬ Aᶜ.Countable := by
    intro h
    exact hD (countable_univ_iff.mp (union_compl_self A ▸ hA.union h))
  let : Infinite (Aᶜ : Set D) := Set.Infinite.to_subtype (fun h => hu h.countable)
  obtain ⟨u⟩ := countable_iff_nonempty_embedding.mp hA.to_subtype
  let v : A ↪ (Aᶜ : Set D) := u.trans (Infinite.natEmbedding _)
  let g (a : A) : D := if h : a ∈ range f then h.choose.val else (v a).val
  have gp (a : A) : g (f a) = a.val := by
    have h : f a ∈ range f := ⟨a,rfl⟩
    change (if h : f a ∈ range f then h.choose.val else (v (f a)).val) = _
    rw [dite_eq_left h]
    exact congrArg Subtype.val (hf h.choose_spec)
  have hg : Injective g := by
    intro a b hab
    change (if h : a ∈ range f then h.choose.val else (v a).val) =
      (if h : b ∈ range f then h.choose.val else (v b).val) at hab
    by_cases ha : a ∈ range f <;> by_cases hb : b ∈ range f
    · rw [dite_eq_left ha,dite_eq_left hb] at hab
      exact ha.choose_spec.symm.trans ((congrArg f (Subtype.ext hab)).trans hb.choose_spec)
    · rw [dite_eq_left ha,dite_eq_right hb] at hab
      exact False.elim ((v b).property (hab ▸ ha.choose.property))
    · rw [dite_eq_right ha,dite_eq_left hb] at hab
      exact False.elim ((v a).property (hab.symm ▸ hb.choose.property))
    · rw [dite_eq_right ha,dite_eq_right hb] at hab
      exact v.injective (Subtype.ext hab)
  refine ⟨⟨g,hg⟩,gp,ssubset_of_subset_of_ne (fun a ha => ⟨f ⟨a,ha⟩,gp _⟩) ?_⟩
  intro hEq
  have hN : ∃ a, a ∉ range f := by
    change ¬ (∀ b, ∃ a, f a=b) at hnot
    push Not at hnot
    obtain ⟨a,ha⟩ := hnot
    exact ⟨a,fun ⟨b,hb⟩ => ha b hb⟩
  obtain ⟨a,ha⟩ := hN
  have hm : g a ∈ A := hEq.symm ▸ mem_range_self a
  change (if h : a ∈ range f then h.choose.val else (v a).val) ∈ A at hm
  rw [dite_eq_right ha] at hm
  exact (v a).property hm

theorem UniformSaturationTest.holds_of_lawful_equiv
    {E : Type u} {n : ℕ} {J : Type w} {C : Type w'}
    (Q : UniformSaturationTest P n J C) (S : RelationTape D) (T : RelationTape E) (e : D ≃ E)
    (hr : ∀ k l t, S k l t ↔ T k l (e ∘ t)) (hSat : Q.holds S) :
    Q.holds T := by
  intro t h
  let s : Fin n → D := e.symm ∘ t
  have hS : e ∘ s = t := by
    funext i
    simp [s,Function.comp_apply]
  have hs (a : D) : e ∘ Fin.snoc s a = Fin.snoc t (e a) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Function.comp_apply]
    · simpa only [Function.comp_apply, Fin.snoc_castSucc] using congrFun hS j
  have heq (x y : D) : x=y ↔ e x=e y := ⟨congrArg e,fun h => e.injective h⟩
  have lh : ∀ c, ∃ j a, ∀ p ∈ Q.slices c j, p.realize S (Fin.snoc s a) := by
    intro c
    obtain ⟨j,b,hb⟩ := h c
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨j,a,fun p hp => (p.realize_iff_of_surjective S T e e.surjective heq hr _).mpr
      ((hs a).symm ▸ hb p hp)⟩
  obtain ⟨j,a,ha⟩ := hSat s lh
  exact ⟨j,e a,fun p hp => hs a ▸ (p.realize_iff_of_surjective S T e e.surjective heq hr _).mp (ha p hp)⟩

namespace FragmentModelOn

/-- Transport a real same-domain proper elementary injection into a
proper inclusion of subsets of the fixed uncountable ambient carrier.
The entire new tape and all saturation tests survive the relocation. -/
theorem relocate_saturated_countable_successor {W : Type v} {target : Formula 0 → Prop}
    {arity : W → ℕ} {J : W → Type w} {C : W → Type w'}
    {Q : ∀ w, UniformSaturationTest P (arity w) (J w) (C w)}
    (hD : ¬ Countable D) (M : FragmentModelOn D P)
    (hM : M ∈ SaturatedModels target arity Q) (hC : M.domain.Countable)
    (S : RelationTape M.domain) (f : M.domain → M.domain) (hf : Injective f)
    (hn : ¬ Surjective f)
    (ha : ∀ k l t, M.tape k l t ↔ S k l (f ∘ t))
    (he : ∀ n (p : Formula n), p ∈ P.formulas n → ∀ t, p.realize M.tape t ↔ p.realize S (f ∘ t))
    (hs : ∀ w, (Q w).holds S) :
    ∃ N ∈ SaturatedModels target arity Q, M ≤ N ∧ M.domain ≠ N.domain := by
  obtain ⟨g,hg,hss⟩ := countable_same_domain_embedding_relocates hD hC f hf hn
  let e : M.domain ≃ range g := Equiv.ofInjective g g.injective
  let N : FragmentModelOn D P := ⟨range g, fun k l t => S k l (e.symm ∘ t)⟩
  have hR (k l : ℕ) (t : Fin k → M.domain) : S k l t ↔ N.tape k l (e ∘ t) := by
    change S k l t ↔ S k l (e.symm ∘ (e ∘ t))
    have eq : e.symm ∘ (e ∘ t) = t := by
      funext i
      simp [Function.comp_apply]
    rw [eq]
  have inc (k : ℕ) (t : Fin k → M.domain) :
      e ∘ (f ∘ t) = (fun i => ⟨(t i).val,hss.le (t i).property⟩ : Fin k → N.domain) := by
    funext i
    apply Subtype.ext
    change g (f (t i)) = (t i).val
    exact hg (t i)
  have el (n : ℕ) (p : Formula n) (hp : p ∈ P.formulas n) (t : Fin n → M.domain) :
      p.realize M.tape t ↔
        p.realize N.tape (fun i => ⟨(t i).val,hss.le (t i).property⟩) := by
    exact inc n t ▸ (he n p hp t).trans
      (p.realize_iff_of_surjective S N.tape e e.surjective
        (fun a b => ⟨congrArg e,fun x => e.injective x⟩) hR _)
  refine ⟨N,?_,⟨hss.le,fun k l t => inc k t ▸ (ha k l t).trans (hR k l _),el⟩,hss.ne⟩
  refine ⟨fun p hp => ?_,fun w => (Q w).holds_of_lawful_equiv S N.tape e hR (hs w)⟩
  have eq : (fun i => ⟨(Fin.elim0 i : M.domain).val,hss.le (Fin.elim0 i : M.domain).property⟩ :
      Fin 0 → N.domain) = Fin.elim0 := Subsingleton.elim _ _
  exact eq ▸ (el 0 p hp Fin.elim0).symm.trans (hM.1 p hp)

end FragmentModelOn
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.countable_same_domain_embedding_relocates
#print axioms InvariantsUniversality.GregoryFragment.FragmentModelOn.relocate_saturated_countable_successor
