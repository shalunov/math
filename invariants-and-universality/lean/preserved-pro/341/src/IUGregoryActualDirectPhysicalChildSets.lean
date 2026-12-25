import IUGregoryActualCollectedRunChart
import IUGregoryActualCanonicalOmegaStandard
import IUGregoryActualCanonicalSharedTypedRawShape

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Direct physical formula dependencies, not the intervening raw
set members introduced by ordered-pair coding. An atom has no
formula dependency; unary constructors supply one child, and the
conjunction supplies precisely its actual child set. -/
def DirectPhysicalChild {D : Type u} (R : D→D→Prop) (neg binder conjunct a p : D) : Prop :=
  ModelsSetPair R p neg a ∨ ModelsSetPair R p binder a ∨
    ∃ children,ModelsSetPair R p conjunct children ∧ R a children

theorem DirectPhysicalChild.at_pair {D : Type u} {R : D→D→Prop}
    {neg binder conjunct tag body a p : D} (h : ModelsSetPair R p tag body) :
    DirectPhysicalChild R neg binder conjunct a p ↔
      ((tag=neg ∨ tag=binder) ∧ a=body) ∨ (tag=conjunct ∧ R a body) := by
  constructor
  · rintro (hn|hb|⟨children,hc,hm⟩)
    · obtain ⟨et,ea⟩ := h.components_unique hn
      exact Or.inl ⟨Or.inl et,ea.symm⟩
    · obtain ⟨et,ea⟩ := h.components_unique hb
      exact Or.inl ⟨Or.inr et,ea.symm⟩
    · obtain ⟨et,eg⟩ := h.components_unique hc
      exact Or.inr ⟨et,eg.symm ▸ hm⟩
  · rintro (⟨hn|hb,hA⟩|⟨hc,hm⟩)
    · exact Or.inl (hn ▸ hA.symm ▸ h)
    · exact Or.inr (Or.inl (hb ▸ hA.symm ▸ h))
    · exact Or.inr (Or.inr ⟨body,hc ▸ h,hm⟩)

theorem DirectPhysicalChild.trans_raw {D : Type u} {R : D→D→Prop}
    {neg binder conjunct a p : D} (h : DirectPhysicalChild R neg binder conjunct a p) :
    Relation.TransGen R a p := by
  rcases h with hn|hb|⟨children,hc,ha⟩
  · exact hn.snd_below
  · exact hb.snd_below
  · exact (Relation.TransGen.single ha).trans hc.snd_below

/-- Accessibility of a genuine WF raw root gives accessibility of
its genuine formula-child relation, through the actual pair
membership path. No assertion that the entire ambient model is WF. -/
theorem directPhysicalChild_acc_of_raw_acc {D : Type u} {R : D→D→Prop}
    (neg binder conjunct : D) {p : D} (h : Acc R p) :
    Acc (DirectPhysicalChild R neg binder conjunct) p := by
  have well : Acc (Relation.TransGen R) p := by
    induction h with
    | intro x _ smaller =>
      refine Acc.intro x ?_
      intro y path
      cases path with
      | single edge => exact smaller y edge
      | tail prior edge => exact (smaller _ edge).inv prior
  clear h
  induction well with
  | intro x _ smaller =>
    exact Acc.intro x (fun y e=>smaller y e.trans_raw)

namespace DeltaFormula

/-- One bounded executable membership test for the physical
dependency relation. The pair extractor bounds both of its reads
inside the node's actual set representation. -/
def directPhysicalChildF {n : ℕ} (neg binder conjunct child parent : Fin n) : DeltaFormula n :=
  bindActualPair parent (fun up tag body =>
    (((DeltaFormula.equal tag (up neg)).bOr (.equal tag (up binder))).and
      (.equal (up child) body)).bOr
      ((DeltaFormula.equal tag (up conjunct)).and (.mem (up child) body)))

theorem realize_directPhysicalChildF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (neg binder conjunct child parent : Fin n) (t : Fin n→D) :
    (directPhysicalChildF neg binder conjunct child parent).realize R t ↔
      DirectPhysicalChild R (t neg) (t binder) (t conjunct) (t child) (t parent) := by
  unfold directPhysicalChildF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag body =>
    ((tag=t neg ∨ tag=t binder) ∧ t child=body) ∨
      (tag=t conjunct ∧ R (t child) body)) ?_).trans ?_
  · intro ss tag rr body
    simp [DeltaFormula.realize,realize_bOr]
  · constructor
    · rintro ⟨tag,body,hPair,hTag⟩
      exact (DirectPhysicalChild.at_pair hPair).mpr hTag
    · intro h
      rcases h with hn|hb|⟨children,hc,hm⟩
      · exact ⟨t neg,t child,hn,(DirectPhysicalChild.at_pair hn).mp (Or.inl hn)⟩
      · exact ⟨t binder,t child,hb,(DirectPhysicalChild.at_pair hb).mp (Or.inr (Or.inl hb))⟩
      · exact ⟨t conjunct,children,hc,(DirectPhysicalChild.at_pair hc).mp
          (Or.inr (Or.inr ⟨children,hc,hm⟩))⟩

end DeltaFormula

/-- Construct the actual child-index set directly from the parsed
typed head. The empty and singleton sets are genuine objects. The
conjunction reuses its literal physical child roster. -/
theorem OmegaStandard.actual_typed_physical_childSet
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega base depth p : ℕ}
    (H : OmegaStandard E nums omega) (insert : HasInternalInsert (rawMem E))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base depth p) :
    ∃ children,∀ a,rawMem E a children ↔
      DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3) a p := by

  have empty (a : ℕ) : ¬rawMem E a (nums 0) := fun h=>Bool.false_ne_true ((H.1 a).symm.trans h)
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  cases typed with
  | atomNode tape =>
    obtain ⟨g,⟨mid,tail,hp,_,_⟩,_⟩ := tape
    refine ⟨nums 0,fun a=>?_⟩
    rw [DirectPhysicalChild.at_pair hp]
    simp [empty a,ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide)]
  | @negNode d root body hp typedBody =>
    obtain ⟨children,hChildren⟩ := insert body (nums 0)
    refine ⟨children,fun a=>?_⟩
    rw [hChildren a,DirectPhysicalChild.at_pair hp]
    simp [empty a,ne 1 3 (by decide)]
  | @binderNode d root body hp typedBody =>
    obtain ⟨children,hChildren⟩ := insert body (nums 0)
    refine ⟨children,fun a=>?_⟩
    rw [hChildren a,DirectPhysicalChild.at_pair hp]
    simp [empty a,ne 2 3 (by decide)]
  | @allNode d root children hp typedChildren =>
    refine ⟨children,fun a=>?_⟩
    rw [DirectPhysicalChild.at_pair hp]
    simp [ne 3 1 (by decide),ne 3 2 (by decide)]

/-- Typing remains available along every physical dependency.
A binder's child moves the depth by one, whereas the other child
branches retain it. No global claim that a raw address has one
intrinsic arity is made. -/
theorem OmegaStandard.typed_on_direct_physical_child
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega base depth p a : ℕ}
    (H : OmegaStandard E nums omega)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base depth p)
    (step : DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3) a p) :
    ∃ d,TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d a := by
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  cases typed with
  | atomNode tape =>
    obtain ⟨g,⟨mid,tail,hp,_,_⟩,_⟩ := tape
    rw [DirectPhysicalChild.at_pair hp] at step
    simp [ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide)] at step
  | @negNode d root body hp tb =>
    rw [DirectPhysicalChild.at_pair hp] at step
    have eq : a=body := by simpa [ne 1 3 (by decide)] using step
    exact ⟨depth,eq.symm ▸ tb⟩
  | @binderNode d root body hp tb =>
    rw [DirectPhysicalChild.at_pair hp] at step
    have eq : a=body := by simpa [ne 2 3 (by decide)] using step
    exact ⟨depth+1,eq.symm ▸ tb⟩
  | @allNode d root children hp each =>
    rw [DirectPhysicalChild.at_pair hp] at step
    exact ⟨depth,each a (by simpa [ne 3 1 (by decide),ne 3 2 (by decide)] using step)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_typed_physical_childSet
#print axioms InvariantsUniversality.GregoryFragment.directPhysicalChild_acc_of_raw_acc
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_directPhysicalChildF
