import IUGregorySaturationElementaryUnion
import Mathlib.Order.Zorn

open Set Function
open scoped Classical
universe u v w w'

namespace InvariantsUniversality.GregoryFragment

structure FragmentModelOn (D : Type u) (P : SubformulaFragment) where
  domain : Set D
  tape : RelationTape domain

namespace FragmentModelOn

variable {D : Type u} {P : SubformulaFragment}

def Extension (A B : FragmentModelOn D P) : Prop :=
  ∃ h : A.domain ⊆ B.domain,
    (∀ k l (t : Fin k → A.domain), A.tape k l t ↔
      B.tape k l (fun i => ⟨(t i).val,h (t i).property⟩)) ∧
    (∀ n (p : Formula n), p ∈ P.formulas n → ∀ t : Fin n → A.domain,
      p.realize A.tape t ↔ p.realize B.tape (fun i => ⟨(t i).val,h (t i).property⟩))

instance : PartialOrder (FragmentModelOn D P) where
  le := Extension
  le_refl A := ⟨Subset.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  le_trans := by
    rintro A B C ⟨hAB,haAB,heAB⟩ ⟨hBC,haBC,heBC⟩
    exact ⟨hAB.trans hBC,fun k l t => (haAB k l t).trans (haBC k l _),
      fun n p hp t => (heAB n p hp t).trans (heBC n p hp _)⟩
  le_antisymm := by
    rintro ⟨A,RA⟩ ⟨B,RB⟩ ⟨hAB,hAtom,_⟩ ⟨hBA,_,_⟩
    have e : A=B := Subset.antisymm hAB hBA
    cases e
    have eR : RA=RB := funext fun k => funext fun l => funext fun t => propext (hAtom k l t)
    cases eR
    rfl

def tower (c : Set (FragmentModelOn D P)) : DirectedFragmentTower c D P where
  domains i := i.val.domain
  mono _i _j h := h.choose
  tape i := i.val.tape
  atoms _i _j h := h.choose_spec.1
  elem _i _j h := h.choose_spec.2

def union (c : Set (FragmentModelOn D P)) : FragmentModelOn D P :=
  ⟨(tower c).carrier,(tower c).unionTape⟩

theorem tower_directed {c : Set (FragmentModelOn D P)} (hc : IsChain (· ≤ ·) c) :
    ∀ x y : c, ∃ z : c, x ≤ z ∧ y ≤ z := by
  intro x y
  by_cases e : x.val=y.val
  · have e' : y=x := Subtype.ext e.symm
    subst y
    exact ⟨x,le_rfl,le_rfl⟩
  · rcases hc x.property y.property e with h|h
    · exact ⟨y,h,le_rfl⟩
    · exact ⟨x,le_rfl,h⟩

theorem le_union_of_member {c : Set (FragmentModelOn D P)} (hc : IsChain (· ≤ ·) c)
    {x : FragmentModelOn D P} (hx : x ∈ c) : x ≤ FragmentModelOn.union c := by
  refine ⟨fun _ ha => mem_iUnion.mpr ⟨⟨x,hx⟩,ha⟩,?_,?_⟩
  · exact fun k l t => (tower c).unionTape_agrees (tower_directed hc) ⟨x,hx⟩ k l t
  · exact fun n p hp t => (tower c).realize_union (tower_directed hc) p hp ⟨x,hx⟩ t

/-- The class retains one exact base sentence theory and a specified
whole suite of local type tests, rather than only the original sentence. -/
def SaturatedModels (target : Formula 0 → Prop) {W : Type v}
    (arity : W → ℕ) {J : W → Type w} {C : W → Type w'}
    (Q : ∀ w, UniformSaturationTest P (arity w) (J w) (C w)) : Set (FragmentModelOn D P) :=
  {M | (∀ p ∈ P.formulas 0, p.realize M.tape Fin.elim0 ↔ target p) ∧
    ∀ w, (Q w).holds M.tape}

theorem union_mem_saturatedModels {W : Type v} {target : Formula 0 → Prop}
    {arity : W → ℕ} {J : W → Type w} {C : W → Type w'}
    {Q : ∀ w, UniformSaturationTest P (arity w) (J w) (C w)}
    (ex : ∀ w, (Q w).ExactRead.{u})
    (sub : ∀ w j, (Q w).types j ⊆ P.formulas (arity w+1))
    {c : Set (FragmentModelOn D P)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (hM : c ⊆ SaturatedModels target arity Q) :
    FragmentModelOn.union c ∈ SaturatedModels target arity Q := by
  obtain ⟨M,hM'⟩ := hne
  refine ⟨?_,fun w => (tower c).union_preserves_uniformSaturation
    ⟨M,hM'⟩ (tower_directed hc) (Q w) (ex w)
    (fun i => (hM i.property).2 w) (sub w)⟩
  intro p hp
  have h := (tower c).realize_union (tower_directed hc) p hp ⟨M,hM'⟩ Fin.elim0
  exact (show (tower c).into ⟨M,hM'⟩ ∘ Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _) ▸
    h.symm.trans ((hM hM').1 p hp)

/-- From countable saturated successors (the exact remaining local
resplendence task) to an uncountable actual model. The upper-bound
argument does not itself assume any uncountable model or transfinite
successor family. -/
theorem uncountable_member_of_countable_extension {W : Type v} {target : Formula 0 → Prop}
    {arity : W → ℕ} {J : W → Type w} {C : W → Type w'}
    {Q : ∀ w, UniformSaturationTest P (arity w) (J w) (C w)}
    (ex : ∀ w, (Q w).ExactRead.{u})
    (sub : ∀ w j, (Q w).types j ⊆ P.formulas (arity w+1))
    (seed : FragmentModelOn D P) (hs : seed ∈ SaturatedModels target arity Q)
    (hstep : ∀ M ∈ SaturatedModels (D:=D) target arity Q, M.domain.Countable →
      ∃ N ∈ SaturatedModels target arity Q, M ≤ N ∧ M.domain ≠ N.domain) :
    ∃ N ∈ SaturatedModels target arity Q, seed ≤ N ∧ ¬ N.domain.Countable := by
  obtain ⟨N,hN,hmax⟩ := zorn_le_nonempty₀ (SaturatedModels (D:=D) target arity Q)
    (fun _ hC hChain M hM =>
      ⟨FragmentModelOn.union _, union_mem_saturatedModels ex sub hChain ⟨M,hM⟩ hC,
        fun _ hx => le_union_of_member hChain hx⟩) seed hs
  refine ⟨N,hmax.1,hN,fun hc => ?_⟩
  obtain ⟨M,hM,hle,hne⟩ := hstep N hmax.1 hc
  have hrev : M ≤ N := hmax.2 hM hle
  exact hne (congrArg FragmentModelOn.domain (le_antisymm hle hrev))

end FragmentModelOn
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.FragmentModelOn.union_mem_saturatedModels
#print axioms InvariantsUniversality.GregoryFragment.FragmentModelOn.uncountable_member_of_countable_extension
