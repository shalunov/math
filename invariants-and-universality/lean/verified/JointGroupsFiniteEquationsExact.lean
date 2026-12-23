module
public import JointGroupsPPSaturationExact

@[expose] public section
open scoped BigOperators Classical
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev Equation (V : Type u) (A : Type v) := (V →₀ ℤ) × A

def evaluateCoefficients {V : Type u} {A : Type v} [AddCommGroup A]
    (p : V →₀ ℤ) (x : V → A) : A := p.sum (fun i n => n • x i)

def SatisfiesEq {V : Type u} {A : Type v} [AddCommGroup A]
    (x : V → A) (E : Equation V A) : Prop := evaluateCoefficients E.1 x = E.2

def usedVariables {V : Type u} {A : Type v} (S : Finset (Equation V A)) : Finset V :=
  S.biUnion (fun P => P.1.support)

theorem usedVariables_sub {V : Type u} {A : Type v} {S : Finset (Equation V A)}
    {P : Equation V A} (hP : P ∈ S) : P.1.support ⊆ usedVariables S :=
  fun _ hk => Finset.mem_biUnion.mpr ⟨P,hP,hk⟩

theorem evaluateCoefficients_on_set {V : Type u} {A : Type v} [AddCommGroup A]
    (p : V →₀ ℤ) (x : V → A) (U : Finset V) (h : p.support ⊆ U) :
    evaluateCoefficients p x = ∑ j ∈ U, p j • x j := by
  unfold evaluateCoefficients
  exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => zero_smul _ _)

def finiteValueExtension {V : Type u} {A : Type v} [Zero A] (U : Finset V)
    (v : U → A) (k : V) : A := if h : k ∈ U then v ⟨k,h⟩ else 0

theorem finiteValueExtension_of_mem {V : Type u} {A : Type v} [Zero A] (U : Finset V)
    (v : U → A) (k : U) : finiteValueExtension U v k.val = v k := by
  rw [finiteValueExtension,dite_eq_left k.property]

theorem evaluateCoefficients_sum_enum {V : Type u} {A : Type v} [AddCommGroup A]
    (p : V →₀ ℤ) (x : V → A) (U : Finset V) (h : p.support ⊆ U) :
    evaluateCoefficients p x =
      ∑ j : Fin (Fintype.card U), p ((Fintype.equivFin U).symm j).val • x ((Fintype.equivFin U).symm j).val := by
  rw [evaluateCoefficients_on_set p x U h]
  let g (a : U) := p a.val • x a.val
  have he := ((Fintype.equivFin U).symm).sum_comp g
  rw [he,Finset.univ_eq_attach]
  exact (Finset.sum_attach U (fun j => p j • x j)).symm

theorem evaluateCoefficients_with_head {V : Type u} {A : Type v} [AddCommGroup A]
    (p : V →₀ ℤ) (x : V → A) (U : Finset V) (v : V) (hv : v ∉ U)
    (h : p.support ⊆ insert v U) :
    evaluateCoefficients p x =
      (∑ j : Fin (Fintype.card U), p ((Fintype.equivFin U).symm j).val • x ((Fintype.equivFin U).symm j).val) +
        p v • x v := by
  rw [evaluateCoefficients_on_set p x _ h,Finset.sum_insert hv,add_comm (p v • x v)]
  let g (a : U) := p a.val • x a.val
  have he := ((Fintype.equivFin U).symm).sum_comp g
  rw [he,Finset.univ_eq_attach]
  exact congrArg (fun w : A => w + p v • x v) (Finset.sum_attach U (fun j => p j • x j)).symm

theorem finite_equations_with_head {V : Type u} {A : Type v} [AddCommGroup A]
    (S : Finset (Equation V A)) (v : V) :
    ∃ (P : PPInstance A), ∀ z, z ∈ P.solutions ↔
      ∃ x : V → A, x v = z ∧ ∀ E ∈ S, SatisfiesEq x E := by
  let U := (usedVariables S).erase v
  have hv : v ∉ U := Finset.notMem_erase _ _
  let es : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let eu : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let P : PPInstance A := ⟨⟨Fintype.card S,Fintype.card U,
      fun i j => (es i).val.1 (eu j).val,
      fun i => (es i).val.1 v⟩,fun i => (es i).val.2⟩
  have hsub (E : S) : E.val.1.support ⊆ insert v U :=
    fun k hk => Finset.mem_insert.mpr (by
      by_cases h : k = v
      · exact Or.inl h
      · exact Or.inr (Finset.mem_erase.mpr ⟨h,usedVariables_sub E.property hk⟩))
  have he (E : S) (x : V → A) :
      evaluateCoefficients E.val.1 x = (∑ j, E.val.1 (eu j).val • x (eu j).val) + E.val.1 v • x v := by
    exact evaluateCoefficients_with_head E.val.1 x U v hv (hsub E)
  refine ⟨P,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨y,hy⟩
    let x (k : V) : A := if k = v then z else finiteValueExtension U (y ∘ eu.symm) k
    have hxv : x v = z := ite_eq_left rfl
    have hxu (j : Fin (Fintype.card U)) : x (eu j).val = y j := by
      have hne : (eu j).val ≠ v := fun h => hv (h ▸ (eu j).property)
      simp only [x,ite_eq_right hne,finiteValueExtension_of_mem,Function.comp_apply,Equiv.symm_apply_apply]
    refine ⟨x,hxv,fun E hE => ?_⟩
    obtain ⟨i,hi⟩ := es.surjective (⟨E,hE⟩ : S)
    have hval : (es i).val = E := congrArg Subtype.val hi
    unfold SatisfiesEq
    rw [← hval]
    change evaluateCoefficients (es i).val.1 x = (es i).val.2
    rw [he (es i) x,hxv]
    simpa only [hxu] using hy i
  · rintro ⟨x,hx,h⟩
    refine ⟨fun j => x (eu j).val,fun i => ?_⟩
    have hi := h (es i).val (es i).property
    change evaluateCoefficients (es i).val.1 x = (es i).val.2 at hi
    rw [he (es i) x,hx] at hi
    exact hi

#print axioms finite_equations_with_head
end
end IU.Root.Ch17.JointGroups
