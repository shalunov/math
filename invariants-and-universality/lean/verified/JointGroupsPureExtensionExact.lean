module
public import JointGroupsEquationCompactnessExact

@[expose] public section
open scoped BigOperators Classical
universe u v w
namespace IU.Root.Ch17.JointGroups
noncomputable section

def equationMap {V : Type u} {A : Type v} {D : Type w} [AddCommGroup A] [AddCommGroup D]
    (f : A →+ D) (P : Equation V A) : Equation V D := (P.1,f P.2)

theorem pure_finite_rows_transfer {V : Type u} {A B : Type v} {D : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] (e : A →+ B)
    (he : PureAddEmbedding e) (f : A →+ D) (E : Finset (Equation V A)) (w : V → B)
    (h : ∀ P ∈ E, SatisfiesEq w (equationMap e P)) :
    ∃ x : V → D, ∀ P ∈ E, SatisfiesEq x (equationMap f P) := by
  let U := usedVariables E
  let r : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let v : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let M : IntegerSystem (Fintype.card E) (Fintype.card U) :=
    fun i j => (r i).val.1 (v j).val
  let c (i : Fin (Fintype.card E)) : A := (r i).val.2
  have hw : M.Solves B (e ∘ c) (fun j => w (v j).val) := by
    intro i
    have hi := h (r i).val (r i).property
    change evaluateCoefficients (r i).val.1 w = e (c i) at hi
    rw [evaluateCoefficients_sum_enum _ _ U (usedVariables_sub (r i).property)] at hi
    exact hi
  obtain ⟨y,hy⟩ := he.2 _ _ M c ⟨_,hw⟩
  let x := finiteValueExtension U (f ∘ y ∘ v.symm)
  have hx (j : Fin (Fintype.card U)) : x (v j).val = f (y j) := by
    simp only [x,finiteValueExtension_of_mem,Function.comp_apply,Equiv.symm_apply_apply]
  refine ⟨x,fun P hP => ?_⟩
  obtain ⟨i,hi⟩ := r.surjective (⟨P,hP⟩ : E)
  have hval : (r i).val = P := congrArg Subtype.val hi
  rw [← hval]
  change evaluateCoefficients (r i).val.1 x = f (c i)
  rw [evaluateCoefficients_sum_enum _ _ U (usedVariables_sub (r i).property)]
  simpa only [Function.comp_apply,M,v,hx] using (hy.map f) i

theorem pure_equations_transfer {V : Type u} {A B : Type v} {D : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] (e : A →+ B)
    (he : PureAddEmbedding e) (f : A →+ D) (E : Set (Equation V A)) (w : V → B)
    (h : ∀ P ∈ E, SatisfiesEq w (equationMap e P)) :
    EquationFiniteConsistency (equationMap f '' E) := by
  intro s hs
  have hS (Q : s) : ∃ P ∈ E, equationMap f P = Q.val := hs Q.property
  choose origin hmem heq using hS
  let t := s.attach.image origin
  have ht (P : Equation V A) (hP : P ∈ t) : SatisfiesEq w (equationMap e P) := by
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hP
    exact h _ (hmem Q)
  obtain ⟨x,hx⟩ := pure_finite_rows_transfer e he f t w ht
  refine ⟨x,fun R hR => ?_⟩
  let r : s := ⟨R,hR⟩
  have hh := hx (origin r) (Finset.mem_image.mpr ⟨r,Finset.mem_attach _ _,rfl⟩)
  rw [heq r] at hh
  exact hh

def evaluateCoefficientHom {V : Type u} {B : Type v} [AddCommGroup B] (w : V → B) : (V →₀ ℤ) →+ B :=
  Finsupp.liftAddHom (fun j => zmultiplesHom B (w j))

theorem evaluateCoefficientHom_value {V : Type u} {B : Type v} [AddCommGroup B]
    (w : V → B) (p : V →₀ ℤ) : evaluateCoefficientHom w p = evaluateCoefficients p w := rfl

theorem evaluateCoefficientHom_single {V : Type u} {B : Type v} [AddCommGroup B]
    (w : V → B) (v : V) : evaluateCoefficientHom w (Finsupp.single v 1) = w v := by
  rw [evaluateCoefficientHom_value]
  simp [evaluateCoefficients,Finsupp.sum_single_index]

def additiveEquation {B : Type u} [Add B] (x y : B) : B →₀ ℤ :=
  Finsupp.single (x+y) 1 - Finsupp.single x 1 - Finsupp.single y 1

theorem additiveEquation_eval {V : Type u} {B : Type v} [Add V] [AddCommGroup B] (w : V → B) (x y : V) :
    evaluateCoefficients (additiveEquation x y) w = w (x+y) - w x - w y := by
  rw [← evaluateCoefficientHom_value]
  unfold additiveEquation
  rw [map_sub,map_sub,evaluateCoefficientHom_single,evaluateCoefficientHom_single,
    evaluateCoefficientHom_single]

def extensionEquations {A B : Type u} [AddCommGroup A] [AddCommGroup B] (e : A →+ B) :
    Set (Equation B A) :=
  {P | (∃ x y : B, P = (additiveEquation x y,0)) ∨
    P = pinEquation ((0:B),(0:A)) ∨ ∃ a : A, P = pinEquation (e a,a)}

theorem id_extensionEquations {A B : Type u} [AddCommGroup A] [AddCommGroup B] (e : A →+ B)
    (P : Equation B A) (hP : P ∈ extensionEquations e) :
    SatisfiesEq id (equationMap e P) := by
  rcases hP with ⟨x,y,rfl⟩ | rfl | ⟨a,rfl⟩
  · change evaluateCoefficients (additiveEquation x y) id = e 0
    rw [additiveEquation_eval,map_zero]
    simp
  · exact (pinEquation_iff ((0:B),e 0) id).mpr (map_zero e).symm
  · exact (pinEquation_iff (e a,e a) id).mpr rfl

theorem extension_from_compactness {A B : Type v} {D : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (hcompact : ∀ E : Set (Equation B D), EquationFiniteConsistency E →
      ∃ x : B → D, ∀ P ∈ E, SatisfiesEq x P)
    (e : A →+ B) (he : PureAddEmbedding e) (f : A →+ D) :
    ∃ g : B →+ D, ∀ a, g (e a) = f a := by
  obtain ⟨g,hg⟩ := hcompact _ (pure_equations_transfer e he f (extensionEquations e)
    id (id_extensionEquations e))
  have hz : g 0 = 0 := by
    have hv := hg _ ⟨pinEquation ((0:B),(0:A)),Or.inr (Or.inl rfl),rfl⟩
    exact ((pinEquation_iff ((0:B), f 0) g).mp hv).trans (map_zero f)
  have ha (x y : B) : g (x+y) = g x + g y := by
    have hv := hg _ ⟨(additiveEquation x y,0),Or.inl ⟨x,y,rfl⟩,rfl⟩
    change evaluateCoefficients (additiveEquation x y) g = f 0 at hv
    rw [additiveEquation_eval,map_zero] at hv
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hv)).trans (add_comm _ _)
  exact ⟨{ toFun := g, map_zero' := hz, map_add' := ha },fun a =>
    (pinEquation_iff (e a,f a) g).mp (hg _ ⟨pinEquation (e a,a),Or.inr (Or.inr ⟨a,rfl⟩),rfl⟩)⟩

#print axioms extension_from_compactness
end
end IU.Root.Ch17.JointGroups
