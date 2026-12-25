import PID.SmithPP
import Mathlib.Order.Zorn
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Pure-injectivity of the reduced power over a countable ring

Adapted over R from JointGroupsFiniteEquationsExact, JointGroupsEquationCompactnessExact
and JointGroupsPureExtensionExact. The extension equations include every scalar in R.
-/

open scoped Classical
namespace PIDVariant
noncomputable section
universe t u v w

abbrev Equation (𝕜 : Type t) [CommRing 𝕜] (V : Type u) (A : Type v) := (V →₀ 𝕜) × A

variable {𝕜 : Type t} [CommRing 𝕜]

def evaluateCoefficients {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (p : V →₀ 𝕜) (x : V → A) : A := p.sum (fun i n => n • x i)

def SatisfiesEq {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (x : V → A) (E : Equation 𝕜 V A) : Prop := evaluateCoefficients E.1 x = E.2

def usedVariables {V : Type u} {A : Type v} (S : Finset (Equation 𝕜 V A)) : Finset V :=
  S.biUnion (fun P => P.1.support)

theorem usedVariables_sub {V : Type u} {A : Type v} {S : Finset (Equation 𝕜 V A)}
    {P : Equation 𝕜 V A} (hP : P ∈ S) : P.1.support ⊆ usedVariables S :=
  fun _ hk => Finset.mem_biUnion.mpr ⟨P,hP,hk⟩

theorem evaluateCoefficients_on_set {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (p : V →₀ 𝕜) (x : V → A) (U : Finset V) (h : p.support ⊆ U) :
    evaluateCoefficients p x = ∑ j ∈ U, p j • x j := by
  unfold evaluateCoefficients
  exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => zero_smul _ _)

def finiteValueExtension {V : Type u} {A : Type v} [Zero A] (U : Finset V)
    (v : U → A) (k : V) : A := if h : k ∈ U then v ⟨k,h⟩ else 0

theorem finiteValueExtension_of_mem {V : Type u} {A : Type v} [Zero A] (U : Finset V)
    (v : U → A) (k : U) : finiteValueExtension U v k.val = v k := by
  rw [finiteValueExtension,dite_eq_left k.property]

theorem evaluateCoefficients_sum_enum {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (p : V →₀ 𝕜) (x : V → A) (U : Finset V) (h : p.support ⊆ U) :
    evaluateCoefficients p x =
      ∑ j : Fin (Fintype.card U), p ((Fintype.equivFin U).symm j).val • x ((Fintype.equivFin U).symm j).val := by
  rw [evaluateCoefficients_on_set p x U h]
  let g (a : U) := p a.val • x a.val
  have he := ((Fintype.equivFin U).symm).sum_comp g
  rw [he,Finset.univ_eq_attach]
  exact (Finset.sum_attach U (fun j => p j • x j)).symm

theorem evaluateCoefficients_with_head {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (p : V →₀ 𝕜) (x : V → A) (U : Finset V) (v : V) (hv : v ∉ U)
    (h : p.support ⊆ insert v U) :
    evaluateCoefficients p x =
      (∑ j : Fin (Fintype.card U), p ((Fintype.equivFin U).symm j).val • x ((Fintype.equivFin U).symm j).val) +
        p v • x v := by
  rw [evaluateCoefficients_on_set p x _ h,Finset.sum_insert hv,add_comm (p v • x v)]
  let g (a : U) := p a.val • x a.val
  have he := ((Fintype.equivFin U).symm).sum_comp g
  rw [he,Finset.univ_eq_attach]
  exact congrArg (fun w : A => w + p v • x v) (Finset.sum_attach U (fun j => p j • x j)).symm

theorem finite_equations_with_head {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (S : Finset (Equation 𝕜 V A)) (v : V) :
    ∃ (P : PPInstance 𝕜 A), ∀ z, z ∈ P.solutions ↔
      ∃ x : V → A, x v = z ∧ ∀ E ∈ S, SatisfiesEq x E := by
  let U := (usedVariables S).erase v
  have hv : v ∉ U := Finset.notMem_erase _ _
  let es : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let eu : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let P : PPInstance 𝕜 A := ⟨⟨Fintype.card S,Fintype.card U,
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

def EquationFiniteConsistency {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (E : Set (Equation 𝕜 V A)) : Prop :=
  ∀ s : Finset (Equation 𝕜 V A), (↑s : Set (Equation 𝕜 V A)) ⊆ E →
    ∃ x : V → A, ∀ P ∈ s, SatisfiesEq x P

def pinEquation (𝕜 : Type t) [CommRing 𝕜] {V : Type u} {A : Type v} (w : V × A) : Equation 𝕜 V A :=
  (Finsupp.single w.1 1,w.2)

theorem pinEquation_iff (𝕜 : Type t) [CommRing 𝕜] {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (w : V × A) (x : V → A) : SatisfiesEq x (pinEquation 𝕜 w) ↔ x w.1 = w.2 := by
  simp [SatisfiesEq,pinEquation,evaluateCoefficients,Finsupp.sum_single_index]

def withPins {V : Type u} {A : Type v} (E : Set (Equation 𝕜 V A)) (P : Set (V × A)) :
    Set (Equation 𝕜 V A) := E ∪ pinEquation 𝕜 '' P

theorem withPins_mono {V : Type u} {A : Type v}
    (E : Set (Equation 𝕜 V A)) {P Q : Set (V × A)} (h : P ⊆ Q) :
    withPins E P ⊆ withPins E Q :=
  Set.union_subset_union_right E (Set.image_mono h)

theorem finite_cover_directed {T : Type u} {I : Type v} {D : Set I} (hD : D.Nonempty)
    (s : Finset T) (R : I → Set T) (hd : DirectedOn (fun a b => R a ⊆ R b) D)
    (h : ∀ x ∈ s, ∃ i ∈ D, x ∈ R i) :
    ∃ i ∈ D, (↑s : Set T) ⊆ R i := by
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨i,hi⟩ := hD
      exact ⟨i,hi,by simp⟩
  | insert x s hxs ih =>
      obtain ⟨i,hi,hR⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      obtain ⟨j,hj,hx⟩ := h x (Finset.mem_insert_self _ _)
      obtain ⟨k,hk,hik,hjk⟩ := hd i hi j hj
      refine ⟨k,hk,fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hjk hx
      · exact hik (hR hy')

theorem consistency_add_one_pin {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (hPP : ∀ F : Set (PPInstance 𝕜 A), FinitePrefixSatisfiable F → ∃ z, ∀ P ∈ F, z ∈ P.solutions)
    {E : Set (Equation 𝕜 V A)} {P : Set (V × A)}
    (hEP : EquationFiniteConsistency (withPins E P)) (v : V) :
    ∃ z, EquationFiniteConsistency (withPins E (insert (v,z) P)) := by
  let I := {s : Finset (Equation 𝕜 V A) // (↑s : Set (Equation 𝕜 V A)) ⊆ withPins E P}
  choose claim hclaim using fun s : I => finite_equations_with_head s.val v
  let F := Set.range claim
  have hF : FinitePrefixSatisfiable F := by
    intro t ht
    choose sel hsel using fun T : t => ht T.property
    let big := t.attach.biUnion (fun T => (sel T).val)
    have hbig : (↑big : Set (Equation 𝕜 V A)) ⊆ withPins E P := by
      intro a ha
      obtain ⟨T,_,hT⟩ := Finset.mem_biUnion.mp ha
      exact (sel T).property hT
    obtain ⟨x,hx⟩ := hEP big hbig
    refine ⟨x v,fun T hT => ?_⟩
    let t' : t := ⟨T,hT⟩
    have hv : x v ∈ (claim (sel t')).solutions :=
      (hclaim (sel t') (x v)).mpr
        ⟨x,rfl,fun a ha => hx a (Finset.mem_biUnion.mpr ⟨t',Finset.mem_attach _ _,ha⟩)⟩
    have hEq : claim (sel t') = T := hsel t'
    rw [← hEq]
    exact hv
  obtain ⟨z,hz⟩ := hPP F hF
  refine ⟨z,fun s hs => ?_⟩
  have hkeep : ((↑(s.erase (pinEquation 𝕜 (v,z)))) : Set (Equation 𝕜 V A)) ⊆ withPins E P := by
    intro a ha
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
    rcases hs hm with hE | ⟨w,hw,hw'⟩
    · exact Or.inl hE
    · rcases Set.mem_insert_iff.mp hw with rfl | hwP
      · exact False.elim (hne hw'.symm)
      · exact Or.inr ⟨w,hwP,hw'⟩
  let s' : I := ⟨s.erase (pinEquation 𝕜 (v,z)),hkeep⟩
  obtain ⟨x,hx,hsol⟩ := (hclaim s' z).mp (hz (claim s') ⟨s',rfl⟩)
  refine ⟨x,fun a ha => ?_⟩
  by_cases h : a = pinEquation 𝕜 (v,z)
  · rw [h]
    exact (pinEquation_iff 𝕜 (v,z) x).mpr hx
  · exact hsol a (Finset.mem_erase.mpr ⟨h,ha⟩)

theorem equations_compact_of_pp {V : Type u} {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (hPP : ∀ F : Set (PPInstance 𝕜 A), FinitePrefixSatisfiable F → ∃ z, ∀ P ∈ F, z ∈ P.solutions)
    (E : Set (Equation 𝕜 V A)) (hE : EquationFiniteConsistency E) :
    ∃ x : V → A, ∀ P ∈ E, SatisfiesEq x P := by
  let T : Set (Set (V × A)) := {P | EquationFiniteConsistency (withPins E P)}
  have h0 : (∅ : Set (V × A)) ∈ T := by simpa [T,withPins] using hE
  obtain ⟨P,_,hP⟩ := zorn_subset_nonempty T (by
    intro c hc hch hn
    obtain ⟨t,ht⟩ := hn
    refine ⟨⋃₀ c,?_,fun k hk => Set.subset_sUnion_of_mem hk⟩
    intro s hs
    have hOne (a : Equation 𝕜 V A) (ha : a ∈ s) : ∃ q ∈ c, a ∈ withPins E q := by
      rcases hs ha with ha | ⟨w,hw,hwe⟩
      · exact ⟨t,ht,Or.inl ha⟩
      · obtain ⟨q,hq,hwq⟩ := Set.mem_sUnion.mp hw
        exact ⟨q,hq,Or.inr ⟨w,hwq,hwe⟩⟩
    obtain ⟨q,hq,hqs⟩ := finite_cover_directed ⟨t,ht⟩ s (withPins E)
      (fun a ha b hb => by
        obtain ⟨d,hd,had,hbd⟩ := hch.directedOn a ha b hb
        exact ⟨d,hd,withPins_mono E had,withPins_mono E hbd⟩) hOne
    exact hc hq s hqs) ∅ h0
  have he (v : V) : ∃ z, (v,z) ∈ P := by
    obtain ⟨z,hz⟩ := consistency_add_one_pin hPP hP.prop v
    exact ⟨z,hP.le_of_ge hz (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  choose x hx using he
  refine ⟨x,fun R hR => ?_⟩
  let s := insert R (R.1.support.image (fun v => pinEquation 𝕜 (v,x v)))
  have hs : (↑s : Set (Equation 𝕜 V A)) ⊆ withPins E P := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Or.inl hR
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha'
      exact Or.inr ⟨(v,x v),hx v,rfl⟩
  obtain ⟨y,hy⟩ := hP.prop s hs
  have hval v (hv : v ∈ R.1.support) : y v = x v :=
    (pinEquation_iff 𝕜 (v,x v) y).mp (hy _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,hv,rfl⟩)))
  have hEval : evaluateCoefficients R.1 x = evaluateCoefficients R.1 y := by
    unfold evaluateCoefficients Finsupp.sum
    exact Finset.sum_congr rfl (fun v hv => congrArg (fun w : A => R.1 v • w) (hval v hv).symm)
  exact hEval.trans (hy R (Finset.mem_insert_self _ _))

def equationMap {V : Type u} {A : Type v} {D : Type w} [AddCommGroup A] [Module 𝕜 A] [AddCommGroup D] [Module 𝕜 D]
    (f : A →ₗ[𝕜] D) (P : Equation 𝕜 V A) : Equation 𝕜 V D := (P.1,f P.2)

theorem pure_finite_rows_transfer {V : Type u} {A B : Type v} {D : Type w}
    [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B] [AddCommGroup D] [Module 𝕜 D] (e : A →ₗ[𝕜] B)
    (he : PureLinearEmbedding e) (f : A →ₗ[𝕜] D) (E : Finset (Equation 𝕜 V A)) (w : V → B)
    (h : ∀ P ∈ E, SatisfiesEq w (equationMap e P)) :
    ∃ x : V → D, ∀ P ∈ E, SatisfiesEq x (equationMap f P) := by
  let U := usedVariables E
  let r : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let v : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let M : LinearSystem 𝕜 (Fintype.card E) (Fintype.card U) :=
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
    [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B] [AddCommGroup D] [Module 𝕜 D] (e : A →ₗ[𝕜] B)
    (he : PureLinearEmbedding e) (f : A →ₗ[𝕜] D) (E : Set (Equation 𝕜 V A)) (w : V → B)
    (h : ∀ P ∈ E, SatisfiesEq w (equationMap e P)) :
    EquationFiniteConsistency (equationMap f '' E) := by
  intro s hs
  have hS (Q : s) : ∃ P ∈ E, equationMap f P = Q.val := hs Q.property
  choose origin hmem heq using hS
  let t := s.attach.image origin
  have ht (P : Equation 𝕜 V A) (hP : P ∈ t) : SatisfiesEq w (equationMap e P) := by
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hP
    exact h _ (hmem Q)
  obtain ⟨x,hx⟩ := pure_finite_rows_transfer e he f t w ht
  refine ⟨x,fun R hR => ?_⟩
  let r : s := ⟨R,hR⟩
  have hh := hx (origin r) (Finset.mem_image.mpr ⟨r,Finset.mem_attach _ _,rfl⟩)
  rw [heq r] at hh
  exact hh

/-- Use the whole diagram of the embedding. In particular it contains
the relations for addition and for multiplication by each scalar. -/
theorem extension_from_compactness {A B : Type v} {D : Type w}
    [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
    [AddCommGroup D] [Module 𝕜 D]
    (hcompact : ∀ E : Set (Equation 𝕜 B D), EquationFiniteConsistency E →
      ∃ x : B → D, ∀ P ∈ E, SatisfiesEq x P)
    (e : A →ₗ[𝕜] B) (he : PureLinearEmbedding e) (f : A →ₗ[𝕜] D) :
    ∃ g : B →ₗ[𝕜] D, ∀ a, g (e a) = f a := by
  let E := {P : Equation 𝕜 B A | SatisfiesEq id (equationMap e P)}
  obtain ⟨g,hg⟩ := hcompact _ (pure_equations_transfer e he f E id (fun _ h => h))
  have hdiagram (p : B →₀ 𝕜) (a : A) (h : Finsupp.linearCombination 𝕜 id p = e a) :
      Finsupp.linearCombination 𝕜 g p = f a :=
    hg _ ⟨(p,a), h, rfl⟩
  have hadd (x y : B) : g (x+y) = g x + g y := by
    have h := hdiagram (Finsupp.single (x+y) 1 - (Finsupp.single x 1 + Finsupp.single y 1))
      0 (by simp [Finsupp.linearCombination_single])
    simpa only [map_sub, map_add, Finsupp.linearCombination_single, one_smul,
      map_zero, sub_eq_zero] using h
  have hsmul (d : 𝕜) (x : B) : g (d • x) = d • g x := by
    have h := hdiagram (Finsupp.single (d • x) 1 - Finsupp.single x d)
      0 (by simp [Finsupp.linearCombination_single])
    simpa only [map_sub, Finsupp.linearCombination_single, one_smul,
      map_zero, sub_eq_zero] using h
  refine ⟨{ toFun := g, map_add' := hadd, map_smul' := hsmul }, fun a => ?_⟩
  change g (e a) = f a
  simpa only [Finsupp.linearCombination_single, one_smul] using
    hdiagram (Finsupp.single (e a) 1) a (by simp [Finsupp.linearCombination_single])

def PureInjectiveIn (R : Type t) [CommRing R] (D : Type u)
    [AddCommGroup D] [Module R D] : Prop :=
  ∀ (A B : Type v) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A →ₗ[R] B), PureLinearEmbedding e →
    ∀ f : A →ₗ[R] D, ∃ g : B →ₗ[R] D, ∀ a, g (e a) = f a

theorem reduced_pure_injective (R : Type t) [CommRing R] [Countable R]
    (L : Type u) [AddCommGroup L] [Module R L] :
    PureInjectiveIn.{t,u,v} R (Reduced R L) := by
  intro A B _ _ _ _ e he f
  exact extension_from_compactness (equations_compact_of_pp pp_compactness_of_reduced) e he f

theorem reduced_diagonal_retract (R : Type t) [CommRing R] [Countable R]
    (L : Type u) [AddCommGroup L] [Module R L] :
    ∃ r : Reduced R (Reduced R L) →ₗ[R] Reduced R L,
      ∀ x, r (sequenceDiagonal R (Reduced R L) x) = x :=
  reduced_pure_injective.{t,u,u} R L _ _ _ (sequenceDiagonal_pure R _) LinearMap.id

#print axioms equations_compact_of_pp
#print axioms extension_from_compactness
#print axioms reduced_pure_injective
#print axioms reduced_diagonal_retract

end
end PIDVariant
