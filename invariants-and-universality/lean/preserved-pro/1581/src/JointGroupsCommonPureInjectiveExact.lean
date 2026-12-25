import JointGroupsArbitraryCyclicStagesExact
import IU1581PureFiniteIntegerSystemLiteralCore
import Mathlib.Order.Zorn

set_option autoImplicit false

section

open scoped Cardinal BigOperators
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem IntegerSystem.sequence_eventual {A : Type u} [AddCommGroup A] {m n : ℕ}
    {M : IntegerSystem m n} {c : Fin m → ℕ → A} {x : Fin n → ℕ → A}
    (h : M.Solves (SequenceQuotient A) (sequenceMk ∘ c) (sequenceMk ∘ x)) :
    ∃ N : ℕ, ∀ k ≥ N, M.Solves A (fun i => c i k) (fun j => x j k) := by
  apply finite_eventual_bound
  intro i
  have hi : sequenceMk (∑ j, M i j • x j) = sequenceMk (c i) := by
    simpa only [map_sum,map_zsmul,Function.comp_apply] using h i
  obtain ⟨k,hk⟩ := (sequenceMk_eq_iff _ _).mp hi
  exact ⟨k,fun l hl => by simpa only [Finset.sum_apply,Pi.smul_apply] using hk l hl⟩

theorem IntegerSystem.sequence_of_eventual {A : Type u} [AddCommGroup A] {m n : ℕ}
    {M : IntegerSystem m n} {c : Fin m → ℕ → A} {x : Fin n → ℕ → A}
    (h : ∃ N : ℕ, ∀ k ≥ N, M.Solves A (fun i => c i k) (fun j => x j k)) :
    M.Solves (SequenceQuotient A) (sequenceMk ∘ c) (sequenceMk ∘ x) := by
  intro i
  simp only [Function.comp_apply,← map_zsmul,← map_sum]
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun k hk => by simpa only [Finset.sum_apply,Pi.smul_apply] using hN k hk i⟩

theorem sequenceDiagonal_pure {A : Type u} [AddCommGroup A] :
    PureAddEmbedding (sequenceDiagonal A) := by
  refine ⟨sequenceDiagonal_injective A,fun m n M c h => ?_⟩
  obtain ⟨y,hy⟩ := h
  choose Y hY using fun j => sequenceMk_surjective (y j)
  have hS : M.Solves (SequenceQuotient A) (sequenceMk ∘ fun i _ => c i) (sequenceMk ∘ Y) := by
    have he : sequenceMk ∘ Y = y := funext hY
    rw [he]
    exact hy
  obtain ⟨N,hN⟩ := IntegerSystem.sequence_eventual hS
  exact ⟨fun j => Y j N,hN N le_rfl⟩

theorem AdditiveStages.seqEmbedding_pure {A L : Type u} [AddCommGroup A] [AddCommGroup L]
    (S : AdditiveStages A) (e : ∀ k, S.level k →+ L) (r : ∀ k, L →+ S.level k)
    (hR : ∀ k x, r k (e k x) = x) : PureAddEmbedding (S.seqEmbedding e) := by
  refine ⟨S.seqEmbedding_injective e (fun k => (show Function.LeftInverse (r k) (e k) from hR k).injective),
    fun m n M c h => ?_⟩
  obtain ⟨y,hy⟩ := h
  choose Y hY using fun j => sequenceMk_surjective (y j)
  have hS : M.Solves (SequenceQuotient L) (sequenceMk ∘ S.threadValue e ∘ c)
      (sequenceMk ∘ Y) := by
    have he : sequenceMk ∘ Y = y := funext hY
    rw [he]
    exact hy
  obtain ⟨K,hK⟩ := IntegerSystem.sequence_eventual hS
  obtain ⟨N,hN⟩ := finite_eventual_bound (fun i k => c i ∈ S.level k) (fun i => by
    obtain ⟨ki,hki⟩ := S.covers (c i)
    exact ⟨ki,fun l hl => S.mono hl hki⟩)
  let l := max K N
  have hEl (i : Fin m) := hN l (le_max_right _ _) i
  have hC (i : Fin m) :
      r l (S.threadValue e (c i) l) = ⟨c i,hEl i⟩ := by
    rw [S.threadValue_in e (c i) l (hEl i),hR]
  have hv := (hK l (le_max_left _ _)).map (r l)
  have hv' := hv.map (S.level l).subtype
  refine ⟨fun j => ((r l (Y j l)) : A),fun i => ?_⟩
  have hi := hv' i
  simp only [Function.comp_apply,hC] at hi
  exact hi

end
end IU.Root.Ch17.JointGroups

end

section

open scoped BigOperators
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure PPShape where
  rows : ℕ
  aux : ℕ
  matrix : IntegerSystem rows aux
  head : Fin rows → ℤ

instance : Countable PPShape := by
  let code (S : PPShape) : Σ m : ℕ, Σ n : ℕ, (Fin m → Fin n → ℤ) × (Fin m → ℤ) :=
    ⟨S.rows,S.aux,S.matrix,S.head⟩
  exact Function.Injective.countable (f:=code) (by
    intro x y h
    cases x
    cases y
    cases h
    rfl)

def PPShape.Solves (A : Type u) [AddCommGroup A] (S : PPShape)
    (c : Fin S.rows → A) (x : A) (y : Fin S.aux → A) : Prop :=
  ∀ i, (∑ j, S.matrix i j • y j) + S.head i • x = c i

def PPShape.fiber (A : Type u) [AddCommGroup A] (S : PPShape)
    (c : Fin S.rows → A) : Set A := {x | ∃ y, S.Solves A c x y}

theorem PPShape.fiber_subset_of_intersects {A : Type u} [AddCommGroup A] (S : PPShape)
    {c₁ c₂ : Fin S.rows → A} {x : A} (h₁ : x ∈ S.fiber A c₁) (h₂ : x ∈ S.fiber A c₂) :
    S.fiber A c₁ ⊆ S.fiber A c₂ := by
  obtain ⟨y₁,h₁⟩ := h₁
  obtain ⟨y₂,h₂⟩ := h₂
  intro z hz
  obtain ⟨y,h⟩ := hz
  refine ⟨fun j => y j + y₂ j - y₁ j,fun i => ?_⟩
  calc
    (∑ j, S.matrix i j • (y j + y₂ j - y₁ j)) + S.head i • z =
        ((∑ j, S.matrix i j • y j) + S.head i • z) +
        ((∑ j, S.matrix i j • y₂ j) + S.head i • x) -
        ((∑ j, S.matrix i j • y₁ j) + S.head i • x) := by
          simp only [smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
          abel
    _ = c₂ i := by rw [h i,h₂ i,h₁ i,add_sub_cancel_left]

def PPInstance (A : Type u) := Σ S : PPShape, Fin S.rows → A

def PPInstance.solutions {A : Type u} [AddCommGroup A] (P : PPInstance A) : Set A :=
  P.1.fiber A P.2

def FinitePrefixSatisfiable {A : Type u} [AddCommGroup A] (F : Set (PPInstance A)) : Prop :=
  ∀ s : Finset (PPInstance A), (↑s : Set (PPInstance A)) ⊆ F →
    ∃ x : A, ∀ P ∈ s, x ∈ P.solutions

theorem PPShape.sequence_eventual {A : Type u} [AddCommGroup A] {S : PPShape}
    {c : Fin S.rows → ℕ → A} {x : ℕ → A} {y : Fin S.aux → ℕ → A}
    (h : S.Solves (SequenceQuotient A) (sequenceMk ∘ c) (sequenceMk x) (sequenceMk ∘ y)) :
    ∃ N : ℕ, ∀ k ≥ N, S.Solves A (fun i => c i k) (x k) (fun j => y j k) := by
  apply finite_eventual_bound
  intro i
  have hi : sequenceMk ((∑ j, S.matrix i j • y j) + S.head i • x) = sequenceMk (c i) := by
    simpa only [map_add,map_sum,map_zsmul,Function.comp_apply] using h i
  obtain ⟨k,hk⟩ := (sequenceMk_eq_iff _ _).mp hi
  exact ⟨k,fun l hl => by simpa only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply] using hk l hl⟩

theorem PPShape.sequence_of_eventual {A : Type u} [AddCommGroup A] {S : PPShape}
    {c : Fin S.rows → ℕ → A} {x : ℕ → A} {y : Fin S.aux → ℕ → A}
    (h : ∃ N : ℕ, ∀ k ≥ N, S.Solves A (fun i => c i k) (x k) (fun j => y j k)) :
    S.Solves (SequenceQuotient A) (sequenceMk ∘ c) (sequenceMk x) (sequenceMk ∘ y) := by
  intro i
  simp only [Function.comp_apply,← map_zsmul,← map_sum,← map_add]
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun k hk => by simpa only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply] using hN k hk i⟩

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def finiteReadyLengths (cut : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range (k+1)).filter (fun n => cut n ≤ k)

theorem finiteReadyLengths_spec {cut : ℕ → ℕ} {k n : ℕ}
    (h : n ∈ finiteReadyLengths cut k) : cut n ≤ k := (Finset.mem_filter.mp h).2

def chosenReadyLength (cut : ℕ → ℕ) (k : ℕ) : Option {n // cut n ≤ k} :=
  if h : (finiteReadyLengths cut k).Nonempty then
    some ⟨(finiteReadyLengths cut k).max' h,
      finiteReadyLengths_spec (Finset.max'_mem _ _)⟩
  else none

theorem chosenReadyLength_eventual (cut : ℕ → ℕ) (i : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, ∃ p : {n // cut n ≤ k},
      chosenReadyLength cut k = some p ∧ i < p.val := by
  refine ⟨max (i+1) (cut (i+1)),fun k hk => ?_⟩
  have hM : i+1 ∈ finiteReadyLengths cut k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hk)),
      (le_max_right _ _).trans hk⟩
  let hp : (finiteReadyLengths cut k).Nonempty := ⟨_,hM⟩
  refine ⟨⟨(finiteReadyLengths cut k).max' hp,
    finiteReadyLengths_spec (Finset.max'_mem _ _)⟩,by simp [chosenReadyLength,hp],?_⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_max' _ _ hM)

theorem countable_pp_compactness_of_sequenceQuotient {A : Type u} [AddCommGroup A]
    (F : ℕ → PPInstance (SequenceQuotient A))
    (h : ∀ n, ∃ x, ∀ i < n, x ∈ (F i).solutions) :
    ∃ x, ∀ i, x ∈ (F i).solutions := by
  choose x hx using h
  choose y hy using hx
  choose X hX using fun n => sequenceMk_surjective (x n)
  choose Y hY using fun n i hi j => sequenceMk_surjective (y n i hi j)
  choose C hC using fun i j => sequenceMk_surjective ((F i).2 j)
  have he (n : ℕ) (i : Fin n) : ∃ N : ℕ, ∀ k ≥ N,
      (F i.val).1.Solves A (fun j => C i.val j k) (X n k)
        (fun j => Y n i.val i.isLt j k) := by
    apply PPShape.sequence_eventual
    have hp : sequenceMk ∘ C i.val = (F i.val).2 := funext (hC i.val)
    have hq : sequenceMk ∘ Y n i.val i.isLt = y n i.val i.isLt :=
      funext (hY n i.val i.isLt)
    rw [hp,hq,hX n]
    exact hy n i.val i.isLt
  choose cut hcut using fun n => finite_eventual_bound _ (he n)
  let x₀ (k : ℕ) : A :=
    match chosenReadyLength cut k with
    | none => 0
    | some p => X p.val k
  let y₀ (i : ℕ) (j : Fin (F i).1.aux) (k : ℕ) : A :=
    match chosenReadyLength cut k with
    | none => 0
    | some p => if hi : i < p.val then Y p.val i hi j k else 0
  refine ⟨sequenceMk x₀,fun i => ⟨sequenceMk ∘ y₀ i,?_⟩⟩
  have hc : sequenceMk ∘ C i = (F i).2 := funext (hC i)
  rw [← hc]
  apply PPShape.sequence_of_eventual
  obtain ⟨N,hN⟩ := chosenReadyLength_eventual cut i
  refine ⟨N,fun k hk => ?_⟩
  obtain ⟨p,hp,hi⟩ := hN k hk
  have hxx : x₀ k = X p.val k := by simp [x₀,hp]
  have hyy : (fun j => y₀ i j k) = (fun j => Y p.val i hi j k) := by
    funext j
    simp [y₀,hp,hi]
  rw [hxx,hyy]
  exact hcut p.val k p.property ⟨i,hi⟩

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem PPInstance.fiber_subset_of_same_shape {A : Type u} [AddCommGroup A]
    (P Q : PPInstance A) (h : P.1 = Q.1) {x : A}
    (hp : x ∈ P.solutions) (hq : x ∈ Q.solutions) : P.solutions ⊆ Q.solutions := by
  rcases P with ⟨S,c⟩
  rcases Q with ⟨T,d⟩
  change S = T at h
  subst T
  exact PPShape.fiber_subset_of_intersects S hp hq

theorem pp_compactness_of_sequenceQuotient {A : Type u} [AddCommGroup A]
    (F : Set (PPInstance (SequenceQuotient A))) (hF : FinitePrefixSatisfiable F) :
    ∃ x, ∀ P ∈ F, x ∈ P.solutions := by
  by_cases h0 : F.Nonempty
  · obtain ⟨P₀,hP₀⟩ := h0
    obtain ⟨f,hfi⟩ := exists_injective_nat PPShape
    let G (k : ℕ) : PPInstance (SequenceQuotient A) :=
      if h : ∃ P ∈ F, f P.1 = k then h.choose else P₀
    have hG (k : ℕ) : G k ∈ F := by
      unfold G
      split_ifs with h
      · exact h.choose_spec.1
      · exact hP₀
    have hg (P : PPInstance (SequenceQuotient A)) (hP : P ∈ F) :
        (G (f P.1)).1 = P.1 := by
      have h : ∃ Q ∈ F, f Q.1 = f P.1 := ⟨P,hP,rfl⟩
      apply hfi
      unfold G
      rw [dite_eq_left h]
      exact h.choose_spec.2
    have hs (n : ℕ) : ∃ x, ∀ i < n, x ∈ (G i).solutions := by
      obtain ⟨x,hx⟩ := hF ((Finset.range n).image G) (by
        intro z hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
        exact hG i)
      exact ⟨x,fun i hi => hx (G i) (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)⟩
    obtain ⟨x,hx⟩ := countable_pp_compactness_of_sequenceQuotient G hs
    refine ⟨x,fun P hP => ?_⟩
    let Q := G (f P.1)
    obtain ⟨y,hy⟩ := hF {P,Q} (by
      intro z hz
      change z ∈ ({P,Q} : Finset _) at hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hP
      · exact hG _)
    exact PPInstance.fiber_subset_of_same_shape Q P (hg P hP)
      (hy Q (by simp)) (hy P (by simp)) (hx (f P.1))
  · exact ⟨0,fun P hP => False.elim (h0 ⟨P,hP⟩)⟩

end
end IU.Root.Ch17.JointGroups

end

section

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

end
end IU.Root.Ch17.JointGroups

end

section

open scoped BigOperators Classical
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def EquationFiniteConsistency {V : Type u} {A : Type v} [AddCommGroup A]
    (E : Set (Equation V A)) : Prop :=
  ∀ s : Finset (Equation V A), (↑s : Set (Equation V A)) ⊆ E →
    ∃ x : V → A, ∀ P ∈ s, SatisfiesEq x P

def pinEquation {V : Type u} {A : Type v} (w : V × A) : Equation V A :=
  (Finsupp.single w.1 1,w.2)

theorem pinEquation_iff {V : Type u} {A : Type v} [AddCommGroup A]
    (w : V × A) (x : V → A) : SatisfiesEq x (pinEquation w) ↔ x w.1 = w.2 := by
  simp [SatisfiesEq,pinEquation,evaluateCoefficients,Finsupp.sum_single_index]

def withPins {V : Type u} {A : Type v} (E : Set (Equation V A)) (P : Set (V × A)) :
    Set (Equation V A) := E ∪ pinEquation '' P

theorem withPins_mono {V : Type u} {A : Type v}
    (E : Set (Equation V A)) {P Q : Set (V × A)} (h : P ⊆ Q) :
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

theorem consistency_add_one_pin {V : Type u} {A : Type v} [AddCommGroup A]
    (hPP : ∀ F : Set (PPInstance A), FinitePrefixSatisfiable F → ∃ z, ∀ P ∈ F, z ∈ P.solutions)
    {E : Set (Equation V A)} {P : Set (V × A)}
    (hEP : EquationFiniteConsistency (withPins E P)) (v : V) :
    ∃ z, EquationFiniteConsistency (withPins E (insert (v,z) P)) := by
  let I := {s : Finset (Equation V A) // (↑s : Set (Equation V A)) ⊆ withPins E P}
  choose claim hclaim using fun s : I => finite_equations_with_head s.val v
  let F := Set.range claim
  have hF : FinitePrefixSatisfiable F := by
    intro t ht
    choose sel hsel using fun T : t => ht T.property
    let big := t.attach.biUnion (fun T => (sel T).val)
    have hbig : (↑big : Set (Equation V A)) ⊆ withPins E P := by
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
  have hkeep : ((↑(s.erase (pinEquation (v,z)))) : Set (Equation V A)) ⊆ withPins E P := by
    intro a ha
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
    rcases hs hm with hE | ⟨w,hw,hw'⟩
    · exact Or.inl hE
    · rcases Set.mem_insert_iff.mp hw with rfl | hwP
      · exact False.elim (hne hw'.symm)
      · exact Or.inr ⟨w,hwP,hw'⟩
  let s' : I := ⟨s.erase (pinEquation (v,z)),hkeep⟩
  obtain ⟨x,hx,hsol⟩ := (hclaim s' z).mp (hz (claim s') ⟨s',rfl⟩)
  refine ⟨x,fun a ha => ?_⟩
  by_cases h : a = pinEquation (v,z)
  · rw [h]
    exact (pinEquation_iff (v,z) x).mpr hx
  · exact hsol a (Finset.mem_erase.mpr ⟨h,ha⟩)

theorem equations_compact_of_pp {V : Type u} {A : Type v} [AddCommGroup A]
    (hPP : ∀ F : Set (PPInstance A), FinitePrefixSatisfiable F → ∃ z, ∀ P ∈ F, z ∈ P.solutions)
    (E : Set (Equation V A)) (hE : EquationFiniteConsistency E) :
    ∃ x : V → A, ∀ P ∈ E, SatisfiesEq x P := by
  let T : Set (Set (V × A)) := {P | EquationFiniteConsistency (withPins E P)}
  have h0 : (∅ : Set (V × A)) ∈ T := by simpa [T,withPins] using hE
  obtain ⟨P,_,hP⟩ := zorn_subset_nonempty T (by
    intro c hc hch hn
    obtain ⟨t,ht⟩ := hn
    refine ⟨⋃₀ c,?_,fun k hk => Set.subset_sUnion_of_mem hk⟩
    intro s hs
    have hOne (a : Equation V A) (ha : a ∈ s) : ∃ q ∈ c, a ∈ withPins E q := by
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
  let s := insert R (R.1.support.image (fun v => pinEquation (v,x v)))
  have hs : (↑s : Set (Equation V A)) ⊆ withPins E P := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Or.inl hR
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha'
      exact Or.inr ⟨(v,x v),hx v,rfl⟩
  obtain ⟨y,hy⟩ := hP.prop s hs
  have hval v (hv : v ∈ R.1.support) : y v = x v :=
    (pinEquation_iff (v,x v) y).mp (hy _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,hv,rfl⟩)))
  have hEval : evaluateCoefficients R.1 x = evaluateCoefficients R.1 y := by
    unfold evaluateCoefficients Finsupp.sum
    exact Finset.sum_congr rfl (fun v hv => congrArg (fun w : A => R.1 v • w) (hval v hv).symm)
  exact hEval.trans (hy R (Finset.mem_insert_self _ _))

end
end IU.Root.Ch17.JointGroups

end

section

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

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def PureInjectiveIn (D : Type u) [AddCommGroup D] : Prop :=
  ∀ (A B : Type v) [AddCommGroup A] [AddCommGroup B] (e : A →+ B),
    PureAddEmbedding e → ∀ f : A →+ D, ∃ g : B →+ D, ∀ a, g (e a) = f a

theorem sequenceQuotient_pure_injective (L : Type u) [AddCommGroup L] :
    PureInjectiveIn.{u,v} (SequenceQuotient L) := by
  intro A B _ _ e he f
  exact extension_from_compactness (equations_compact_of_pp pp_compactness_of_sequenceQuotient) e he f

theorem sequenceQuotient_diagonal_retract (L : Type u) [AddCommGroup L] :
    ∃ R : SequenceQuotient (SequenceQuotient L) →+ SequenceQuotient L,
      ∀ x, R (sequenceDiagonal (SequenceQuotient L) x) = x :=
  sequenceQuotient_pure_injective.{u,u} L _ _ _ sequenceDiagonal_pure (AddMonoidHom.id _)

end
end IU.Root.Ch17.JointGroups

end

#print axioms IU.Root.Ch17.JointGroups.sequenceQuotient_diagonal_retract
