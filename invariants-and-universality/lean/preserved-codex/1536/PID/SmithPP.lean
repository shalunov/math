import PID.Smith
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.Abel

/-!
# One-variable projections in a reduced power

Adapted over R from JointGroupsPPShapeExact, JointGroupsPPCountableExact,
and JointGroupsPPSaturationExact. Countability is used to enumerate shapes,
while the parameter module can have arbitrary cardinality.
-/

open scoped Classical
namespace PIDVariant
noncomputable section
universe t u
variable {𝕜 : Type t}

structure PPShape (𝕜 : Type t) where
  rows : ℕ
  aux : ℕ
  matrix : LinearSystem 𝕜 rows aux
  head : Fin rows → 𝕜

instance [Countable 𝕜] : Countable (PPShape 𝕜) := by
  let code (S : PPShape 𝕜) : Σ m : ℕ, Σ n : ℕ, (Fin m → Fin n → 𝕜) × (Fin m → 𝕜) :=
    ⟨S.rows,S.aux,S.matrix,S.head⟩
  exact Function.Injective.countable (f:=code) (by
    intro x y h
    cases x
    cases y
    cases h
    rfl)

variable [CommRing 𝕜]

def PPShape.Solves (A : Type u) [AddCommGroup A] [Module 𝕜 A] (S : PPShape 𝕜)
    (c : Fin S.rows → A) (x : A) (y : Fin S.aux → A) : Prop :=
  ∀ i, (∑ j, S.matrix i j • y j) + S.head i • x = c i

def PPShape.fiber (A : Type u) [AddCommGroup A] [Module 𝕜 A] (S : PPShape 𝕜)
    (c : Fin S.rows → A) : Set A := {x | ∃ y, S.Solves A c x y}

theorem PPShape.fiber_subset_of_intersects {A : Type u} [AddCommGroup A] [Module 𝕜 A] (S : PPShape 𝕜)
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

def PPInstance (𝕜 : Type t) (A : Type u) := Σ S : PPShape 𝕜, Fin S.rows → A

def PPInstance.solutions {A : Type u} [AddCommGroup A] [Module 𝕜 A] (P : PPInstance 𝕜 A) : Set A :=
  P.1.fiber A P.2

def FinitePrefixSatisfiable {A : Type u} [AddCommGroup A] [Module 𝕜 A] (F : Set (PPInstance 𝕜 A)) : Prop :=
  ∀ s : Finset (PPInstance 𝕜 A), (↑s : Set (PPInstance 𝕜 A)) ⊆ F →
    ∃ x : A, ∀ P ∈ s, x ∈ P.solutions

theorem PPShape.sequence_eventual {A : Type u} [AddCommGroup A] [Module 𝕜 A] {S : PPShape 𝕜}
    {c : Fin S.rows → ℕ → A} {x : ℕ → A} {y : Fin S.aux → ℕ → A}
    (h : S.Solves (Reduced 𝕜 A) (sequenceMk 𝕜 A ∘ c) (sequenceMk 𝕜 A x) (sequenceMk 𝕜 A ∘ y)) :
    ∃ N : ℕ, ∀ k ≥ N, S.Solves A (fun i => c i k) (x k) (fun j => y j k) := by
  apply finite_eventual_bound
  intro i
  have hi : sequenceMk 𝕜 A ((∑ j, S.matrix i j • y j) + S.head i • x) = sequenceMk 𝕜 A (c i) := by
    simpa only [map_add,map_sum,map_smul,Function.comp_apply] using h i
  obtain ⟨k,hk⟩ := (sequenceMk_eq_iff 𝕜 _ _).mp hi
  exact ⟨k,fun l hl => by simpa only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply] using hk l hl⟩

theorem PPShape.sequence_of_eventual {A : Type u} [AddCommGroup A] [Module 𝕜 A] {S : PPShape 𝕜}
    {c : Fin S.rows → ℕ → A} {x : ℕ → A} {y : Fin S.aux → ℕ → A}
    (h : ∃ N : ℕ, ∀ k ≥ N, S.Solves A (fun i => c i k) (x k) (fun j => y j k)) :
    S.Solves (Reduced 𝕜 A) (sequenceMk 𝕜 A ∘ c) (sequenceMk 𝕜 A x) (sequenceMk 𝕜 A ∘ y) := by
  intro i
  simp only [Function.comp_apply,← map_smul,← map_sum,← map_add]
  apply (sequenceMk_eq_iff 𝕜 _ _).mpr
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun k hk => by simpa only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply] using hN k hk i⟩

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

theorem countable_pp_compactness_of_reduced {A : Type u} [AddCommGroup A] [Module 𝕜 A]
    (F : ℕ → PPInstance 𝕜 (Reduced 𝕜 A))
    (h : ∀ n, ∃ x, ∀ i < n, x ∈ (F i).solutions) :
    ∃ x, ∀ i, x ∈ (F i).solutions := by
  choose x hx using h
  choose y hy using hx
  choose X hX using fun n => sequenceMk_surjective 𝕜 (x n)
  choose Y hY using fun n i hi j => sequenceMk_surjective 𝕜 (y n i hi j)
  choose C hC using fun i j => sequenceMk_surjective 𝕜 ((F i).2 j)
  have he (n : ℕ) (i : Fin n) : ∃ N : ℕ, ∀ k ≥ N,
      (F i.val).1.Solves A (fun j => C i.val j k) (X n k)
        (fun j => Y n i.val i.isLt j k) := by
    apply PPShape.sequence_eventual
    have hp : sequenceMk 𝕜 A ∘ C i.val = (F i.val).2 := funext (hC i.val)
    have hq : sequenceMk 𝕜 A ∘ Y n i.val i.isLt = y n i.val i.isLt :=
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
  refine ⟨sequenceMk 𝕜 A x₀,fun i => ⟨sequenceMk 𝕜 A ∘ y₀ i,?_⟩⟩
  have hc : sequenceMk 𝕜 A ∘ C i = (F i).2 := funext (hC i)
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

theorem PPInstance.fiber_subset_of_same_shape {A : Type u} [AddCommGroup A] [Module 𝕜 A]
    (P Q : PPInstance 𝕜 A) (h : P.1 = Q.1) {x : A}
    (hp : x ∈ P.solutions) (hq : x ∈ Q.solutions) : P.solutions ⊆ Q.solutions := by
  rcases P with ⟨S,c⟩
  rcases Q with ⟨T,d⟩
  change S = T at h
  subst T
  exact PPShape.fiber_subset_of_intersects S hp hq

theorem pp_compactness_of_reduced [Countable 𝕜] {A : Type u} [AddCommGroup A] [Module 𝕜 A]
    (F : Set (PPInstance 𝕜 (Reduced 𝕜 A))) (hF : FinitePrefixSatisfiable F) :
    ∃ x, ∀ P ∈ F, x ∈ P.solutions := by
  by_cases h0 : F.Nonempty
  · obtain ⟨P₀,hP₀⟩ := h0
    obtain ⟨f,hfi⟩ := exists_injective_nat (PPShape 𝕜)
    let G (k : ℕ) : PPInstance 𝕜 (Reduced 𝕜 A) :=
      if h : ∃ P ∈ F, f P.1 = k then h.choose else P₀
    have hG (k : ℕ) : G k ∈ F := by
      unfold G
      split_ifs with h
      · exact h.choose_spec.1
      · exact hP₀
    have hg (P : PPInstance 𝕜 (Reduced 𝕜 A)) (hP : P ∈ F) :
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
    obtain ⟨x,hx⟩ := countable_pp_compactness_of_reduced G hs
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

#print axioms PPShape.fiber_subset_of_intersects
#print axioms countable_pp_compactness_of_reduced
#print axioms pp_compactness_of_reduced

end
end PIDVariant
