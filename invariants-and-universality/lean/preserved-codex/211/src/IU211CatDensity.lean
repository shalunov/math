import TauKU
import IU211Base
import IU211FlipPrefix
import IU211CatAction

/-! Orbit density for the two actual sets of row transformations. -/
open Set Function Filter Topology TopologicalSpace
open InvariantsUniversality.RowPermutation
open scoped Classical
noncomputable section
namespace InvariantsUniversality.RowCore
variable {κ : Type*} {part : ℕ → κ}

/-- Realize a finite output cylinder with prescribed masks on an arbitrary head.
Only finitely many masks need to be changed. -/
theorem flip_hit (x y : Ω) (g : ℕ → ℕ) (S : Set ℕ) {V : Set Ω}
    (o : IsOpen V) (v : mix S (flip g x) y ∈ V) :
    ∃ h : ℕ → ℕ, (∀ i ∈ S, h i = g i) ∧ {i | h i ≠ g i}.Finite ∧ flip h x ∈ V := by
  obtain ⟨D,W,hw,sub⟩ := isOpen_pi_iff.mp o _ v
  have step (i : ℕ) (hi : i ∈ D) (ni : i ∉ S) :
      ∃ k : ℕ, (fun j => x i j != k.testBit j) ∈ W i := by
    have yi : y i ∈ W i := by simpa [mix,ni] using (hw i hi).2
    obtain ⟨J,U,hu,s⟩ := isOpen_pi_iff.mp (hw i hi).1 _ yi
    obtain ⟨n,hn⟩ := (tendsto_finset_range.eventually (eventually_ge_atTop J)).exists
    refine ⟨maskPrefix n (fun j => x i j != y i j),s fun j hj => ?_⟩
    have e := Finset.mem_range.mp (hn hj)
    simpa [maskPrefix_bit e] using (hu j hj).2
  choose! k hk using step
  let h (i : ℕ) := if i ∈ D ∧ i ∉ S then k i else g i
  refine ⟨h,fun i hi => by simp [h,hi],D.finite_toSet.subset ?_,sub ?_⟩
  · intro i hi
    by_contra n
    exact hi (by simp [h,show i ∉ D from n])
  · intro i hi
    by_cases t : i ∈ S
    · have a := (hw i hi).2
      unfold flip at a ⊢
      simpa [h,mix,t] using a
    · unfold flip
      simpa [h,show i ∈ D from hi,t] using hk i hi t

def Visits (part : ℕ → κ) (x : Ω) :=
  ∀ i (D : Window) (U : Set C), IsOpen U → U.Nonempty →
    ∃ j, j ∉ D ∧ part j = part i ∧ x j ∈ U

/-- Every nonempty cylinder occurs on rows in each part, outside any finite set. -/
theorem visits_residual (inf : ∀ i, {j | part j = part i}.Infinite) :
    ∀ᵇ x, Visits part x := by
  obtain ⟨B,c,n,b⟩ := exists_countable_basis C
  have hit (i : ℕ) (D : Window) (V : Set C) (hv : V ∈ B) :
      ∀ᵇ x : Ω, ∃ j, j ∉ D ∧ part j = part i ∧ x j ∈ V := by
    apply residual_of_dense_open
    · simp only [ofPred_exists,ofPred_and]
      refine isOpen_iUnion fun j => IsOpen.inter isOpen_const <|
        IsOpen.inter isOpen_const ((b.isOpen hv).preimage (continuous_apply j))
    · refine dense_iff_inter_open.mpr ?_
      rintro U o ⟨x,xu⟩
      obtain ⟨W,L,hl,s⟩ := isOpen_pi_iff.mp o _ xu
      obtain ⟨j,p,h⟩ := (inf i).exists_notMem_finset (D ∪ W)
      obtain ⟨v,vV⟩ := nonempty_iff_ne_empty.mpr (show V ≠ ∅ from fun e => n (e ▸ hv))
      refine ⟨Function.update x j v,s ?_,j,fun d => h (Finset.mem_union_left _ d),p,by simpa⟩
      intro k hk
      have ne : k ≠ j := by rintro rfl; exact h (Finset.mem_union_right _ hk)
      simpa [ne] using (hl k hk).2
  have h := eventually_countable_forall.mpr fun i =>
    eventually_countable_forall.mpr fun D => (eventually_countable_ball c).mpr (hit i D)
  filter_upwards [h] with x hx
  rintro i D U o ⟨v,hv⟩
  obtain ⟨W,w,_,s⟩ := b.exists_subset_of_mem_open hv o
  obtain ⟨j,hj,p,t⟩ := hx i D W w
  exact ⟨j,hj,p,s t⟩

/-- Extend a prescribed finite restriction of the actual permutation by swapping
images with fresh rows in the same parts, to land inside the requested open set. -/
theorem perm_hit {x : Ω} (hx : Visits part x) (y : Ω) (g : G part) (F : Window)
    {V : Set Ω} (o : IsOpen V) (v : mix F (act (permOf g) x) y ∈ V) :
    ∃ h : G part, (∀ i ∈ F, permOf h i = permOf g i) ∧
      {i | permOf h i ≠ permOf g i}.Finite ∧ act (permOf h) x ∈ V := by
  obtain ⟨D,U,hu,sub⟩ := isOpen_pi_iff.mp o _ v
  suffices ∃ h : G part, (∀ i ∈ F, permOf h i = permOf g i) ∧
      {i | permOf h i ≠ permOf g i}.Finite ∧ ∀ i ∈ D, x (permOf h i) ∈ U i by
    obtain ⟨h,hf,fin,t⟩ := this
    exact ⟨h,hf,fin,sub t⟩
  clear sub
  induction D using Finset.induction_on with
  | empty => exact ⟨g, fun _ _ => rfl,by simp,by simp⟩
  | @insert i D ni ih =>
    obtain ⟨h,hf,fin,t⟩ := ih fun j e => hu j (Finset.mem_insert_of_mem e)
    obtain ⟨uo,uv⟩ := hu i (Finset.mem_insert_self ..)
    by_cases head : i ∈ F
    · refine ⟨h,hf,fin,(Finset.forall_mem_insert _ _ _).mpr ⟨?_,t⟩⟩
      rw [hf i head]
      simpa [mix,head,act] using uv
    let σ := permOf h
    obtain ⟨j,hj,p,vj⟩ := hx i ((F ∪ D).image σ) _ uo ⟨_,uv⟩
    let τ := σ.trans (Equiv.swap (σ i) j)
    have ti : τ i = j := by simp [τ]
    have pt (k) : part (τ k) = part k := by
      change part (Equiv.swap (σ i) j (σ k)) = part k
      have hp (a) : part (σ a) = part a := h.property.2.2 a
      by_cases a : σ k = σ i
      · rw [a,Equiv.swap_apply_left,p,σ.injective a]
      by_cases b : σ k = j
      · rw [b,Equiv.swap_apply_right,hp,← p,← b,hp]
      rw [Equiv.swap_apply_of_ne_of_ne a b,hp]
    have fix (k) (hk : k ∈ F ∪ D) : τ k = σ k := by
      have ne : k ≠ i := fun e => (Finset.mem_union.mp (e ▸ hk)).elim head ni
      exact Equiv.swap_apply_of_ne_of_ne (σ.injective.ne ne)
        (fun e => hj (Finset.mem_image.mpr ⟨k,hk,e⟩))
    refine ⟨ofPerm τ pt,fun k hk =>
      (fix k (Finset.mem_union_left _ hk)).trans (hf k hk),?_,?_⟩
    · refine ((fin.insert i).insert (σ.symm j)).subset ?_
      intro k hk
      by_contra n
      simp only [Set.mem_insert_iff,mem_ofPred_eq,not_or,not_not] at n
      exact hk ((Equiv.swap_apply_of_ne_of_ne (σ.injective.ne n.2.1)
        (fun e => n.1 (σ.eq_symm_apply.mpr e))).trans n.2.2)
    · refine (Finset.forall_mem_insert _ _ _).mpr ⟨?_,?_⟩
      · change x (τ i) ∈ U i
        rwa [ti]
      · intro k hk
        change x (τ k) ∈ U k
        rw [fix k (Finset.mem_union_right _ hk)]
        exact t k hk

end InvariantsUniversality.RowCore
