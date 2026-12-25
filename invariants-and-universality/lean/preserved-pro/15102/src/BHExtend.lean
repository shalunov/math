import BHRetain

/-!
Exact finite block supports. A projection retains only the chosen
blocks, then takes the difference with a deletion once per block.
Arbitrary linear values on the resulting pieces can be assembled by
pointwise finite sums, without a bound on the number of blocks.
-/
namespace Blocks
open Filter
open scoped Classical
universe u

variable {k A J B D : Type u} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup D] [Module k D] {m : A →ₗ[k] A →ₗ[k] A} {g : J → A} {b : J → B}
  {lie : Bool} {n : ℕ}

theorem retain_word (gen : Width.AlgGenerates m g) (del : Width.BlockDeletes m g b)
    (s : Set B) (r : ℕ) (v : Fin (r+1) → J) :
    retain gen del s (word m r (g ∘ v)) =
      if ↑(Finset.univ.image (b ∘ v)) ⊆ s then word m r (g ∘ v) else 0 := by
  rw [map_word _ (retain_mul gen del s)]
  split
  · next h =>
    have eq : retain gen del s ∘ (g ∘ v) = g ∘ v := funext fun i =>
      retain_keep gen del s _ (h (Finset.mem_image_of_mem (b ∘ v) (Finset.mem_univ i)))
    rw [eq]
  · next h =>
    obtain ⟨j,hj,hout⟩ := Set.not_subset.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact word_zero _ _ _ i (retain_kill gen del s _ hout)

theorem support_projection (gen : Width.AlgGenerates m g) (del : Width.BlockDeletes m g b)
    (s : Finset B) :
    ∃ p : A →ₗ[k] A, ∀ r, ∀ v : Fin (r+1) → J, p (word m r (g ∘ v)) =
      if Finset.univ.image (b ∘ v) = s then word m r (g ∘ v) else 0 := by
  have aux (t : Finset B) : ∃ p : A →ₗ[k] A, ∀ r, ∀ v : Fin (r+1) → J,
      p (word m r (g ∘ v)) = if Finset.univ.image (b ∘ v) ⊆ s ∧ t ⊆ Finset.univ.image (b ∘ v)
        then word m r (g ∘ v) else 0 := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨retain gen del s,fun r v => ?_⟩
      rw [retain_word]
      simp only [Finset.coe_subset,Finset.empty_subset,and_true]
    | @insert i t _ ih =>
      obtain ⟨p,hp⟩ := ih
      refine ⟨p - (retain gen del {i}ᶜ).comp p, fun r v => ?_⟩
      rw [LinearMap.sub_apply,LinearMap.comp_apply,hp]
      have he : ↑(Finset.univ.image (b ∘ v)) ⊆ ({i}ᶜ : Set B) ↔
          i ∉ Finset.univ.image (b ∘ v) := by
        constructor
        · exact fun h hi => h hi rfl
        · rintro h j hj eq
          exact h ((show j = i from eq) ▸ hj)
      simp only [Finset.insert_subset_iff]
      split
      · next h =>
        rw [retain_word]
        by_cases hi : i ∈ Finset.univ.image (b ∘ v) <;>
          simp only [ite_true,ite_false,not_true,not_false_eq_true,sub_zero,sub_self,
            true_and,false_and,h.1,h.2,he,hi]
      · next h =>
        rw [map_zero,sub_zero,ite_eq_right]
        exact fun g' => h ⟨g'.1,g'.2.2⟩
  obtain ⟨p,hp⟩ := aux s
  refine ⟨p,fun r v => ?_⟩
  simp only [hp, ← Finset.Subset.antisymm_iff]

theorem extend_by_support (law : Width.Law lie m) (nil : ∀ v, word m (n+1) v = 0)
    (gen : Width.AlgGenerates m g) (del : Width.BlockDeletes m g b)
    (F : Finset B → A →ₗ[k] D) :
    ∃ Φ : A →ₗ[k] D, ∀ r ≤ n, ∀ v : Fin (r+1) → J,
      Φ (word m r (g ∘ v)) = F (Finset.univ.image (b ∘ v)) (word m r (g ∘ v)) := by
  choose p hp using support_projection gen del
  let P := fun t : Finset (Finset B) => ∑ s ∈ t, (F s).comp (p s)
  have seed (r : ℕ) (v : Fin (r+1) → J) :
      ∀ᶠ t in atTop, P t (word m r (g ∘ v)) =
        F (Finset.univ.image (b ∘ v)) (word m r (g ∘ v)) := by
    let s := Finset.univ.image (b ∘ v)
    apply (eventually_ge_atTop ({s} : Finset (Finset B))).mono
    intro t ht
    have hs : s ∈ t := ht (Finset.mem_singleton_self _)
    unfold P
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem s hs]
    · simp [hp,s]
    · intro i _ hi
      rw [LinearMap.comp_apply,hp,ite_eq_right (Ne.symm hi),map_zero]
  have stable (x : A) : ∃ y, ∀ᶠ t in atTop, P t x = y := by
    have hx : x ∈ Submodule.span k (wordSet m g n) := by
      rw [wordSet_span law nil gen]
      trivial
    refine Submodule.span_induction (p := fun z _ => ∃ y, ∀ᶠ t in atTop, P t z = y)
      ?_ ⟨0,Eventually.of_forall fun _ => map_zero _⟩ ?_ ?_ hx
    · rintro _ ⟨r,_,v,rfl⟩
      exact ⟨_,seed r v⟩
    · rintro a b _ _ ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v,(hu.and hv).mono fun t h => by rw [map_add,h.1,h.2]⟩
    · rintro a x _ ⟨u,hu⟩
      exact ⟨a • u,hu.mono fun t h => by rw [map_smul,h]⟩
  choose f hf using stable
  have add : ∀ x y, f (x+y) = f x + f y := by
    intro x y
    obtain ⟨t,hxy,hx,hy⟩ := ((hf (x+y)).and ((hf x).and (hf y))).exists
    rw [← hxy,map_add,hx,hy]
  have smul : ∀ (a : k) x, f (a • x) = a • f x := by
    intro a x
    obtain ⟨t,hax,hx⟩ := ((hf (a • x)).and (hf x)).exists
    rw [← hax,map_smul,hx]
  refine ⟨{ toFun := f, map_add' := add, map_smul' := smul },?_⟩
  intro r _ v
  obtain ⟨t,ht,hv⟩ := ((hf _).and (seed r v)).exists
  exact ht.symm.trans hv

end Blocks
