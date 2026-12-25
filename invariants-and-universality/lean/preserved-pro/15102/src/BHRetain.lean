import BHSpan

/-! Arbitrary sets of blocks can be retained. Finite cuts stabilize
on every element because elements have finite algebra expressions. -/
namespace Blocks
open Filter
open scoped Classical
universe u

variable {k A J B : Type u} [Field k] [AddCommGroup A] [Module k A]
  {m : A →ₗ[k] A →ₗ[k] A} {g : J → A} {b : J → B}

theorem finite_delete (del : Width.BlockDeletes m g b) (t : Finset B) :
    ∃ f : A →ₗ[k] A, (∀ x y, f (m x y) = m (f x) (f y)) ∧
      ∀ j, f (g j) = if b j ∈ t then 0 else g j := by
  induction t using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, fun _ _ => rfl, fun j => by simp⟩
  | @insert i t _ ih =>
    obtain ⟨f,hf,hg⟩ := ih
    obtain ⟨d,hd,kill,keep⟩ := del i
    refine ⟨d.comp f, fun x y => by simp only [LinearMap.comp_apply,hf,hd],?_⟩
    intro j
    rw [LinearMap.comp_apply,hg]
    by_cases hi : b j = i
    · by_cases ht : b j ∈ t
      · rw [ite_eq_left ht,map_zero,ite_eq_left (Finset.mem_insert.mpr (Or.inl hi))]
      · rw [ite_eq_right ht,kill j hi,ite_eq_left (Finset.mem_insert.mpr (Or.inl hi))]
    · by_cases ht : b j ∈ t <;> simp [hi,ht,keep j hi]

theorem exists_retain (gen : Width.AlgGenerates m g) (del : Width.BlockDeletes m g b)
    (s : Set B) : ∃ p : A →ₗ[k] A, (∀ x y, p (m x y) = m (p x) (p y)) ∧
      ∀ j, p (g j) = if b j ∈ s then g j else 0 := by
  choose d hd hg using fun t : Finset B => finite_delete del (t.filter (· ∉ s))
  have seed (j : J) : ∀ᶠ t in atTop, d t (g j) = if b j ∈ s then g j else 0 := by
    apply (eventually_ge_atTop ({b j} : Finset B)).mono
    intro t ht
    have hj : b j ∈ t := ht (Finset.mem_singleton_self _)
    rw [hg]
    by_cases h : b j ∈ s <;> simp [h,hj]
  have stable : ∀ x, ∃ y, ∀ᶠ t in atTop, d t x = y := by
    refine gen (fun x => ∃ y, ∀ᶠ t in atTop, d t x = y)
      ⟨0,Eventually.of_forall fun _ => map_zero _⟩ (fun j => ⟨_,seed j⟩) ?_ ?_ ?_
    · rintro x y ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v,(hu.and hv).mono fun t h => by rw [map_add,h.1,h.2]⟩
    · rintro a x ⟨u,hu⟩
      exact ⟨a • u,hu.mono fun t h => by rw [map_smul,h]⟩
    · rintro x y ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨m u v,(hu.and hv).mono fun t h => by rw [hd,h.1,h.2]⟩
  choose p hp using stable
  have add : ∀ x y, p (x+y) = p x + p y := by
    intro x y
    obtain ⟨t,hxy,hx,hy⟩ := ((hp (x+y)).and ((hp x).and (hp y))).exists
    rw [← hxy,map_add,hx,hy]
  have smul : ∀ (a : k) x, p (a • x) = a • p x := by
    intro a x
    obtain ⟨t,hax,hx⟩ := ((hp (a • x)).and (hp x)).exists
    rw [← hax,map_smul,hx]
  refine ⟨{ toFun := p, map_add' := add, map_smul' := smul },?_,?_⟩
  · intro x y
    obtain ⟨t,hxy,hx,hy⟩ := ((hp (m x y)).and ((hp x).and (hp y))).exists
    change p (m x y) = m (p x) (p y)
    rw [← hxy,hd,hx,hy]
  · intro j
    obtain ⟨t,ht,hj⟩ := ((hp (g j)).and (seed j)).exists
    exact ht.symm.trans hj

variable (gen : Width.AlgGenerates m g) (del : Width.BlockDeletes m g b)

noncomputable def retain (s : Set B) : A →ₗ[k] A :=
  Classical.choose (exists_retain gen del s)

theorem retain_mul (s : Set B) (x y : A) :
    retain gen del s (m x y) = m (retain gen del s x) (retain gen del s y) :=
  (Classical.choose_spec (exists_retain gen del s)).1 x y

theorem retain_keep (s : Set B) (j : J) (h : b j ∈ s) :
    retain gen del s (g j) = g j :=
  ((Classical.choose_spec (exists_retain gen del s)).2 j).trans (ite_eq_left h)

theorem retain_kill (s : Set B) (j : J) (h : b j ∉ s) :
    retain gen del s (g j) = 0 :=
  ((Classical.choose_spec (exists_retain gen del s)).2 j).trans (ite_eq_right h)

theorem retain_inter (s t : Set B) (x : A) :
    retain gen del s (retain gen del t x) = retain gen del (s ∩ t) x := by
  refine gen (fun z => retain gen del s (retain gen del t z) = retain gen del (s ∩ t) z)
    (by simp) ?_ ?_ ?_ ?_ x
  · intro j
    by_cases ht : b j ∈ t
    · rw [retain_keep gen del t j ht]
      by_cases hs : b j ∈ s
      · rw [retain_keep gen del s j hs, retain_keep gen del (s ∩ t) j ⟨hs,ht⟩]
      · rw [retain_kill gen del s j hs, retain_kill gen del (s ∩ t) j (fun h => hs h.1)]
    · rw [retain_kill gen del t j ht,map_zero,
        retain_kill gen del (s ∩ t) j (fun h => ht h.2)]
  · intro y z hy hz
    simp only [map_add,hy,hz]
  · intro a y hy
    simp only [map_smul,hy]
  · intro y z hy hz
    simp only [retain_mul,hy,hz]

end Blocks
