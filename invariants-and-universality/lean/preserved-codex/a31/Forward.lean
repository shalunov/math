import Base

open SimpleGraph

namespace CofiniteChain

variable {V : Type*} {H : SimpleGraph V} {n : ℕ}

private lemma constant_of_preconnected {α : Sort*} (hc : H.Preconnected)
    (f : V → α) (h : ∀ ⦃x y⦄, H.Adj x y → f x = f y) (u v : V) : f u = f v := by
  obtain ⟨p⟩ := hc u v
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (h ha).trans ih

variable {s : Set (ℕ × Fin (n + 1))} {a b c : ℕ × Fin (n + 1)}

/-- A connected set in the host lies in a single path copy. -/
theorem same_copy (hc : ((U n).induce s).Connected) (ha : a ∈ s) (hb : b ∈ s) :
    a.1 = b.1 :=
  constant_of_preconnected hc.preconnected (fun x => x.val.1)
    (fun _ _ h => h.1) ⟨a, ha⟩ ⟨b, hb⟩

/-- Interval property. A missing vertex cannot separate two points of the set
in its own copy, since every edge takes a single step. -/
theorem same_side (hc : ((U n).induce s).Connected) (ha : a ∈ s) (hb : b ∈ s)
    (heq : a.1 = c.1) (hmiss : c ∉ s) :
    a.2.val < c.2.val ↔ b.2.val < c.2.val := by
  have hne (x : s) : x.val.2.val ≠ c.2.val := by
    intro h
    have hxc : x.val = c :=
      Prod.ext ((same_copy hc x.property ha).trans heq) (Fin.ext h)
    exact hmiss (hxc ▸ x.property)
  apply Iff.of_eq
  refine constant_of_preconnected hc.preconnected (fun x => x.val.2.val < c.2.val)
    ?_ ⟨a, ha⟩ ⟨b, hb⟩
  intro x y h
  apply propext
  have hx := hne x
  have hy := hne y
  have hstep := pathGraph_adj.mp (show (U n).Adj x.val y.val from h).2
  omega

/-- Mark one point in each branch of a preconnected minor. All marks are in
one copy and distinct. An edge joins consecutive marks in their induced order,
because the union of the two branches is itself a connected interval. -/
theorem ordered_marks (hc : H.Preconnected) (hm : Minor H (U n)) :
    ∃ f : V → Fin (n + 1), Function.Injective f ∧
      ∀ ⦃x y z⦄, H.Adj x y → x ≠ z → y ≠ z →
        ((f x).val < (f z).val ↔ (f y).val < (f z).val) := by
  obtain ⟨S, hS, hd, he⟩ := hm
  have hu ⦃x y⦄ (h : H.Adj x y) : ((U n).induce (S x ∪ S y)).Connected := by
    obtain ⟨a, ha, b, hb, hab⟩ := he h
    exact connected_induce_union (hS x).preconnected (hS y).preconnected ha hb hab
  let p (x : V) := Classical.choice (hS x).nonempty
  have hcopy : ∀ x y, (p x).val.1 = (p y).val.1 := by
    apply constant_of_preconnected hc (fun x => (p x).val.1)
    intro x y h
    exact same_copy (hu h) (Or.inl (p x).property) (Or.inr (p y).property)
  have hmiss {x y : V} (h : x ≠ y) : (p y).val ∉ S x :=
    fun hx => Set.disjoint_left.mp (hd h) hx (p y).property
  refine ⟨fun x => (p x).val.2, ?_, ?_⟩
  · intro x y h
    by_contra hxy
    have heq : (p x).val = (p y).val := Prod.ext (hcopy x y) h
    exact hmiss hxy (heq ▸ (p x).property)
  · intro x y z h hx hy
    exact same_side (hu h) (Or.inl (p x).property) (Or.inr (p y).property)
      (hcopy x z) (fun hz => hz.elim (hmiss hx) (hmiss hy))

theorem no_triangle (n : ℕ) : ¬ Minor triangle (U n) := by
  intro h
  have hc : triangle.Preconnected := fun _ _ => reachable_top
  obtain ⟨f, hi, ho⟩ := ordered_marks hc h
  have h01 := hi.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hi.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hi.ne (show (1 : Fin 3) ≠ 2 by decide)
  have h012 := ho (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)
  have h021 := ho (x := 0) (y := 2) (z := 1) (by decide) (by decide) (by decide)
  have h120 := ho (x := 1) (y := 2) (z := 0) (by decide) (by decide) (by decide)
  omega

theorem no_claw (n : ℕ) : ¬ Minor claw (U n) := by
  intro h
  have hc : claw.Preconnected := by
    have hr (x : Fin 4) : claw.Reachable 0 x := by
      by_cases hx : 0 = x
      · exact hx ▸ Reachable.rfl
      · exact Adj.reachable (show claw.Adj 0 x from ⟨hx, Or.inl rfl⟩)
    exact fun x y => (hr x).symm.trans (hr y)
  obtain ⟨f, hi, ho⟩ := ordered_marks hc h
  have opposite (x y : Fin 4) (hx : 0 ≠ x) (hy : 0 ≠ y) (hxy : x ≠ y) :
      (f 0).val < (f x).val ↔ ¬ (f 0).val < (f y).val := by
    have h₁ := ho (x := 0) (y := y) ⟨hy, Or.inl rfl⟩ hx hxy.symm
    have h₂ := ho (x := 0) (y := x) ⟨hx, Or.inl rfl⟩ hy hxy
    have hne := hi.ne hxy
    omega
  have h12 := opposite 1 2 (by decide) (by decide) (by decide)
  have h13 := opposite 1 3 (by decide) (by decide) (by decide)
  have h23 := opposite 2 3 (by decide) (by decide) (by decide)
  omega

theorem path_bound {n k : ℕ} (h : Minor (pathGraph (k + 1)) (U n)) : k ≤ n := by
  obtain ⟨_, hi, _⟩ := ordered_marks (preconnected_pathGraph _) h
  simpa using Fintype.card_le_of_injective _ hi

end CofiniteChain
