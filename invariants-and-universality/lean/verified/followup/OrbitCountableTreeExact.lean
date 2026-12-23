module
public import OrbitProfileMetricExact

@[expose] public section
open Set
open scoped Topology Classical
universe u
namespace IU.CompactDynamics
noncomputable section

abbrev ProfileNode := List ℕ

def overNode (s : ProfileNode) : ProfileNode → Prop
  | [] => s = []
  | n :: q => s = n :: q ∨ overNode s q

def replaceTree {A : Type u} (R : ProfileNode → ℕ → A → A → Prop)
    (L : ∀ q n x, ∃ y, R q n x y) (z : ProfileNode → A) (s : ProfileNode) (x : A) :
    ProfileNode → A
  | [] => if s = [] then x else z []
  | n :: q => if s = n :: q then x else
      if overNode s q then (L q n (replaceTree R L z s x q)).choose else z (n :: q)

theorem replaceTree_here {A : Type u} (R : ProfileNode → ℕ → A → A → Prop)
    (L : ∀ q n x, ∃ y, R q n x y) (z : ProfileNode → A) (s : ProfileNode) (x : A) :
    replaceTree R L z s x s = x := by
  cases s <;> simp [replaceTree]

theorem replaceTree_outside {A : Type u} (R : ProfileNode → ℕ → A → A → Prop)
    (L : ∀ q n x, ∃ y, R q n x y) (z : ProfileNode → A) (s q : ProfileNode) (x : A)
    (h : ¬overNode s q) : replaceTree R L z s x q = z q := by
  cases q with
  | nil =>
    change s ≠ [] at h
    simp [replaceTree,h]
  | cons n q =>
    change ¬(s = n :: q ∨ overNode s q) at h
    have h₁ : s ≠ n::q := fun he => h (Or.inl he)
    have h₂ : ¬overNode s q := fun he => h (Or.inr he)
    simp [replaceTree,h₁,h₂]

theorem not_overNode_cons_self (n : ℕ) (q : ProfileNode) : ¬overNode (n :: q) q := by
  have hh (s q : ProfileNode) (h : overNode s q) : s.length ≤ q.length := by
    induction q with
    | nil => simp [overNode] at h; simp [h]
    | cons j q ih =>
      rcases h with h | h
      · simp [h]
      · exact (ih h).trans (by simp)
  intro h
  have := hh _ _ h
  simp at this

theorem rooted_tree_projections_onto {A : Type u} (R : ProfileNode → ℕ → A → A → Prop)
    (L : ∀ q n x, ∃ y, R q n x y) (M : ∀ q n y, ∃ x, R q n x y)
    (s : ProfileNode) (x : A) :
    ∃ z : ProfileNode → A, (∀ q n, R q n (z q) (z (n::q))) ∧ z s = x := by
  induction s generalizing x with
  | nil =>
    let w : ProfileNode → A := replaceTree R L (fun _ => x) [] x
    have hb (q : ProfileNode) : overNode [] q := by
      induction q with
      | nil => exact rfl
      | cons _ _ ih => exact Or.inr ih
    refine ⟨w,?_,replaceTree_here R L _ _ _⟩
    intro q n
    have hh : w (n :: q) = (L q n (w q)).choose := by
      simp [w,replaceTree,hb]
    rw [hh]
    exact (L q n (w q)).choose_spec
  | cons a s ih =>
    obtain ⟨y,hy⟩ := M s a x
    obtain ⟨z,hz,hzs⟩ := ih y
    let w : ProfileNode → A := replaceTree R L z (a::s) x
    refine ⟨w,?_,replaceTree_here R L _ _ _⟩
    intro q n
    by_cases hq : a::s = n::q
    · cases List.cons.inj hq with
      | intro h₁ h₂ =>
        subst n
        subst q
        have hx : w (a::s) = x := replaceTree_here R L _ _ _
        have hy' : w s = y :=
          (replaceTree_outside R L z _ _ x (not_overNode_cons_self a s)).trans hzs
        rw [hx,hy']
        exact hy
    · by_cases hp : overNode (a::s) q
      · have hh : w (n :: q) = (L q n (w q)).choose := by
          simp [w,replaceTree,hq,hp]
        rw [hh]
        exact (L q n (w q)).choose_spec
      · have hn : ¬overNode (a::s) (n::q) := fun h => h.elim hq hp
        change R q n (replaceTree R L z _ _ q) (replaceTree R L z _ _ (n::q))
        rw [replaceTree_outside R L z _ _ x hp,replaceTree_outside R L z _ _ x hn]
        exact hz q n

#print axioms rooted_tree_projections_onto
end
end IU.CompactDynamics
