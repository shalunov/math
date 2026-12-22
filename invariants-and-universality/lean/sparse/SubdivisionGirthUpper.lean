module

public import SubdivisionGirthLower
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
universe u
namespace IU.Root.UniformSubdivision
open EdgeOrientation
variable {V : Type u} {G : SimpleGraph V}

noncomputable def directedAt (n : ℕ) {x y : V} (h : G.Adj x y)
    (k : ℕ) (hk : k ≤ n+2) : UniformVertex G n := by
  classical
  exact if x = left (midpoint h) then pointAt n (midpoint h) k hk
    else pointAt n (midpoint h) (n+2-k) (Nat.sub_le _ _)

private theorem oriented_edge_pair {x y : V} (h : G.Adj x y) :
    (x = left (midpoint h) ∧ y = right (midpoint h)) ∨
    (x = right (midpoint h) ∧ y = left (midpoint h)) :=
  Sym2.eq_iff.mp (represent (midpoint h))

@[simp] theorem directedAt_zero (n : ℕ) {x y : V} (h : G.Adj x y) :
    directedAt n h 0 (by omega) = .inl x := by
  unfold directedAt
  rcases oriented_edge_pair h with ⟨hx,_⟩ | ⟨hx,_⟩
  · rw [ite_eq_left hx,at_zero,← hx]
  · have hn : x ≠ left (midpoint h) := fun hh => EdgeOrientation.ne _ (hh.symm.trans hx)
    rw [ite_eq_right hn]
    simpa only [Nat.sub_zero,← hx] using at_last n (midpoint h)

@[simp] theorem directedAt_last (n : ℕ) {x y : V} (h : G.Adj x y) :
    directedAt n h (n+2) (by omega) = .inl y := by
  unfold directedAt
  rcases oriented_edge_pair h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [ite_eq_left hx,at_last,← hy]
  · have hn : x ≠ left (midpoint h) := fun hh => EdgeOrientation.ne _ (hh.symm.trans hx)
    rw [ite_eq_right hn]
    simpa only [Nat.sub_self,← hy] using at_zero n (midpoint h)

theorem directedAt_mid (n : ℕ) {x y : V} (h : G.Adj x y)
    (k : ℕ) (h₀ : 0 < k) (hL : k < n+2) :
    ∃ j : Fin (n+1), directedAt n h k (by omega) = .inr (midpoint h,j) := by
  unfold directedAt
  have aux (l : ℕ) (hl : 0 < l) (hL : l < n+2) :
      ∃ j : Fin (n+1), pointAt n (midpoint h) l (by omega) = .inr (midpoint h,j) := by
    refine ⟨⟨l-1,by omega⟩,?_⟩
    unfold pointAt
    rw [dite_eq_right (by omega : l ≠ 0),dite_eq_right (by omega : l ≠ n+2)]
  split
  · exact aux k h₀ hL
  · exact aux (n+2-k) (by omega) (by omega)

theorem directedAt_inj (n : ℕ) {x y : V} (h : G.Adj x y) {k l : ℕ}
    (hk : k ≤ n+2) (hl : l ≤ n+2) (he : directedAt n h k hk = directedAt n h l hl) :
    k = l := by
  unfold directedAt at he
  split at he
  · exact at_inj n _ hk hl he
  · have hl' := at_inj n (midpoint h) (Nat.sub_le _ _) (Nat.sub_le _ _) he
    omega

theorem directedAt_step (n : ℕ) {x y : V} (h : G.Adj x y) (k : ℕ) (hk : k < n+2) :
    (graph G n).Adj (directedAt n h k (by omega)) (directedAt n h (k+1) (by omega)) := by
  unfold directedAt
  split
  · exact at_step n _ k hk
  · have he : n+2-(k+1)+1 = n+2-k := by omega
    simpa only [he] using (at_step n (midpoint h) (n+2-(k+1)) (by omega)).symm

private theorem triangle_edge_inj (A : Fin 3 ↪ V) (ha : ∀ i, G.Adj (A i) (A (nextFin i))) :
    Function.Injective (fun i => midpoint (ha i)) := by
  intro i j he
  have hh : s(A i,A (nextFin i)) = s(A j,A (nextFin j)) := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hh with ⟨h,_⟩ | ⟨h₀,h₁⟩
  · exact A.injective h
  · have hi : i = nextFin j := A.injective h₀
    have hj : nextFin i = j := A.injective h₁
    have hn (k : Fin 3) : nextFin (nextFin k) ≠ k := by fin_cases k <;> decide
    exact (hn j (hi ▸ hj)).elim

noncomputable def triChart (n : ℕ) (A : Fin 3 ↪ V) (ha : ∀ i, G.Adj (A i) (A (nextFin i)))
    (p : Fin 3 × Fin (n+2)) : UniformVertex G n :=
  directedAt n (ha p.1) p.2.val p.2.isLt.le

theorem triChart_inj (n : ℕ) (A : Fin 3 ↪ V) (ha : ∀ i, G.Adj (A i) (A (nextFin i))) :
    Function.Injective (triChart n A ha) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  change directedAt n (ha i) j.val j.isLt.le = directedAt n (ha k) l.val l.isLt.le at he
  have hFirst : i = k := by
    by_cases h₀ : j.val = 0 <;> by_cases h₁ : l.val = 0
    · have hj : j = 0 := Fin.ext h₀
      have hl : l = 0 := Fin.ext h₁
      subst j
      subst l
      have he' : (Sum.inl (A i) : UniformVertex G n) = .inl (A k) :=
        (directedAt_zero n (ha i)).symm.trans (he.trans (directedAt_zero n (ha k)))
      exact A.injective (Sum.inl.inj he')
    · obtain ⟨t,ht⟩ := directedAt_mid n (ha k) l.val (by omega) l.isLt
      have hj : j = 0 := Fin.ext h₀
      subst j
      rw [ht] at he
      have he' : (Sum.inl (A i) : UniformVertex G n) = .inr (midpoint (ha k),t) := by
        simpa using he
      cases he'
    · obtain ⟨t,ht⟩ := directedAt_mid n (ha i) j.val (by omega) j.isLt
      have hl : l = 0 := Fin.ext h₁
      subst l
      rw [ht] at he
      have he' : (Sum.inr (midpoint (ha i),t) : UniformVertex G n) = .inl (A k) := by
        simpa using he
      cases he'
    · obtain ⟨p,hp⟩ := directedAt_mid n (ha i) j.val (by omega) j.isLt
      obtain ⟨q,hq⟩ := directedAt_mid n (ha k) l.val (by omega) l.isLt
      rw [hp,hq] at he
      exact triangle_edge_inj A ha (congrArg Prod.fst (Sum.inr.inj he))
  subst k
  have hSecond : j = l := Fin.ext (directedAt_inj n (ha i) j.isLt.le l.isLt.le he)
  rw [hSecond]

private theorem tri_next_inside (n : ℕ) (i : Fin 3) (j : Fin (n+2)) (hj : j.val+1 < n+2) :
    nextFin (finProdFinEquiv (i,j)) =
      finProdFinEquiv (i,(⟨j.val+1,hj⟩ : Fin (n+2))) := by
  apply Fin.ext
  change (j.val+(n+2)*i.val+1) % (3*(n+2)) = (j.val+1)+(n+2)*i.val
  have hi : (n+2)*i.val ≤ (n+2)*2 := Nat.mul_le_mul_left _ (by have := i.isLt; omega)
  rw [Nat.mul_two] at hi
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem tri_next_wrap (n : ℕ) (i : Fin 3) (j : Fin (n+2)) (hj : j.val+1 = n+2) :
    nextFin (finProdFinEquiv (i,j)) = finProdFinEquiv (nextFin i,(0 : Fin (n+2))) := by
  apply Fin.ext
  change (j.val+(n+2)*i.val+1) % (3*(n+2)) = 0+(n+2)*(nextFin i).val
  fin_cases i
  · change (j.val+(n+2)*0+1) % (3*(n+2)) = 0+(n+2)*1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change (j.val+(n+2)*1+1) % (3*(n+2)) = 0+(n+2)*2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change (j.val+(n+2)*2+1) % (3*(n+2)) = 0+(n+2)*0
    rw [show j.val+(n+2)*2+1 = 3*(n+2) by omega,Nat.mod_self]
    simp

/-- Replacing the edges of an actual triangle gives a cyclic enumeration
of 3L distinct vertices, including each start vertex only once. -/
noncomputable def subdivided_triangle_cycle (n : ℕ) (A : Fin 3 ↪ V)
    (ha : ∀ i, G.Adj (A i) (A (nextFin i))) : FinCycle (graph G n) (3*(n+2)) where
  three_le := by omega
  vert := finProdFinEquiv.symm.toEmbedding.trans ⟨triChart n A ha,triChart_inj n A ha⟩
  adj := by
    intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    change (graph G n).Adj
      (triChart n A ha (finProdFinEquiv.symm (finProdFinEquiv (i,j))))
      (triChart n A ha (finProdFinEquiv.symm (nextFin (finProdFinEquiv (i,j)))))
    rw [Equiv.symm_apply_apply]
    by_cases hj : j.val+1 < n+2
    · rw [tri_next_inside n i j hj,Equiv.symm_apply_apply]
      exact directedAt_step n (ha i) j.val j.isLt
    · have hl : j.val+1 = n+2 := by have := j.isLt; omega
      rw [tri_next_wrap n i j hl,Equiv.symm_apply_apply]
      change (graph G n).Adj (directedAt n (ha i) j.val j.isLt.le)
        (directedAt n (ha (nextFin i)) 0 (by omega))
      have h' := directedAt_step n (ha i) j.val j.isLt
      rw [directedAt_zero]
      simpa only [hl,directedAt_last] using h'

theorem exact_girth_of_triangle (n : ℕ) (A : Fin 3 ↪ V)
    (ha : ∀ i, G.Adj (A i) (A (nextFin i))) : ExactGirth (graph G n) (3*(n+2)) :=
  ⟨⟨subdivided_triangle_cycle n A ha⟩,fun _ ⟨C⟩ => cycle_length_lower C⟩

#print axioms exact_girth_of_triangle

end IU.Root.UniformSubdivision
