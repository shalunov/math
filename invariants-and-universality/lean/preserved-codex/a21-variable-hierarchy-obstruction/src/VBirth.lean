import VExpand

/-! Determine the first appearance of each level, then express the later
equivalence in terms of that specific physical birth test. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

variable (T : Trees) (e : Tolerances)

def born (t : ℕ) := Nat.find (covers T t)
theorem born_ge (t : ℕ) : t ≤ rank T (born T t) := Nat.find_spec (covers T t)

theorem born_iff (t n : ℕ) : born T t ≤ n ↔ t ≤ rank T n :=
  ⟨fun h => (born_ge T t).trans (rank_mono T h), Nat.find_min' (covers T t)⟩

theorem birth_step (t : ℕ) : ∃ n, born T (t+1) = n+1 ∧
    rank T n = t ∧ rank T (n+1) = t+1 := by
  have hh := born_ge T (t+1)
  have h0 : born T (t+1) ≠ 0 := by
    intro he
    rw [he,rank] at hh
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hl : ¬ t+1 ≤ rank T n := fun h => by have := (born_iff T _ _).mpr h; omega
  rw [hn] at hh
  change t+1 ≤ rank T (n+1) at hh
  have := rank_step T n
  exact ⟨n,hn,by omega,by omega⟩

theorem birth_test (t : ℕ) :
    ∃ n, born T (t+1) = n+1 ∧ rank T n = t ∧
      2*(frame T e n).grid.J*(Scale.p (n+1))^2 ∣ ((run T e).step e n).k.val ∧
      ∃ h : t+1 ≤ rank T (n+1), ∀ j k,
        π T h j = π T h k ↔ ∀ z : Column T e n,
          Window.central (Scale.p (n+1)) (frame T e n).grid.J ((run T e).step e n).k.val z.val →
          name T e false n (old T e n j z) = name T e false n (old T e n k z) := by
  obtain ⟨n,hn,hr,hu⟩ := birth_step T t
  subst t
  refine ⟨n,hn,rfl,?_,hu.ge,?_⟩
  · rw [k_eq]
    exact (frame T e n).grid.grid_dvd
  · intro j k
    rw [central_equivalence T e hu.ge j k,k_eq]
    simp only [(name_inj T e false n).eq_iff]
    rfl

theorem birth_product {t n : ℕ} (h : t ≤ rank T n) :
    ∃ i, n = born T t + i ∧
    ∀ j k : Row T (born T t+i),
      π T ((born_ge T t).trans (rank_mono T (Nat.le_add_right _ i))) j =
        π T ((born_ge T t).trans (rank_mono T (Nat.le_add_right _ i))) k ↔
      trace T e (born_ge T t) i j = trace T e (born_ge T t) i k := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ((born_iff T t n).mpr h)
  exact ⟨i,hi,propagated T e (born_ge T t) i⟩

theorem language_fiber {t n : ℕ} (ht : t ≤ rank T n) (q : Q T ht) :
    Nat.card {x : language T e false n // π T ht ((index T e false n).symm x) = q} =
      (Scale.size n)^(rank T n+1-t) := by
  let f := (index T e false n).symm
  let E := Equiv.subtypeEquiv (p := fun x => π T ht (f x) = q)
    (q := fun j => π T ht j = q) f (fun _ => Iff.rfl)
  exact (Nat.card_congr E).trans ((roster T n).row_count _ _)

end ToralAbC.Nested.Variable
