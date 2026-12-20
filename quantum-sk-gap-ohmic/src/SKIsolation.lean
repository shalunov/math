module
public import SKFiniteView

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}

def guardRow (A : Set ReplicaTape) (e n : ℕ) (B : Set ↥Band) :=
  {x : ReplicaTape | x ∈ A ∧ ∀ j, j < n → j ≠ e → x (e,j) ∈ B}

theorem guard_start (r : ∀ x ∈ A, ∀ j, j < m → j ≠ e → x (e,j) ∈ B) :
    guardRow A e m B = A :=
  Set.Subset.antisymm (fun _ h => h.1) (fun x h => ⟨h,r x h⟩)

theorem guard_next (l : e < n) : guardRow A e (n+1) B =
    guardRow A e n B ∩ {x | x (e,n) ∈ B} := by
  ext x
  constructor
  · exact fun h => ⟨⟨h.1,fun j a => h.2 j (by omega)⟩,h.2 n (by omega) (by omega)⟩
  rintro ⟨⟨h,a⟩,b⟩
  refine ⟨h,fun j g y => ?_⟩
  by_cases t : j = n
  · subst j;exact b
  exact a j (by omega) y

theorem guard_view (l : e < m) (a : Seen m A) (b : MeasurableSet B)
    (r : ∀ x ∈ A, ∀ j, j < m → j ≠ e → x (e,j) ∈ B) (t : m ≤ n) :
    Seen n (guardRow A e n B) := by
  induction n,t using Nat.le_induction with
  | base => rwa [guard_start r]
  | succ n h ih =>
    rw [guard_next (show e < n by omega)]
    exact seen_inter (seen_more ih (by omega)) (seen_pair (by omega) (by omega) b)

theorem guard_rec (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (l : e < n) (a : Seen n (guardRow A e n B)) (b : MeasurableSet B) :
    n * ρ.toMeasure.real (guardRow A e (n+1) B) =
      ((n:ℝ)-1 + (overlapMarginal ρ).real B) * ρ.toMeasure.real (guardRow A e n B) := by
  obtain ⟨S,w,y⟩ := a
  let f : Fin n := ⟨e,l⟩
  have u (i : Fin n) (h : i ∈ Finset.univ.erase f) :
      {x | firstPanel n x ∈ S ∧ x (f.val,i.val) ∈ B} = firstPanel n ⁻¹' S := by
    refine Set.Subset.antisymm (fun _ z => z.1) (fun x z => ⟨z,?_⟩)
    rw [← y] at z
    exact z.2 i.val i.2 (fun d => (Finset.mem_erase.mp h).1 (Fin.ext d))
  have g := event_gg hg hb s f w b
  rw [Finset.sum_congr rfl (fun i h => congrArg ρ.toMeasure.real (u i h)),Finset.sum_const,
    nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ f),Finset.card_univ,Fintype.card_fin,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at g
  rw [guard_next l,y]
  exact g.trans (by ring)

-- REPORTS
end SK
end
end
#check SK.guard_start
#print axioms SK.guard_start
#check SK.guard_next
#print axioms SK.guard_next
#check SK.guard_view
#print axioms SK.guard_view
#check SK.guard_rec
#print axioms SK.guard_rec
