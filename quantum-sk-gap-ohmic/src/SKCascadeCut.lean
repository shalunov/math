module
public import SKOverlapPositive

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

abbrev GridCut := ℕ → ℕ → ℝ

def upperRect (m : ℕ) (T : GridCut) : Set ReplicaTape :=
  {x | ∀ j, j < m → ∀ i, i < j → T i j ≤ pairRead x i j}

def starCut (T : GridCut) (e : ℕ) (R : ℕ → ℝ) : GridCut :=
  fun i j => if i = e then max (T i j) (R j) else if j = e then max (T i j) (R i) else T i j

def steppedCut (T : GridCut) (e i : ℕ) (t : ℝ) :=
  starCut T e (fun j => if i = j then t else -1)

theorem rect_view (T : GridCut) (m : ℕ) : Seen m (upperRect m T) := by
  let S := ⋂ j : Fin m, ⋂ i : Fin m, ⋂ (_ : i.val < j.val),
    {p : ReplicaPanel m | T i j ≤ (p (i,j)).val}
  have c : IsClosed S := isClosed_iInter fun j => isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_le continuous_const
      (show Continuous (fun p : ReplicaPanel m => (p (i,j)).val) by fun_prop)
  refine ⟨S,c.measurableSet,?_⟩
  ext x
  change _ ↔ firstPanel m x ∈ S
  simp only [S,Set.mem_iInter,Set.mem_ofPred_eq]
  constructor
  · exact fun a j i t => a j.val j.isLt i.val t
  exact fun a j h i t => a ⟨j,h⟩ ⟨i,t.trans h⟩ t

theorem star_rect (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (l : e < m) (T : GridCut) (R : ℕ → ℝ) :
    x ∈ upperRect m (starCut T e R) ↔
      x ∈ upperRect m T ∧ ∀ j, j < m → j ≠ e → R j ≤ pairRead x e j := by
  constructor
  · intro a
    constructor
    · intro j b i f
      refine le_trans ?_ (a j b i f)
      unfold starCut
      split_ifs <;> first | exact le_max_left _ _ | exact le_rfl
    intro j b g
    rcases lt_or_gt_of_ne g with f|f
    · have w := a e l j f
      rw [starCut,if_neg g,if_pos rfl] at w
      rw [support_symmetry s hx]
      exact (max_le_iff.mp w).2
    have w := a j b e f
    rw [starCut,if_pos rfl] at w
    exact (max_le_iff.mp w).2
  rintro ⟨a,r⟩ j b i f
  rw [starCut]
  split_ifs with y z
  · subst i;exact max_le (a _ b _ f) (r j b f.ne.symm)
  · subst j
    exact max_le (a _ b _ f) ((r _ (f.trans b) y).trans_eq (support_symmetry s hx _ _))
  exact a _ b _ f

theorem step_rect (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (l : e < m) (f : i < m) (g : i ≠ e) (T : GridCut) (t : ℝ) :
    x ∈ upperRect m (steppedCut T e i t) ↔ x ∈ upperRect m T ∧ t ≤ pairRead x e i := by
  rw [steppedCut,star_rect s hx l]
  constructor
  · exact fun w => ⟨w.1,by simpa using w.2 i f g⟩
  rintro ⟨a,b⟩
  refine ⟨a,fun j _ _ => ?_⟩
  by_cases y : i = j
  · subst j;simpa using b
  rw [if_neg y];exact (x (e,j)).property.1

theorem star_join (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (l : e < m) (T : GridCut)
    (p : ∀ i, i < m → T i m ≤ T e m) :
    x ∈ upperRect (m+1) T ↔ x ∈ upperRect m (starCut T e (fun j => T j m)) ∧
      T e m ≤ pairRead x e m := by
  rw [star_rect s hx l]
  constructor
  · intro a
    have v (i : ℕ) (b : i < m) := a m (by omega) i b
    refine ⟨⟨fun j b => a j (by omega),fun j b t => ?_⟩,v e l⟩
    exact (le_min ((p j b).trans (v _ l)) (v _ b)).trans
      (selected_ultrametric hg hb s hx t.symm b.ne l.ne)
  rintro ⟨⟨a,b⟩,c⟩ j h i f
  by_cases u : j = m
  · subst j
    by_cases g : i = e
    · subst i;exact c
    exact (le_min ((b i f g).trans_eq (support_symmetry s hx _ _))
      ((p i f).trans (c.trans_eq (support_symmetry s hx _ _)))).trans
      (selected_ultrametric hg hb s hx f.ne l.ne.symm g)
  exact a j (by omega) i f

-- REPORTS
end SK
end
end
#check SK.rect_view
#print axioms SK.rect_view
#check SK.star_rect
#print axioms SK.star_rect
#check SK.step_rect
#print axioms SK.step_rect
#check SK.star_join
#print axioms SK.star_join
