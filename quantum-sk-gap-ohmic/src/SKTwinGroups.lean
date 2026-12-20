module
public import SKBlockClone

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

structure Twin (x : ReplicaTape) (m : ℕ) (U V : Finset ℕ) (c d q : ℝ) : Prop where
  cap : capped x m q
  left : ∀ i ∈ U, 0 < i ∧ i < m ∧ pairRead x 0 i = c
  right : ∀ j ∈ V, 0 < j ∧ j < m ∧ pairRead x 0 j = d
  between : ∀ i ∈ U, ∀ j ∈ V, i ≠ j ∧ pairRead x i j = q

theorem twin_swap (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (r : Twin x m U V c d q) : Twin x m V U d c q := by
  refine ⟨r.cap,r.right,r.left,?_⟩
  intro j b i a
  obtain ⟨u,z⟩ := r.between i a j b
  exact ⟨u.symm,(support_symmetry s hx j i).trans z⟩

theorem twin_grow (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (r : Twin x m U V c d q) (w : U.Nonempty) :
    ∃ y ∈ ρ.toMeasure.support, Twin y (m+1) (insert m U) V c d q ∧
      (insert m U).card = U.card+1 := by
  obtain ⟨e,z⟩ := w
  obtain ⟨u,b,t⟩ := r.left e z
  obtain ⟨y,hy,p,f,g⟩ := copy_capped hg hb s hx b (by omega) r.cap
  refine ⟨y,hy,⟨p,?_,?_,?_⟩,Finset.card_insert_of_notMem (fun h => lt_irrefl _ (r.left _ h).2.1)⟩
  · intro i a
    rcases Finset.mem_insert.mp a with l|l
    · subst i;exact ⟨by omega,by omega,(g 0 (by omega) u.ne).trans t⟩
    obtain ⟨i₁,i₂,i₃⟩ := r.left i l
    exact ⟨i₁,by omega,(f 0 (by omega) i i₂).trans i₃⟩
  · intro j a
    obtain ⟨j₁,j₂,j₃⟩ := r.right j a
    exact ⟨j₁,by omega,(f 0 (by omega) j j₂).trans j₃⟩
  intro i a j h
  have l := (r.right j h).2.1
  rcases Finset.mem_insert.mp a with k|k
  · subst i
    obtain ⟨n,v⟩ := r.between _ z _ h
    exact ⟨l.ne.symm,by rw [support_symmetry s hy,g _ l n.symm,support_symmetry s hx,v]⟩
  obtain ⟨n,v⟩ := r.between _ k _ h
  exact ⟨n,(f _ (r.left _ k).2.1 _ l).trans v⟩

theorem twin_groups (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (r : capped x 3 (pairRead x 1 2)) (k : ℕ) :
    ∃ m U V y, y ∈ ρ.toMeasure.support ∧
      Twin y m U V (pairRead x 0 1) (pairRead x 0 2) (pairRead x 1 2) ∧
      U.card = k+1 ∧ V.card = k+1 := by
  induction k with
  | zero =>
    refine ⟨3,{1},{2},x,hx,⟨r,?_,?_,?_⟩,rfl,rfl⟩ <;> norm_num
  | succ k ih =>
    obtain ⟨m,U,V,y,a,b,t,u⟩ := ih
    obtain ⟨z,g,h,v⟩ := twin_grow hg hb s a b (Finset.card_pos.mp (by omega))
    obtain ⟨p,j,l,w⟩ := twin_grow hg hb s g (twin_swap s g h) (Finset.card_pos.mp (by omega))
    exact ⟨_,_,_,p,j,twin_swap s j l,v.trans (by rw [t]),w.trans (by rw [u])⟩

-- REPORTS
end SK
end
end
#check SK.twin_swap
#print axioms SK.twin_swap
#check SK.twin_grow
#print axioms SK.twin_grow
#check SK.twin_groups
#print axioms SK.twin_groups
