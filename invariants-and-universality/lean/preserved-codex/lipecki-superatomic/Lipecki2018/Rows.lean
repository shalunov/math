import Lipecki2018.Charge

/-! The maximum partial lift carried by a single output point.
Each event of the join agrees with a base event on some neighbourhood of that point. -/
noncomputable section
open Set MeasureTheory
namespace Lipecki2018
variable {Ω : Type*} {M N : Set (Set Ω)} {μ ν : Set Ω → ℝ} {A B D : Set Ω}

theorem local_base (m : IsSetAlgebra M) (u : StonePoint N) (ha : A ∈ joinAlg M N) :
    ∃ D ∈ u.sets, ∃ B ∈ M, ∀ x ∈ D, x ∈ A ↔ x ∈ B := by
  induction ha using generateSetAlgebra_induction with
  | empty => exact ⟨_,u.full,_,m.empty_mem,fun _ _ => Iff.rfl⟩
  | base A ha =>
    rcases ha with a|a
    · exact ⟨_,u.full,_,a,fun _ _ => Iff.rfl⟩
    rcases u.decide A a with h|h
    · exact ⟨_,h,_,m.univ_mem,fun _ hx => iff_of_true hx (mem_univ _)⟩
    · exact ⟨_,h,_,m.empty_mem,fun _ hx => iff_of_false hx (notMem_empty _)⟩
  | compl A _ ih =>
    obtain ⟨D,d,B,b,h⟩ := ih
    exact ⟨_,d,_,m.compl_mem b,fun x hx => not_congr (h x hx)⟩
  | union A B _ _ i j =>
    obtain ⟨D,d,E,e,h⟩ := i
    obtain ⟨F,f,G,g,k⟩ := j
    exact ⟨_,u.inter d f,_,m.union_mem e g,fun x hx => or_congr (h x hx.1) (k x hx.2)⟩

def costs (M : Set (Set Ω)) (μ : Set Ω → ℝ) (u : StonePoint N) (A : Set Ω) : Set ℝ :=
  {x | ∃ B ∈ M, ∃ D ∈ u.sets, A ∩ D ⊆ B ∧ μ B = x}

def row (M : Set (Set Ω)) (μ : Set Ω → ℝ) (u : StonePoint N) (A : Set Ω) : ℝ :=
  sInf (costs M μ u A)

theorem costs_nonempty (m : IsSetAlgebra M) (u : StonePoint N) (A : Set Ω) :
    (costs M μ u A).Nonempty := ⟨_,_,m.univ_mem,_,u.full,subset_univ _,rfl⟩

theorem row_nonneg (h : Charge M μ) (u : StonePoint N) (A : Set Ω) :
    0 ≤ row M μ u A :=
  Real.sInf_nonneg fun _ ⟨_,b,_,_,_,e⟩ => e ▸ h.nonneg b

theorem row_le (h : Charge M μ) (u : StonePoint N) (b : B ∈ M) (d : D ∈ u.sets)
    (c : A ∩ D ⊆ B) : row M μ u A ≤ μ B := by
  refine csInf_le ⟨0,?_⟩ ⟨_,b,_,d,c,rfl⟩
  rintro _ ⟨_,b',_,_,_,rfl⟩
  exact h.nonneg b'

theorem row_bound (m : IsSetAlgebra M) (h : Charge M μ) (u : StonePoint N) (A : Set Ω) :
    row M μ u A ≤ μ univ :=
  row_le h u m.univ_mem u.full (subset_univ _)

theorem row_charge (m : IsSetAlgebra M) (h : Charge M μ) (u : StonePoint N) :
    Charge (joinAlg M N) (row M μ u) := by
  refine ⟨fun _ _ => row_nonneg h u _, ?_⟩
  intro A B a _ ab
  apply le_antisymm
  · apply sub_le_iff_le_add'.mp
    apply le_csInf (costs_nonempty m u B)
    rintro _ ⟨F,f,G,g,k,rfl⟩
    apply sub_le_iff_le_add'.mpr
    rw [← sub_le_iff_le_add]
    apply le_csInf (costs_nonempty m u A)
    rintro _ ⟨D,d,E,e,j,rfl⟩
    apply sub_le_iff_le_add.mpr
    refine (row_le h u (m.union_mem d f) (u.inter e g) ?_).trans (h.subadd m d f)
    rintro x ⟨ax | bx,dx,gx⟩
    · exact .inl (j ⟨ax,dx⟩)
    · exact .inr (k ⟨bx,gx⟩)
  · apply le_csInf (costs_nonempty m u (A ∪ B))
    rintro _ ⟨D,d,E,e,j,rfl⟩
    obtain ⟨F,f,G,g,k⟩ := local_base m u a
    rw [← h.parts m d g]
    apply add_le_add
    · exact row_le h u (m.inter_mem d g) (u.inter e f) fun x hx =>
        ⟨j ⟨.inl hx.1,hx.2.1⟩, (k x hx.2.2).mp hx.1⟩
    · exact row_le h u (m.sdiff_mem d g) (u.inter e f) fun x hx =>
        ⟨j ⟨.inr hx.1,hx.2.1⟩, fun gx => disjoint_left.mp ab ((k x hx.2.2).mpr gx) hx.1⟩

end Lipecki2018
