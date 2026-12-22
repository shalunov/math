module
public import WeightedBoundaryConnected15
@[expose] public section
noncomputable section
open Set Finset
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {I B:Type} [Fintype I] [Fintype B] [Nonempty B]

/-- Boundary component supporting the ordinary positive-order alternative,
or a genuinely intersecting bounded-to-polar crossing. The cut argument
finds adjacent components directly; it does not assume a chain to a
component with a pole. Multiplicities of the boundary divisor are kept. -/
theorem select_boundary (v:I→ℝ×V) (h:ℝ×V) (l:I→ℕ) (pos:∀i,0<l i)
    (ample:∀i,0 < intersection h (v i))
    (nef:∀i,0 ≤ intersection (∑j,(l j:ℝ) • v j) (v i))
    (big:0 < intersection (∑i,(l i:ℝ) • v i) (∑i,(l i:ℝ) • v i))
    (Meets:I→I→Prop) (meets:∀i j,i≠j→intersection (v i) (v j)≠0→Meets i j)
    (m:I→B→ℤ) (i₀:I) (lt:∀b,m i₀ b<l i₀)
    (has:∃i b,0<m i b) :
    (∃b,0<m i₀ b ∧ m i₀ b<l i₀ ∧ ∀j,m i₀ j≤m i₀ b) ∨
    (∃i j,Meets i j ∧ (∀b,m i b≤0) ∧ ∃b,0<m j b) := by
  classical
  obtain ⟨b,hb,bmax⟩:=Finset.exists_max_image (Finset.univ:Finset B) (m i₀) Finset.univ_nonempty
  by_cases p:0<m i₀ b
  · exact Or.inl ⟨b,p,lt b,fun j=>bmax j (Finset.mem_univ _)⟩
  right
  let s:=Finset.univ.filter (fun i=>∀b,m i b≤0)
  have contains:s.Nonempty:=⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j=>(bmax j (Finset.mem_univ _)).trans (le_of_not_gt p)⟩⟩
  have outside:sᶜ.Nonempty := by
    obtain ⟨j,k,pk⟩:=has
    exact ⟨j,Finset.mem_compl.mpr (fun e=>pk.not_ge ((Finset.mem_filter.mp e).2 k))⟩
  let w (i:I):= (l i:ℝ) • v i
  have pair (x:ℝ×V) (j:I) : intersection x (w j)=(l j:ℝ)*intersection x (v j) :=
    (pairLin x).map_smul (l j:ℝ) (v j)
  obtain ⟨i,bi,j,bj,nz⟩:=effective_boundary_edge w h
    (fun j=>(pair h j) ▸ mul_pos (by exact_mod_cast pos j) (ample j))
    (fun j=>(pair _ j) ▸ mul_nonneg (by positivity) (nef j)) big s contains outside
  have ineq : i≠j:=fun e=>Finset.mem_compl.mp bj (e ▸ bi)
  have edge:intersection (v i) (v j)≠0 := by
    intro e
    apply nz
    rw [pair,intersection_symm (w i),pair,intersection_symm (v j) (v i),e,mul_zero,mul_zero]
  have good:= (Finset.mem_filter.mp bi).2
  have bad:¬∀b,m j b≤0 := fun h=>Finset.mem_compl.mp bj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  push_neg at bad
  exact ⟨i,j,meets i j ineq edge,good,bad⟩

end EAC.ResultI.Weighted15
end
