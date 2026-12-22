module

public import RootCalculation

@[expose] public section
universe u
namespace IU.Root
variable {V W : Type u}

namespace UniformSubdivision

/-- Uniform subdivision takes every original graph isomorphism to an
isomorphism, including when the chosen edge orientations disagree. -/
noncomputable def iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) : graph G n ≃g graph H n where
  toEquiv := Equiv.ofBijective (embedding e.toEmbedding n)
    ⟨(embedding e.toEmbedding n).injective,by
      rintro (y|⟨d,j⟩)
      · exact ⟨.inl (e.symm y),by simp⟩
      · obtain ⟨a,ha⟩ := e.mapEdgeSet.surjective d
        have ha' : e.toEmbedding.mapEdgeSet a = d := ha
        subst d
        rcases edge_order e.toEmbedding a with ⟨h,_⟩ | ⟨h,_⟩
        · refine ⟨.inr (a,j),?_⟩
          change Sum.inr (e.toEmbedding.mapEdgeSet a,imageIndex e.toEmbedding a j) =
            Sum.inr (e.mapEdgeSet a,j)
          rw [index_same _ _ h]
          rfl
        · refine ⟨.inr (a,j.rev),?_⟩
          change Sum.inr (e.toEmbedding.mapEdgeSet a,imageIndex e.toEmbedding a j.rev) =
            Sum.inr (e.mapEdgeSet a,j)
          rw [index_flip _ _ h,Fin.rev_rev]
          rfl⟩
  map_rel_iff' := by
    intro x y
    exact (embedding e.toEmbedding n).map_adj_iff

@[simp] theorem iso_old {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) (x : V) : iso e n (.inl x) = .inl (e x) := rfl

end UniformSubdivision

def PointedSubdivOf {κ : Cardinal.{u}} (X Y : PointedCode κ) (n : ℕ) : Prop :=
  ∃ e : UniformSubdivision.graph X.base.graph n ≃g Y.base.graph,
    e (.inl X.root) = Y.root

variable {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}

theorem packUniform_subdivOf (n : ℕ) (s : Scales I κ b) (X : Tuple b) :
    PointedSubdivOf (pack s X) (packUniform n s X) n := by
  let e := packIso s X
  let f := packUniformIso n s X
  refine ⟨f.comp (UniformSubdivision.iso e.symm n),?_⟩
  change f (UniformSubdivision.iso e.symm n (Sum.inl (e none))) = f (.inl none)
  rw [UniformSubdivision.iso_old,e.symm_apply_apply]

#print axioms UniformSubdivision.iso_old
#print axioms packUniform_subdivOf

end IU.Root
