module

public import UniformRealization

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.UniformSubdivision
open EdgeOrientation
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The actual edge image may use either order of the chosen endpoint pair. -/
theorem edge_order (f : G ↪g H) (e : G.edgeSet) :
    (f (left e) = left (f.mapEdgeSet e) ∧ f (right e) = right (f.mapEdgeSet e)) ∨
    (f (left e) = right (f.mapEdgeSet e) ∧ f (right e) = left (f.mapEdgeSet e)) := by
  apply Sym2.eq_iff.mp
  calc
    s(f (left e),f (right e)) = Sym2.map f e.val := by rw [represent e, Sym2.map_mk]
    _ = _ := represent (f.mapEdgeSet e)

noncomputable def imageIndex (f : G ↪g H) (e : G.edgeSet) {n : ℕ} (i : Fin (n+1)) :
    Fin (n+1) := by
  classical
  exact if f (left e) = left (f.mapEdgeSet e) then i else i.rev

theorem index_same (f : G ↪g H) {e : G.edgeSet} {n : ℕ} (i : Fin (n+1))
    (h : f (left e) = left (f.mapEdgeSet e)) : imageIndex f e i = i := by
  unfold imageIndex
  exact ite_eq_left h

theorem index_flip (f : G ↪g H) {e : G.edgeSet} {n : ℕ} (i : Fin (n+1))
    (h : f (left e) = right (f.mapEdgeSet e)) : imageIndex f e i = i.rev := by
  unfold imageIndex
  exact ite_eq_right (fun h' => EdgeOrientation.ne (f.mapEdgeSet e) (h'.symm.trans h))

theorem index_injective (f : G ↪g H) (e : G.edgeSet) (n : ℕ) :
    Function.Injective (fun i : Fin (n+1) => imageIndex f e i) := by
  intro i j h
  change imageIndex f e i = imageIndex f e j at h
  rcases edge_order f e with ⟨h',_⟩ | ⟨h',_⟩
  · rwa [index_same f i h',index_same f j h'] at h
  · rw [index_flip f i h',index_flip f j h',Fin.rev_inj] at h
    exact h

noncomputable def vertexMap (f : G ↪g H) (n : ℕ) :
    UniformVertex G n → UniformVertex H n
  | .inl x => .inl (f x)
  | .inr (e,i) => .inr (f.mapEdgeSet e,imageIndex f e i)

theorem vertexMap_injective (f : G ↪g H) (n : ℕ) :
    Function.Injective (vertexMap f n) := by
  rintro (x|⟨e,i⟩) (y|⟨d,j⟩) h
  · exact congrArg Sum.inl (f.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · have he : f.mapEdgeSet e = f.mapEdgeSet d := congrArg Prod.fst (Sum.inr.inj h)
    have ee : e = d := f.mapEdgeSet.injective he
    subst d
    have hi : imageIndex f e i = imageIndex f e j := congrArg Prod.snd (Sum.inr.inj h)
    have ei : i = j := index_injective f e n hi
    rw [ei]

theorem vertexMap_preserves_old_mid (f : G ↪g H) (n : ℕ)
    (x : V) (e : G.edgeSet) (i : Fin (n+1)) :
    (graph H n).Adj (vertexMap f n (.inl x)) (vertexMap f n (.inr (e,i))) ↔
    (graph G n).Adj (.inl x) (.inr (e,i)) := by
  change (f x = left (f.mapEdgeSet e) ∧ (imageIndex f e i).val = 0) ∨
      (f x = right (f.mapEdgeSet e) ∧ (imageIndex f e i).val = n) ↔
    (x = left e ∧ i.val = 0) ∨ (x = right e ∧ i.val = n)
  rcases edge_order f e with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [index_same f i hl,← hl,← hr, f.injective.eq_iff, f.injective.eq_iff]
  · rw [index_flip f i hl,← hl,← hr, f.injective.eq_iff, f.injective.eq_iff]
    have h₀ : i.rev.val = 0 ↔ i.val = n := by simp only [Fin.val_rev]; omega
    have hn : i.rev.val = n ↔ i.val = 0 := by simp only [Fin.val_rev]; omega
    rw [h₀,hn,or_comm]

noncomputable def embedding (f : G ↪g H) (n : ℕ) : graph G n ↪g graph H n where
  toFun := vertexMap f n
  inj' := vertexMap_injective f n
  map_rel_iff' := by
    rintro (x|⟨e,i⟩) (y|⟨d,j⟩)
    · rfl
    · exact vertexMap_preserves_old_mid f n x d j
    · exact ⟨fun h => ((vertexMap_preserves_old_mid f n y e i).mp h.symm).symm,
        fun h => ((vertexMap_preserves_old_mid f n y e i).mpr h.symm).symm⟩
    · change (f.mapEdgeSet e = f.mapEdgeSet d ∧
          ((imageIndex f e i).val+1 = (imageIndex f d j).val ∨
            (imageIndex f d j).val+1 = (imageIndex f e i).val)) ↔
        (e = d ∧ (i.val+1 = j.val ∨ j.val+1 = i.val))
      rw [f.mapEdgeSet.injective.eq_iff]
      by_cases h : e = d
      · subst d
        simp only [true_and,eq_self]
        rcases edge_order f e with ⟨h',_⟩ | ⟨h',_⟩
        · rw [index_same f i h',index_same f j h']
        · rw [index_flip f i h',index_flip f j h']
          simp only [Fin.val_rev]
          omega
      · simp [h]

@[simp] theorem embedding_old (f : G ↪g H) (n : ℕ) (x : V) :
    embedding f n (.inl x) = .inl (f x) := rfl

theorem embedding_valency (f : G ↪g H) (hf : PreservesValency G H f) (n : ℕ) :
    PreservesValency (graph G n) (graph H n) (embedding f n) := by
  rintro (x|⟨e,i⟩)
  · change valency (graph G n) (.inl x) = valency (graph H n) (.inl (f x))
    simpa [old_valency] using hf x
  · change valency (graph G n) (.inr (e,i)) =
      valency (graph H n) (.inr (f.mapEdgeSet e,imageIndex f e i))
    rw [mid_valency,mid_valency]

theorem embedding_isometric (f : G ↪g H) (hf : PreservesEDist G H f) (n : ℕ) :
    PreservesEDist (graph G n) (graph H n) (embedding f n) := by
  let A : Set (UniformVertex G n) := Set.range Sum.inl
  apply anchor_distance_criterion (embedding f n) A
  · rintro (x|⟨e,i⟩) hx
    · exact (hx ⟨x,rfl⟩).elim
    · have hcard : Cardinal.mk ((graph G n).neighborSet (.inr (e,i))) < ℵ₀ := by
        change valency (graph G n) (.inr (e,i)) < _
        rw [mid_valency]
        simp
      let _ := Cardinal.lt_aleph0_iff_finite.mp hcard
      -- For saturation only the midpoint's ambient degree is relevant.
      let z := embedding f n (.inr (e,i))
      have hz : valency (graph H n) z = 2 := by
        change valency (graph H n) (.inr (f.mapEdgeSet e,imageIndex f e i)) = 2
        exact mid_valency n _ _
      let F : (graph G n).neighborSet (.inr (e,i)) → (graph H n).neighborSet z :=
        fun y => ⟨embedding f n y.1,(embedding f n).toHom.map_adj y.2⟩
      have hF : Function.Injective F := by
        intro a b h
        exact Subtype.ext ((embedding f n).injective (congrArg Subtype.val h))
      have he : Cardinal.mk ((graph G n).neighborSet (.inr (e,i))) =
          Cardinal.mk ((graph H n).neighborSet z) := (mid_valency n e i).trans hz.symm
      obtain ⟨ee⟩ := Cardinal.eq.mp he
      have surj := hF.surjective_of_finite ee
      apply Set.Subset.antisymm
      · rintro _ ⟨a,ha,rfl⟩
        exact (embedding f n).toHom.map_adj ha
      · intro y hy
        obtain ⟨a,ha⟩ := surj ⟨y,hy⟩
        exact ⟨a.1,a.2,congrArg Subtype.val ha⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [embedding_old,embedding_old,edist_old,edist_old,hf]

#print axioms embedding_valency
#print axioms embedding_isometric

end IU.Root.UniformSubdivision
