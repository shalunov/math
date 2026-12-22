module

public import DoubleDistance

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
variable {V W : Type u}

/-- Global extended graph distance, not just distances inside the embedded image. -/
def PreservesEDist (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ x y, H.edist (f x) (f y) = G.edist x y

private theorem edist_step (G : SimpleGraph V) {x y : V} (hne : x ≠ y) :
    G.edist x y = ⨅ z : G.neighborSet x, 1 + G.edist z.val y := by
  apply le_antisymm
  · refine le_iInf fun z => ?_
    have hz : G.edist x z.val = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr z.property
    simpa only [hz] using (@SimpleGraph.edist_triangle V G x z.val y)
  · by_cases h : G.Reachable x y
    · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ z _ hz q =>
        rw [← hp, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        exact iInf_le_of_le ⟨z,hz⟩ (by simpa [add_comm] using add_le_add_right q.edist_le 1)
    · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
      exact le_top

private theorem edist_transfer_step {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {x y : V} (hs : FillsStar G H f x)
    (ht : ∀ z ∈ G.neighborSet x, H.edist (f z) (f y) = G.edist z y) :
    H.edist (f x) (f y) = G.edist x y := by
  by_cases hxy : x = y
  · subst y; simp
  rw [edist_step H (f.injective.ne hxy), edist_step G hxy]
  apply le_antisymm
  · refine le_iInf fun z => ?_
    let w : H.neighborSet (f x) := ⟨f z.1, f.toHom.map_adj z.2⟩
    exact iInf_le_of_le w (by rw [show w.val = f z.val from rfl, ht z.val z.2])
  · refine le_iInf fun w => ?_
    have hw : w.val ∈ f '' G.neighborSet x := (Set.ext_iff.mp hs w.val).mpr w.2
    obtain ⟨z,hz,he⟩ := hw
    exact iInf_le_of_le (⟨z,hz⟩ : G.neighborSet x) (by rw [← he, ht z hz])

private theorem double_mid_fills {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (e : G.edgeSet) :
    FillsStar (doubleSubdivision G) (doubleSubdivision H) (doubleEmbedding f) (.inr e) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (doubleEmbedding f).toHom.map_adj hz
  · rintro (y|d) hy
    · have hm : y ∈ Sym2.map f e.val := hy
      obtain ⟨z,hz,rfl⟩ := Sym2.mem_map.mp hm
      exact ⟨.inl z, hz, rfl⟩
    · exact False.elim hy

theorem doubleEmbedding_preservesEDist {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hf : PreservesEDist G H f) :
    PreservesEDist (doubleSubdivision G) (doubleSubdivision H) (doubleEmbedding f) := by
  intro s t
  have oo (x y : V) : (doubleSubdivision H).edist (doubleEmbedding f (.inl x))
      (doubleEmbedding f (.inl y)) = (doubleSubdivision G).edist (.inl x) (.inl y) := by
    change (doubleSubdivision H).edist (.inl (f x)) (.inl (f y)) = _
    rw [double_edist_old, double_edist_old, hf]
  have mo (e : G.edgeSet) (y : V) : (doubleSubdivision H).edist
      (doubleEmbedding f (.inr e)) (doubleEmbedding f (.inl y)) =
      (doubleSubdivision G).edist (.inr e) (.inl y) := by
    apply edist_transfer_step (doubleEmbedding f) (double_mid_fills f e)
    rintro (x|d) hz
    · exact oo x y
    · exact False.elim hz
  have o_any (x : V) (t : DoubleVertex G) : (doubleSubdivision H).edist
      (doubleEmbedding f (.inl x)) (doubleEmbedding f t) =
      (doubleSubdivision G).edist (.inl x) t := by
    cases t with
    | inl y => exact oo x y
    | inr d =>
      rw [SimpleGraph.edist_comm, SimpleGraph.edist_comm (G := doubleSubdivision G)]
      exact mo d x
  cases s with
  | inl x => exact o_any x t
  | inr e =>
    apply edist_transfer_step (doubleEmbedding f) (double_mid_fills f e)
    rintro (x|d) hz
    · exact o_any x t
    · exact False.elim hz

/-- The original adjacency is exactly distance two on old vertices. -/
theorem double_edist_two_iff {G : SimpleGraph V} {x y : V} :
    (doubleSubdivision G).edist (.inl x) (.inl y) = 2 ↔ G.Adj x y := by
  rw [SimpleGraph.edist_eq_two_iff]
  constructor
  · rintro ⟨hne,_,⟨(z|e), he⟩⟩
    · exact False.elim he.1
    · exact G.adj_of_mem_incidenceSet (fun h => hne (congrArg Sum.inl h))
        ⟨e.2,he.1⟩ ⟨e.2,he.2⟩
  · intro h
    exact ⟨fun hn => h.ne (Sum.inl.inj hn), not_false,
      ⟨.inr (midpoint h), double_adj_mid_left h, (double_adj_mid_right h).symm⟩⟩

#print axioms doubleEmbedding_preservesEDist
#print axioms double_edist_two_iff

end IU.Root
