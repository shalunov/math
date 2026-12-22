module
public import SingularSparseConnector

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse.InternalMetric
open SimpleGraph SimpleGraph.Walk OrdinaryBlocks SplitCompletion SparseConnector WitnessDecoder

variable {U V B : Type u}

theorem edist_induce_support_eq (K : SimpleGraph V) (x y : K.support) :
    (K.induce K.support).edist x y = K.edist x.val y.val := by
  apply le_antisymm _ (edist_le_of_hom (Embedding.induce K.support).toHom x y)
  by_cases h : K.edist x.val y.val = ⊤
  · simp [h]
  · obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top h
    let q := p.induce K.support (walk_support_of_support_start p x.property)
    have hh := q.edist_le
    change (K.induce K.support).edist x y ≤ (q.length : ℕ∞) at hh
    have he : q.length = p.length := by
      have he := congrArg Walk.length (map_induce (s := K.support) p (walk_support_of_support_start p x.property))
      rw [length_map] at he
      exact he
    rwa [he,hp] at hh

theorem valency_induce_support_eq (K : SimpleGraph V) (x : K.support) :
    valency (K.induce K.support) x = valency K x.val := by
  let e : K.induce K.support ↪g K := Embedding.induce _
  apply Cardinal.mk_congr
  refine Equiv.ofBijective (e.mapNeighborSet x) ⟨(e.mapNeighborSet x).injective,?_⟩
  intro y
  have he : K.Adj x.val y.val := y.property
  exact ⟨⟨⟨y.val,he.right_mem_support⟩,he⟩,rfl⟩

noncomputable def edgeSetEquivInduceSupport (K : SimpleGraph V) :
    (K.induce K.support).edgeSet ≃ K.edgeSet := by
  let e : K.induce K.support ↪g K := Embedding.induce _
  refine Equiv.ofBijective e.mapEdgeSet ⟨e.mapEdgeSet.injective,?_⟩
  intro s
  let x := EdgeOrientation.left s
  let y := EdgeOrientation.right s
  have hx : K.Adj x y := EdgeOrientation.adjacent s
  let a : K.support := ⟨x,hx.left_mem_support⟩
  let b : K.support := ⟨y,hx.right_mem_support⟩
  let t : (K.induce K.support).edgeSet := midpoint (show (K.induce K.support).Adj a b from hx)
  exact ⟨t,Subtype.ext (EdgeOrientation.represent s).symm⟩

noncomputable def supportGraphMapIso (K : SimpleGraph U) (f : U ↪ V) :
    K.induce K.support ≃g (K.map f).induce (K.map f).support := by
  let g (x : K.support) : (K.map f).support :=
    ⟨f x.val,(SimpleGraph.support_map f K).symm ▸ ⟨x.val,x.property,rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)),?_⟩
    rintro ⟨x,hx⟩
    rw [SimpleGraph.support_map] at hx
    obtain ⟨y,hy,h⟩ := hx
    exact ⟨⟨y,hy⟩,Subtype.ext h⟩
  refine ⟨Equiv.ofBijective g hg,?_⟩
  intro x y
  change (K.map f).Adj (f x.val) (f y.val) ↔ K.Adj x.val y.val
  exact map_adj_apply

/-- The complete literal block condition on the support, before
subdividing. The degree clause is for nonbridge blocks. -/
structure BlockProfile (κ : Cardinal.{u}) (K : SimpleGraph V) : Prop where
  size : Cardinal.mk K.support < κ
  diameter : HasBlockDiameterTwo K
  minDegree : Nontrivial (K.induce K.support).edgeSet →
    ∀ x : K.support, ℵ₀ ≤ valency (K.induce K.support) x

def GoodBlocks (κ : Cardinal.{u}) (G : SimpleGraph V) : Prop :=
  ∀ K : SimpleGraph V, IsMaximalBlock G K → BlockProfile κ K

theorem blockProfile_of_iso {κ : Cardinal.{u}} {K : SimpleGraph U} {F : SimpleGraph V}
    (e : K.induce K.support ≃g F.induce F.support) (h : BlockProfile κ K) : BlockProfile κ F := by
  refine ⟨(Cardinal.mk_congr e.toEquiv).symm.trans_lt h.size,?_,?_⟩
  · intro x y
    rw [← preservesEDist_of_iso e.symm x y]
    exact h.diameter _ _
  · intro hn x
    have hK : Nontrivial (K.induce K.support).edgeSet := e.symm.mapEdgeSet.injective.nontrivial
    rw [valency_iso e.symm x]
    exact h.minDegree hK _

theorem trivialBlock_profile {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {K : SimpleGraph V} (h : Nonseparable K) (hSub : Subsingleton K.edgeSet) : BlockProfile κ K := by
  obtain ⟨a,b,hab⟩ := h.hasEdge
  have he (x : V) (hx : x ∈ K.support) : x = a ∨ x = b := by
    obtain ⟨y,hy⟩ := hx
    have eq := congrArg Subtype.val (hSub.allEq (midpoint hy) (midpoint hab))
    change s(x,y) = s(a,b) at eq
    exact (Sym2.eq_iff.mp eq).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hset : K.support ⊆ ({a,b} : Set V) := by
    intro x hx
    simpa using he x hx
  refine ⟨(Cardinal.mk_subtype_le_of_subset hset).trans_lt ?_,?_,?_⟩
  · have he : Cardinal.mk ({a,b} : Set V) ≤ 2 := by
      simpa only [Cardinal.mk_singleton,one_add_one_eq_two] using (Cardinal.mk_insert_le (a := a) (s := {b}))
    exact he.trans_lt ((Cardinal.natCast_lt_aleph0 (n := 2)).trans hκ)
  · intro x y
    by_cases hxy : x = y
    · rw [hxy,edist_self]
      exact zero_le
    · have hh : K.Adj x.val y.val := by
        rcases he x.val x.property with hx|hx <;> rcases he y.val y.property with hy|hy
        · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
        · rwa [hx,hy]
        · rw [hx,hy]
          exact hab.symm
        · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
      rw [edist_eq_one_iff_adj.mpr (show (K.induce K.support).Adj x y from hh)]
      decide
  · intro hn
    exact ((not_nontrivial_iff_subsingleton.mpr hSub) (edgeSetEquivInduceSupport K).injective.nontrivial).elim

theorem maximal_trivial_has_bridge {K G : SimpleGraph V} (h : IsMaximalBlock G K) (hSub : Subsingleton K.edgeSet) :
    ∃ e ∈ K.edgeSet, G.IsBridge e := by
  obtain ⟨b,rfl⟩ := (maximal_iff_piece G K).mp h
  obtain ⟨e,he⟩ := tag_representative G b
  refine ⟨e.val,(mem_piece_edges_iff G e).mpr he,(bridge_iff_singleton_tag G e).mpr ?_⟩
  intro f hf
  let a : (piece G b).edgeSet := ⟨e.val,(mem_piece_edges_iff G e).mpr he⟩
  let d : (piece G b).edgeSet := ⟨f.val,(mem_piece_edges_iff G f).mpr (hf.symm.trans he)⟩
  exact Subtype.ext (congrArg (fun t : (piece G b).edgeSet => t.val) (hSub.allEq d a))

theorem internalMin_of_good {κ : Cardinal.{u}} {G : SimpleGraph V} (h : GoodBlocks κ G) :
    InternalMinDegree G := by
  intro K hK hb x
  apply (h K hK).minDegree _ x
  by_contra hSub
  have hS := not_nontrivial_iff_subsingleton.mp hSub
  obtain ⟨e,he,hh⟩ := maximal_trivial_has_bridge hK ((edgeSetEquivInduceSupport K).symm.injective.subsingleton)
  exact hb e he hh

theorem goodAttached {I Z : Type u} {X : I → Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (A : ∀ i, SimpleGraph (X i)) (C : SimpleGraph Z)
    (a : ∀ i,X i) (slot : I ↪ Z)
    (hC : ∀ ⦃x y⦄, C.Adj x y → C.IsBridge s(x,y))
    (hGood : ∀ i, GoodBlocks κ (A i)) : GoodBlocks κ (attach A C a slot) := by
  intro K hK
  by_cases hn : Nontrivial K.edgeSet
  · obtain ⟨i,L,hL,rfl⟩ := maximal_nontrivial_attachment_comap A C a slot hC hK hn
    exact blockProfile_of_iso (supportGraphMapIso L _) (hGood i L hL)
  · exact trivialBlock_profile hκ hK.2.1 (not_nontrivial_iff_subsingleton.mp hn)

#print axioms goodAttached
#print axioms internalMin_of_good


section Copies
open Unfold Unfold.History

theorem split_single_subsingleton {T : System V B} {F : V → Prop} (b : LowEdge T F) :
    Subsingleton (single T F b).edgeSet := by
  have he (e : (single T F b).edgeSet) :
      e.val = Sym2.map Sum.inl b.val.2.val := by
    obtain ⟨e,hm⟩ := e
    induction e using Sym2.inductionOn with
    | hf p q =>
      rcases p with (x|p) <;> rcases q with (y|q) <;> try exact hm.elim
      have h : (single T F b).Adj (.inl x) (.inl y) := hm
      exact congrArg (Sym2.map Sum.inl) h.1.symm
  exact ⟨fun x y => Subtype.ext ((he x).trans (he y).symm)⟩

theorem split_piece_profile {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (T : System V B) (F : V → Prop)
    (hSize : ∀ b, Cardinal.mk (T.members b) < κ) (b : Label T F) :
    BlockProfile κ ((splitComplete T F).piece b) := by
  cases b with
  | inl b =>
    refine ⟨core_support_size_lt T F hκ b (hSize b),?_,?_⟩
    · intro x y
      rw [edist_induce_support_eq]
      exact core_diameter T F b x.property y.property
    · intro _ x
      rw [valency_induce_support_eq]
      exact core_infinite_min_degree T F b x.property
  | inr b =>
    exact trivialBlock_profile hκ (single_nonseparable T F b) (split_single_subsingleton b)

variable (T : System V B) (root : V)

theorem copied_support_eq_members (hM : ∀ b, T.members b = (T.piece b).support)
    (b : PieceCopy T root) :
    ((copiedSystem T root).piece b).support = (copiedSystem T root).members b := by
  apply Set.Subset.antisymm
  · rintro x ⟨y,h⟩
    exact ((copiedSystem T root).supported h).1
  · intro x hx
    let e := copiedPieceIso T root b
    let p : (copiedSystem T root).members b := ⟨x,hx⟩
    have hp : (e p).val ∈ (T.piece (pieceOrigin T root b)).support :=
      (Set.ext_iff.mp (hM _) _).mp (e p).property
    obtain ⟨y,hy⟩ := hp
    have hy' : y ∈ T.members (pieceOrigin T root b) := (Set.ext_iff.mp (hM _) _).mpr hy.right_mem_support
    let q : T.members (pieceOrigin T root b) := ⟨y,hy'⟩
    have hh := e.symm.toHom.map_adj (show
      ((T.piece (pieceOrigin T root b)).induce (T.members (pieceOrigin T root b))).Adj (e p) q from hy)
    change (((copiedSystem T root).piece b).induce ((copiedSystem T root).members b)).Adj
      (e.symm (e p)) (e.symm q) at hh
    rw [e.symm_apply_apply p] at hh
    exact ⟨(e.symm q).val,hh⟩

noncomputable def copiedSupportIso (hM : ∀ b, T.members b = (T.piece b).support) (b : PieceCopy T root) :
    ((copiedSystem T root).piece b).induce (((copiedSystem T root).piece b).support) ≃g
      (T.piece (pieceOrigin T root b)).induce ((T.piece (pieceOrigin T root b)).support) := by
  rw [copied_support_eq_members T root hM b, ← hM (pieceOrigin T root b)]
  exact copiedPieceIso T root b

theorem copied_nonseparable (hM : ∀ b, T.members b = (T.piece b).support)
    (hN : ∀ b, Nonseparable (T.piece b)) (b : PieceCopy T root) :
    Nonseparable ((copiedSystem T root).piece b) := by
  let K := (copiedSystem T root).piece b
  let e := copiedSupportIso T root hM b
  have hh := nonseparable_iso e.symm (nonseparable_induce_of_support_subset (subset_refl _) (hN _))
  have hm := nonseparable_map (Function.Embedding.subtype _) hh
  change Nonseparable (K.induce K.support).spanningCoe at hm
  rw [spanningCoe_induce_support] at hm
  exact hm

theorem copied_goodBlocks {κ : Cardinal.{u}} (hM : ∀ b, T.members b = (T.piece b).support)
    (hN : ∀ b, Nonseparable (T.piece b)) (hP : ∀ b, BlockProfile κ (T.piece b)) :
    GoodBlocks κ (copiedSystem T root).graph := by
  intro K hK
  obtain ⟨b,rfl,_⟩ := (maximal_iff_system_piece _ (copiedSystem_cycleFree T root)
    (copied_nonseparable T root hM hN) K).mp hK
  exact blockProfile_of_iso (copiedSupportIso T root hM b).symm (hP _)

theorem history_reaches_bottom {K : SimpleGraph V} {r : V} (p : History K r) :
    (History.graph K r).Reachable p (History.bottom K r) := by
  induction n : p.tail.length using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases ht : p.tail with
    | nil =>
      have hp := p.valid
      rw [ht] at hp
      have he : p = History.bottom K r := History.eq_of_data hp ht
      exact he ▸ Reachable.refl p
    | cons v s =>
      have hp := p.valid
      rw [ht] at hp
      let q : History K r := ⟨v,s,hp.2.2⟩
      have hadj : (History.graph K r).Adj p q := .inr ht
      exact hadj.reachable.trans (ih q.tail.length (by dsimp [q]; rw [ht,List.length_cons] at n; omega) q rfl)

noncomputable def copyIncidenceIso : (copiedSystem T root).incidence ≃g History.graph T.incidence (.inl root) := by
  let f := toHistoryHom T root
  have h : Function.Bijective f := by
    refine ⟨toHistoryHom_injective T root,?_⟩
    intro u
    cases hu : u.head with
    | inl x => exact ⟨.inl ⟨u,⟨x,hu⟩⟩,rfl⟩
    | inr b => exact ⟨.inr ⟨u,⟨b,hu⟩⟩,rfl⟩
  refine ⟨Equiv.ofBijective f h,?_⟩
  rintro (x|i) (y|j)
  · refine ⟨fun h => ?_,fun h => h.elim⟩
    have hh := (History.projection T.incidence (.inl root)).map_adj h
    change T.incidence.Adj x.val.head y.val.head at hh
    rw [pointOrigin_spec,pointOrigin_spec] at hh
    exact hh
  · exact Iff.rfl
  · change (History.graph T.incidence (.inl root)).Adj i.val y.val ↔
        (History.graph T.incidence (.inl root)).Adj y.val i.val
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · refine ⟨fun h => ?_,fun h => h.elim⟩
    have hh := (History.projection T.incidence (.inl root)).map_adj h
    change T.incidence.Adj i.val.head j.val.head at hh
    rw [pieceOrigin_spec,pieceOrigin_spec] at hh
    exact hh

theorem copied_incidence_connected : (copiedSystem T root).incidence.Connected := by
  let e := copyIncidenceIso T root
  have hc : (History.graph T.incidence (.inl root)).Connected :=
    (connected_iff_exists_forall_reachable _).mpr ⟨History.bottom _ _,fun p => (history_reaches_bottom p).symm⟩
  exact hc.map e.symm.toHom e.symm.surjective

end Copies

#print axioms copied_goodBlocks
#print axioms copied_incidence_connected


section CopiedConnected
open Unfold Unfold.History
variable {T : System V B} (root : V)

noncomputable def incidenceRepresentative (N : ∀ b, Nonseparable ((copiedSystem T root).piece b)) :
    PointCopy T root ⊕ PieceCopy T root → PointCopy T root
  | .inl x => x
  | .inr b => (N b).hasEdge.choose

theorem incidenceRepresentative_mem (N : ∀ b, Nonseparable ((copiedSystem T root).piece b))
    (b : PieceCopy T root) :
    incidenceRepresentative root N (.inr b) ∈ ((copiedSystem T root).piece b).support :=
  ⟨_,(N b).hasEdge.choose_spec.choose_spec⟩

theorem copied_graph_connected (N : ∀ b, Nonseparable ((copiedSystem T root).piece b))
    (hM : ∀ b, T.members b = (T.piece b).support) :
    (copiedSystem T root).graph.Connected := by
  let S := copiedSystem T root
  have adjPath {u v : PointCopy T root ⊕ PieceCopy T root} (h : S.incidence.Adj u v) :
      S.graph.Reachable (incidenceRepresentative root N u) (incidenceRepresentative root N v) := by
    cases u with
    | inl x =>
      cases v with
      | inl y => exact h.elim
      | inr b =>
        have hx : x ∈ (S.piece b).support := (Set.ext_iff.mp (copied_support_eq_members T root hM b) x).mpr h
        exact ((N b).connected hx (incidenceRepresentative_mem root N b)).mono (S.piece_le b)
    | inr b =>
      cases v with
      | inr d => exact h.elim
      | inl y =>
        have hy : y ∈ (S.piece b).support := (Set.ext_iff.mp (copied_support_eq_members T root hM b) y).mpr h
        exact ((N b).connected (incidenceRepresentative_mem root N b) hy).mono (S.piece_le b)
  have wPath {u v : PointCopy T root ⊕ PieceCopy T root} (p : S.incidence.Walk u v) :
      S.graph.Reachable (incidenceRepresentative root N u) (incidenceRepresentative root N v) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (adjPath h).trans ih
  let r : PointCopy T root := ⟨History.bottom T.incidence (.inl root),⟨root,rfl⟩⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨r,fun x => ?_⟩
  obtain ⟨p⟩ := copied_incidence_connected T root (.inl r) (.inl x)
  exact wPath p

end CopiedConnected

section FiberReadout
open Unfold
variable {T : System V B} {G : SimpleGraph U}

theorem allStart_same_fiber {p q : Σ r : V, PointCopy T r} (w : (allStartGraph T).Walk p q) :
    p.1 = q.1 := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact h.choose.trans ih

theorem allStart_read_fiber (hG : G.Connected) (f : G ↪g allStartGraph T)
    (hv : PreservesValency G (allStartGraph T) f) (hd : PreservesEDist G (allStartGraph T) f) :
    ∃ (r : V) (g : G ↪g (copiedSystem T r).graph),
      PreservesValency G (copiedSystem T r).graph g ∧ PreservesEDist G (copiedSystem T r).graph g := by
  let x₀ := Classical.choice hG.nonempty
  let r := (f x₀).1
  let j := sigmaGraphIn (fun r => (copiedSystem T r).graph) r
  have h (x : U) : ∃ y : PointCopy T r, j y = f x := by
    obtain ⟨p⟩ := (hG x₀ x).map f.toHom
    have hsame : r = (f x).fst := allStart_same_fiber p
    cases he : f x with
    | mk s y =>
      rw [he] at hsame
      change r = s at hsame
      subst s
      exact ⟨y,rfl⟩
  let g (x : U) := (h x).choose
  have hg (x : U) : j (g x) = f x := (h x).choose_spec
  let F : G ↪g (copiedSystem T r).graph := by
    refine ⟨⟨g,fun _ _ he => f.injective ((hg _).symm.trans ((congrArg j he).trans (hg _)))⟩,?_⟩
    intro x y
    change (copiedSystem T r).graph.Adj (g x) (g y) ↔ G.Adj x y
    rw [← j.map_adj_iff,hg,hg]
    exact f.map_adj_iff
  refine ⟨r,F,?_,?_⟩
  · intro x
    have hj := sigmaGraphIn_valency (fun r => (copiedSystem T r).graph) r (g x)
    change valency _ (g x) = valency (allStartGraph T) (j (g x)) at hj
    rw [hg] at hj
    exact (hv x).trans hj.symm
  · intro x y
    have hj := sigmaGraphIn_isometry (fun r => (copiedSystem T r).graph) r (g x) (g y)
    change (allStartGraph T).edist (j (g x)) (j (g y)) = _ at hj
    rw [hg,hg] at hj
    exact hj.symm.trans (hd x y)

end FiberReadout


section Normalize

theorem good_of_iso {κ : Cardinal.{u}} {G : SimpleGraph U} {H : SimpleGraph V}
    (e : G ≃g H) (h : GoodBlocks κ G) : GoodBlocks κ H := by
  intro K hK
  have hr : K.support ⊆ Set.range e := fun x _ => e.surjective x
  have hpre := maximalBlock_comap_of_support_range e.toEmbedding hr hK
  have he : (K.comap e).map e.toEquiv.toEmbedding = K :=
    map_eq_of_support_range e.toEquiv.toEmbedding hr
  rw [← he]
  exact blockProfile_of_iso (supportGraphMapIso (K.comap e) e.toEquiv.toEmbedding) (h _ hpre)

theorem singular_aleph0_lt {κ : Cardinal.{u}} (hκ : κ.IsSingular) : ℵ₀ < κ :=
  hκ.aleph0_le.lt_of_ne (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hκ))

/-- Exact pre-subdivision internal guest/host class: connected, size κ,
all global degrees strictly capped, small diameter-two ordinary blocks,
and infinite minimum degree inside each nonbridge block. -/
abbrev InternalSparseBase (κ : Cardinal.{u}) :=
  {G : CappedGraph κ // Cardinal.mk G.val.verts = κ ∧ G.val.graph.Connected ∧
    (∀ K : SimpleGraph G.val.verts, IsMaximalBlock G.val.graph K →
      Cardinal.mk K.support < κ ∧ HasBlockDiameterTwo K) ∧ InternalMinDegree G.val.graph}

abbrev LargeStart {κ : Cardinal.{u}} (H : CappedGraph κ) :=
  {r : Vertex (V := H.val.verts) (B := H.val.verts) //
    Cardinal.mk (Unfold.PointCopy (decodedCompleted H.val.graph) r) = κ}

theorem internal_host_for_decoded {κ : Cardinal.{u}} (hκ : κ.IsSingular) (H : CappedGraph κ) :
    ∃ Y : InternalSparseBase κ, ∀ r : LargeStart H,
      ∃ f : (Unfold.copiedSystem (decodedCompleted H.val.graph) r.val).graph ↪g Y.val.val.graph,
        PreservesValency (Unfold.copiedSystem (decodedCompleted H.val.graph) r.val).graph Y.val.val.graph f ∧
        PreservesEDist (Unfold.copiedSystem (decodedCompleted H.val.graph) r.val).graph Y.val.val.graph f := by
  let T := decodedCompleted H.val.graph
  let A (r : LargeStart H) := (Unfold.copiedSystem T r.val).graph
  have hlt := singular_aleph0_lt hκ
  have hV : Cardinal.mk (Vertex (V := H.val.verts) (B := H.val.verts)) ≤ κ :=
    splitComplete_vertex_size hκ.aleph0_le H.val.cardVertsLe H.val.cardVertsLe
  have hI : Cardinal.mk (LargeStart H) ≤ κ := (Cardinal.mk_subtype_le _).trans hV
  have hN := splitComplete_nonseparable (decoded H.val.graph) (finiteAmbient H.val.graph)
  have hAC (r : LargeStart H) : (A r).Connected :=
    copied_graph_connected r.val (copied_nonseparable T r.val (fun _ => rfl) hN) (fun _ => rfl)
  have hAV (r : LargeStart H) (x : Unfold.PointCopy T r.val) : valency (A r) x < κ :=
    (Unfold.copiedSystem_valency_le T r.val x).trans_lt (decodedCompleted_packet_lt hlt H.property _)
  obtain ⟨Z,C,a,slot,hSize,hC,hCap,hEmb,hBr⟩ :=
    singular_attach hκ hI A (fun r => r.property) hAC hAV
  let D := attach A C a slot
  have hGood (r : LargeStart H) : GoodBlocks κ (A r) :=
    copied_goodBlocks T r.val (fun _ => rfl) hN
      (split_piece_profile hlt _ _ (fun b => endpointSet_lt_cap H.val.graph b hlt (H.property b)))
  have hG : GoodBlocks κ D := goodAttached hlt A C a slot hBr hGood
  let e := GraphCode.normalIso D hSize.le
  let Y : CappedGraph κ := ⟨GraphCode.ofGraph D hSize.le,
    fun y => (valency_iso e.symm y).trans_lt (hCap (e.symm y))⟩
  have hYsize : Cardinal.mk Y.val.verts = κ := (Cardinal.mk_congr e.toEquiv).symm.trans hSize
  have hYC : Y.val.graph.Connected := hC.map e.toHom e.surjective
  have hYGood : GoodBlocks κ Y.val.graph := good_of_iso e hG
  let Y' : InternalSparseBase κ :=
    ⟨Y,hYsize,hYC,fun K hK => ⟨(hYGood K hK).size,(hYGood K hK).diameter⟩,
      internalMin_of_good hYGood⟩
  refine ⟨Y',fun r => ?_⟩
  let j := oldIn A C a slot r
  have hj := hEmb r
  refine ⟨e.toEmbedding.comp j,fun x => (hj.2 x).trans (valency_iso e (j x)),fun x y => ?_⟩
  exact (preservesEDist_of_iso e (j x) (j y)).trans (hj.1 x y)

theorem decoded_guest_in_large_start {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (H : CappedGraph κ) {G : SimpleGraph V} (hG : G.Connected) (hSize : Cardinal.mk V = κ)
    (hTwo : DiameterTwo (OrdinaryBlocks.system G)) (hMin : InternalMinDegree G)
    (f : code (OrdinaryBlocks.system G) ↪g H.val.graph)
    (hf : PreservesValency (code (OrdinaryBlocks.system G)) H.val.graph f) :
    ∃ (r : LargeStart H) (j : G ↪g (Unfold.copiedSystem (decodedCompleted H.val.graph) r.val).graph),
      PreservesValency G (Unfold.copiedSystem (decodedCompleted H.val.graph) r.val).graph j ∧
      PreservesEDist G (Unfold.copiedSystem (decodedCompleted H.val.graph) r.val).graph j := by
  obtain ⟨g,hgd,hgv⟩ := decodedCompleted_receives_ordinary hG hTwo hMin f hf
  obtain ⟨r,j,hjv,hjd⟩ := allStart_read_fiber hG g hgv hgd
  let T := decodedCompleted H.val.graph
  let s (x : Unfold.PointCopy T r) : Σ z, Unfold.PointCopy T z := ⟨r,x⟩
  have hs : Function.Injective s := by
    intro a b h
    cases h
    rfl
  have hU : Cardinal.mk (Unfold.PointCopy T r) ≤ κ :=
    (Cardinal.mk_le_of_injective hs).trans (decodedCompleted_size_budget (singular_aleph0_lt hκ) H.val.cardVertsLe H.property)
  have hL : κ ≤ Cardinal.mk (Unfold.PointCopy T r) := hSize.symm.le.trans (Cardinal.mk_le_of_injective j.injective)
  exact ⟨⟨r,hU.antisymm hL⟩,j,hjv,hjd⟩

/-- The actual internal same-class base metric upper, with the family
budget of the whole capped exact-valency induced class. -/
theorem sparse_internal_metric_upper {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (hCover : CofinalAt (fun (G H : CappedGraph κ) => UnrootedValMode false G.val H.val) q) :
    CofinalAt (fun (G H : InternalSparseBase κ) => UnrootedValMode true G.val.val H.val.val) q := by
  classical
  obtain ⟨F,hSize,hF⟩ := hCover
  let Y (H : CappedGraph κ) : InternalSparseBase κ := (internal_host_for_decoded hκ H).choose
  refine ⟨Y '' F,Cardinal.mk_image_le.trans hSize,fun G => ?_⟩
  let S := OrdinaryBlocks.system G.val.val.graph
  have hPr := ordinary_presentation G.property.2.2.1
  have hSFree : CycleFree S.incidence := hPr.acyclic
  have hSSize : Cardinal.mk G.val.val.verts ≤ κ := G.val.val.cardVertsLe
  have hB := WitnessDecoder.mk_tags_le S hκ.aleph0_le hSSize hSFree
    (trueBlock_sup_hasNeighborhood _) (fun b => by
      obtain ⟨x,_,hx,_,_⟩ := OrdinaryBlocks.tag_two_points G.val.val.graph b
      exact ⟨x,hx⟩)
  have hCard := WitnessDecoder.mk_code_le S hκ.aleph0_le hSFree hSSize hB
  have hdeg (x : G.val.val.verts) : valency S.graph x < κ := hPr.union_eq.symm ▸ G.val.property x
  let i := GraphCode.normalIso (code S) hCard
  let coded : CappedGraph κ := ⟨GraphCode.ofGraph (code S) hCard,fun x =>
    (valency_iso i.symm x).trans_lt
      (code_strict_degree S (singular_aleph0_lt hκ) hSFree hdeg hPr.piecesSmall (i.symm x))⟩
  obtain ⟨H,hH,f,hf,_⟩ := hF coded
  let f0 := f.comp i.toEmbedding
  have hf0 : PreservesValency (code S) H.val.graph f0 :=
    fun x => (valency_iso i x).trans (hf (i x))
  obtain ⟨r,j,hjv,hjd⟩ := decoded_guest_in_large_start hκ H G.property.2.1 G.property.1
    hPr.metricTwo G.property.2.2.2 f0 hf0
  obtain ⟨g,hgv,hgd⟩ := (internal_host_for_decoded hκ H).choose_spec r
  exact ⟨Y H,⟨H,hH,rfl⟩,g.comp j,fun x => (hjv x).trans (hgv (j x)),
    fun _ x y => (hgd (j x) (j y)).trans (hjd x y)⟩

/-- The printed internal isometric upper of Edition VII uni:val:sparse.
Both guest and host are the same fixed uniform subdivision of an actual
connected size-κ capped graph with the printed ordinary block condition. -/
theorem sparse_internal_subdivision_metric_upper {κ q : Cardinal.{u}} (hκ : κ.IsSingular) (n : ℕ)
    (hCover : CofinalAt (fun (G H : CappedGraph κ) => UnrootedValMode false G.val H.val) q) :
    CofinalAt (fun (G H : InternalSparseBase κ) =>
      UnrootedValMode true (subdivideGraphCode hκ.aleph0_le n G.val.val)
        (subdivideGraphCode hκ.aleph0_le n H.val.val)) q := by
  refine cofinalAt_of_coding id id ?_ q (sparse_internal_metric_upper hκ hCover)
  intro G H h
  obtain ⟨f,hv,hd⟩ := h
  obtain ⟨g,hgv,hgd⟩ := metricValency_to_subdivision hκ.aleph0_le n
    (G := G.val.val) (H := H.val.val) ⟨f,hv,hd rfl⟩
  exact ⟨g,hgv,fun _ => hgd⟩

#print axioms internal_host_for_decoded
#print axioms decoded_guest_in_large_start
#print axioms sparse_internal_metric_upper
#print axioms sparse_internal_subdivision_metric_upper
end Normalize

end IU.Root.BlockIncidence.InternalSparse.InternalMetric

