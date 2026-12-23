module
public import InternalSparseBlocks

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.CountablePackets
noncomputable section

variable {V B W I : Type u} {S : System V B} {T : System W I}

/-- A block is copied as a whole: the receiving tag has exactly the image
of the source membership set. Reflected local edges are in System.Map. -/
def OntoMembers (e : S.Map T) : Prop :=
  ∀ b, T.members (e.tag b) = e.point '' S.members b

theorem onto_reflect_mem (e : S.Map T) (h : OntoMembers e) {b : B} {x : V}
    (hx : e.point x ∈ T.members (e.tag b)) : x ∈ S.members b := by
  obtain ⟨z,hz,he⟩ := h b ▸ hx
  exact e.point.injective he ▸ hz

def pieceIso (e : S.Map T) (ho : OntoMembers e) (b : B) :
    (S.piece b).induce (S.members b) ≃g (T.piece (e.tag b)).induce (T.members (e.tag b)) where
  toEquiv := Equiv.ofBijective (fun x => ⟨e.point x.val,e.mapMem x.property⟩)
    ⟨fun _ _ h => Subtype.ext (e.point.injective (congrArg Subtype.val h)),by
      intro y
      obtain ⟨x,hx,he⟩ : y.val ∈ e.point '' S.members b := ho b ▸ y.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩
  map_rel_iff' := by
    intro x y
    change (T.piece (e.tag b)).Adj (e.point x.val) (e.point y.val) ↔
      (S.piece b).Adj x.val y.val
    exact ⟨e.reflectEdge x.property y.property, e.mapEdge⟩

theorem pieceIso_val (e : S.Map T) (ho : OntoMembers e) (b : B) (x : S.members b) :
    (pieceIso e ho b x).val = e.point x.val := rfl

theorem local_walk_support {K : SimpleGraph W} {A : Set W}
    (hA : ∀ {x y}, K.Adj x y → x ∈ A ∧ y ∈ A) {x y : W} (p : K.Walk x y)
    (hx : x ∈ A) : ∀ z ∈ p.support, z ∈ A := by
  induction p with
  | nil => simpa using hx
  | cons h _ ih =>
    rintro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact ih (hA h).2 z hz

theorem local_edist_le_whole_copy_walk (e : S.Map T) (ho : OntoMembers e) {b : B}
    {x y : V} (hx : x ∈ S.members b) (hy : y ∈ S.members b)
    (p : (T.piece (e.tag b)).Walk (e.point x) (e.point y)) :
    S.graph.edist x y ≤ (p.length : ℕ∞) := by
  let q := p.induce _ (local_walk_support (@T.supported (e.tag b)) p (e.mapMem hx))
  let h := pieceIso e ho b
  let p' := q.map (h.symm.toEmbedding.toHom)
  have hp : q.length = p.length := by
    have hh := congrArg Walk.length (p.map_induce
      (local_walk_support (@T.supported (e.tag b)) p (e.mapMem hx)))
    rwa [length_map] at hh
  have hq : p'.length = p.length := (length_map _ _).trans hp
  let p'' := p'.map (Embedding.induce (S.members b) :
    (S.piece b).induce (S.members b) ↪g S.piece b).toHom
  have hLen : p''.length = p.length := (length_map _ _).trans hq
  have hdist := p''.edist_le
  change (S.piece b).edist (h.symm (h ⟨x,hx⟩)).val (h.symm (h ⟨y,hy⟩)).val ≤
    (p''.length : ℕ∞) at hdist
  rw [RelIso.symm_apply_apply,RelIso.symm_apply_apply,hLen] at hdist
  exact (edist_anti (S.piece_le b)).trans hdist

theorem Chunks.compare_length_onto (e : S.Map T) (hO : OntoMembers e)
    {x y : V} {t : Option B} (p : Chunks S x y t)
    {v w : W} {r : Option I} (q : Chunks T v w r)
    (hEq : p.skeleton.support.map (Sum.map e.point e.tag) = q.skeleton.support) :
    S.graph.edist x y ≤ (q.flatten.length : ℕ∞) := by
  induction p generalizing v w r with
  | nil x => simp
  | @cons x y z t b p hne hx hy tail ht ih =>
    cases q with
    | nil => simp [Chunks.skeleton] at hEq
    | @cons v w z' t' c p' hne' hx' hy' tail' ht' =>
      change (.inl (e.point x) :: .inr (e.tag b) ::
        tail.skeleton.support.map (Sum.map e.point e.tag)) =
        (.inl v :: .inr c :: tail'.skeleton.support) at hEq
      have hv : e.point x = v := Sum.inl.inj (List.cons.inj hEq).1
      have hc : e.tag b = c := Sum.inr.inj (List.cons.inj (List.cons.inj hEq).2).1
      have hRest := (List.cons.inj (List.cons.inj hEq).2).2
      have hw : e.point y = w := by
        have hh := congrArg List.head? hRest
        rw [tail.skeleton_head? e,tail'.skeleton_head?_unmapped] at hh
        exact Sum.inl.inj (Option.some.inj hh)
      subst v
      subst c
      subst w
      have hFirst := local_edist_le_whole_copy_walk e hO hx hy p'
      have hLast := ih tail' hRest
      rw [BlockIncidence.Chunks.length_flatten_cons,Nat.cast_add]
      exact SimpleGraph.edist_triangle.trans (add_le_add hFirst hLast)

/-- Whole block copies give isometry without any diameter bound, even
for countable blocks of arbitrarily large finite metric diameter. -/
theorem preservesEDist_of_onto (e : S.Map T) (hO : OntoMembers e)
    (hConn : S.graph.Preconnected) (hAcyc : CycleFree T.incidence) :
    PreservesEDist S.graph T.graph e.point := by
  intro x y
  have hSR : S.graph.Reachable x y := hConn x y
  have hTR : T.graph.Reachable (e.point x) (e.point y) := hSR.map e.graphHom
  have hSC : CycleFree S.incidence := fun _ c hc =>
    hAcyc (c.map e.incidenceHom) (hc.map e.incidenceHom_injective)
  obtain ⟨p,hp,hpD⟩ := hSR.exists_path_of_dist
  obtain ⟨q,hq,hqD⟩ := hTR.exists_path_of_dist
  obtain ⟨b,pg,hpg⟩ := Chunks.of_isPath p hp
  obtain ⟨c,qg,hqg⟩ := Chunks.of_isPath q hq
  have hPS : (pg.skeleton.map e.incidenceHom).IsPath :=
    (pg.skeleton_path hSC).map e.incidenceHom_injective
  have hQS : qg.skeleton.IsPath := qg.skeleton_path hAcyc
  have he := hAcyc.unique_walk_path _ _ hPS hQS
  have hh : pg.skeleton.support.map (Sum.map e.point e.tag) = qg.skeleton.support := by
    have hs := congrArg Walk.support he
    rwa [Walk.support_map] at hs
  apply le_antisymm
  · calc
      _ ≤ ((p.map e.graphHom).length : ℕ∞) := (p.map e.graphHom).edist_le
      _ = S.graph.edist x y := by rw [Walk.length_map,hpD,hSR.coe_dist_eq_edist]
  · have h := Chunks.compare_length_onto e hO pg qg hh
    rwa [hqg,hqD,hTR.coe_dist_eq_edist] at h

def ontoIsometricEmbedding (e : S.Map T) (hO : OntoMembers e)
    (hConn : S.graph.Preconnected) (hAcyc : CycleFree T.incidence) : S.graph ↪g T.graph where
  toFun := e.point
  inj' := e.point.injective
  map_rel_iff' := by
    intro x y
    change T.graph.Adj (e.point x) (e.point y) ↔ S.graph.Adj x y
    rw [← edist_eq_one_iff_adj,← edist_eq_one_iff_adj,preservesEDist_of_onto e hO hConn hAcyc x y]

#print axioms local_edist_le_whole_copy_walk
#print axioms preservesEDist_of_onto

/-- Every graph edge belongs to one actual piece if its incidence graph is
acyclic, so the star is precisely the disjoint sum of its piece stars. -/
def degreePacketEquiv (S : System V B) (hS : CycleFree S.incidence) (x : V) :
    S.DegreePacket x ≃ S.graph.neighborSet x :=
  Equiv.ofBijective (fun p => ⟨p.2.val,S.piece_le p.1 p.2.property⟩) ⟨by
    rintro ⟨b,y⟩ ⟨c,z⟩ h
    have hy : y.val = z.val := congrArg (fun p : S.graph.neighborSet x => p.val) h
    have hh : (S.piece c).Adj x y.val := hy ▸ z.property
    have hb : b = c := InternalSparse.tag_unique S hS y.property.ne
      (S.supported y.property).1 (S.supported y.property).2
      (S.supported hh).1 (S.supported hh).2
    subst c
    have he : y = z := Subtype.ext hy
    subst z
    rfl,
    by rintro ⟨y,hy⟩
       obtain ⟨b,hb⟩ := iSup_adj.mp hy
       exact ⟨⟨b,⟨y,hb⟩⟩,rfl⟩⟩

abbrev Incoming (S : System V B) (p : V → Option B) (x : V) :=
  {v : S.DegreePacket x // some v.1 = p x}
abbrev Outgoing (S : System V B) (p : V → Option B) (x : V) :=
  {v : S.DegreePacket x // some v.1 ≠ p x}

def outgoingWeight (S : System V B) (p : V → Option B) (x : V) : Cardinal.{u} :=
  Cardinal.mk (Outgoing S p x)

theorem actual_degree_split (S : System V B) (hS : CycleFree S.incidence)
    (p : V → Option B) (x : V) :
    valency S.graph x = Cardinal.mk (Incoming S p x) + outgoingWeight S p x := by
  classical
  calc
    _ = Cardinal.mk (Incoming S p x ⊕ Outgoing S p x) :=
      Cardinal.mk_congr ((degreePacketEquiv S hS x).symm.trans (Equiv.sumCompl _).symm)
    _ = _ := by simp [Cardinal.mk_sum,outgoingWeight]

theorem outgoing_le_degree (S : System V B) (hS : CycleFree S.incidence)
    (p : V → Option B) (x : V) : outgoingWeight S p x ≤ valency S.graph x := by
  rw [actual_degree_split S hS p]
  exact le_add_self

theorem incoming_le_countable (S : System V B)
    (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀) (p : V → Option B) (x : V) :
    Cardinal.mk (Incoming S p x) ≤ ℵ₀ := by
  cases hp : p x with
  | none =>
    let _ : IsEmpty (Incoming S p x) := ⟨fun z => by
      have hh := z.property.trans hp
      cases hh⟩
    rw [Cardinal.mk_eq_zero]
    exact zero_le
  | some b =>
    let g (z : Incoming S p x) : S.members b :=
      ⟨z.val.2.val,(S.supported (show (S.piece b).Adj x z.val.2.val from
        (Option.some.inj (z.property.trans hp)) ▸ z.val.2.property)).2⟩
    have hInj : Function.Injective g := by
      rintro ⟨⟨c,y⟩,hy⟩ ⟨⟨d,z⟩,hz⟩ he
      have hc : c = b := Option.some.inj (hy.trans hp)
      have hd : d = b := Option.some.inj (hz.trans hp)
      subst c
      subst d
      have hh : y.val = z.val := congrArg (fun v : S.members b => v.val) he
      have hyz : y = z := Subtype.ext hh
      subst z
      rfl
    exact (Cardinal.mk_le_of_injective hInj).trans (hCnt b)

theorem actual_degree_of_high_outgoing (S : System V B) (hS : CycleFree S.incidence)
    (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀) (p : V → Option B) {x : V}
    (hHigh : ℵ₀ < outgoingWeight S p x) :
    valency S.graph x = outgoingWeight S p x :=
  (actual_degree_split S hS p x).trans (Cardinal.add_eq_right hHigh.le
    ((incoming_le_countable S hCnt p x).trans hHigh.le))

/-- Tests the actual host tags incident to the decoded point, not merely
the source list of requested children. -/
def ChildExhaustion (e : S.Map T) (q : W → Option I) (x : V) : Prop :=
  ∀ i, e.point x ∈ T.members i → some i ≠ q (e.point x) → ∃ b, e.tag b = i

/-- The incoming block must match independently. After this test, every
remaining receiving neighbor must come from a genuine child block. -/
theorem full_star_of_incoming_and_children (e : S.Map T) (hO : OntoMembers e)
    {p : V → Option B} {q : W → Option I} {x : V}
    (hParent : q (e.point x) = (p x).map e.tag)
    (hChild : ChildExhaustion e q x) :
    FillsStar S.graph T.graph e.point x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact e.graphHom.map_adj hy
  · intro z hz
    obtain ⟨i,hi⟩ := iSup_adj.mp hz
    obtain ⟨b,he⟩ : ∃ b, e.tag b = i := by
      by_cases hp : some i = q (e.point x)
      · rw [hParent] at hp
        exact (Option.map_eq_some_iff.mp hp.symm).elim fun b hb => ⟨b,hb.2⟩
      · exact hChild i (T.supported hi).1 hp
    subst i
    obtain ⟨y,hy,rfl⟩ : z ∈ e.point '' S.members b := hO b ▸ (T.supported hi).2
    have hx : x ∈ S.members b := onto_reflect_mem e hO (T.supported hi).1
    exact ⟨y,iSup_adj.mpr ⟨b,e.reflectEdge hx hy hi⟩,rfl⟩

theorem valency_of_fillsStar (e : S.Map T) {x : V}
    (h : FillsStar S.graph T.graph e.point x) :
    valency S.graph x = valency T.graph (e.point x) := by
  let f (y : S.graph.neighborSet x) : T.graph.neighborSet (e.point x) :=
    ⟨e.point y.val,e.graphHom.map_adj y.property⟩
  refine Cardinal.mk_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · exact fun _ _ h => Subtype.ext (e.point.injective (congrArg Subtype.val h))
  · rintro ⟨y,hy⟩
    rw [← h] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨⟨z,hz⟩,rfl⟩

/-- Once local packets have been read out, these are sufficient actual
star/metric conditions. The small case needs surjectivity of neighbor
sets, not merely equality of the two countable cardinal labels. -/
theorem exact_readback_of_whole_packets (e : S.Map T) (hO : OntoMembers e)
    (hConn : S.graph.Preconnected) (hFree : CycleFree T.incidence)
    (hSCount : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀)
    (hTCount : ∀ b, Cardinal.mk (T.members b) ≤ ℵ₀)
    (hMax : ∀ i, OrdinaryBlocks.Nonseparable (T.piece i))
    (p : V → Option B) (q : W → Option I)
    (hp : ∀ x, q (e.point x) = (p x).map e.tag)
    (hc : ∀ x, outgoingWeight S p x ≤ ℵ₀ → ChildExhaustion e q x)
    (hw : ∀ x, ℵ₀ < outgoingWeight S p x →
      outgoingWeight T q (e.point x) = outgoingWeight S p x) :
    let f := ontoIsometricEmbedding e hO hConn hFree
    (∀ b, OrdinaryBlocks.IsMaximalBlock T.graph (T.piece (e.tag b))) ∧
    (∀ b, T.members (e.tag b) = f '' S.members b) ∧
    PreservesValency S.graph T.graph f ∧ PreservesEDist S.graph T.graph f ∧
    (∀ x, valency S.graph x ≤ ℵ₀ → FillsStar S.graph T.graph f x) := by
  have hSF : CycleFree S.incidence := fun _ c hc =>
    hFree (c.map e.incidenceHom) (hc.map e.incidenceHom_injective)
  refine ⟨fun b => InternalSparse.nonseparable_piece_maximal T hFree (e.tag b) (hMax _),
    hO,?_,preservesEDist_of_onto e hO hConn hFree,?_⟩
  · intro x
    by_cases hHigh : ℵ₀ < outgoingWeight S p x
    · have hT : ℵ₀ < outgoingWeight T q (e.point x) := (hw x hHigh).symm ▸ hHigh
      exact (actual_degree_of_high_outgoing S hSF hSCount p hHigh).trans
        ((hw x hHigh).symm.trans (actual_degree_of_high_outgoing T hFree hTCount q hT).symm)
    · exact valency_of_fillsStar e (full_star_of_incoming_and_children e hO
        (hp x) (hc x (not_lt.mp hHigh)))
  · intro x hx
    exact full_star_of_incoming_and_children e hO (hp x)
      (hc x ((outgoing_le_degree S hSF p x).trans hx))

#print axioms degreePacketEquiv
#print axioms actual_degree_split
#print axioms full_star_of_incoming_and_children
#print axioms exact_readback_of_whole_packets

end
end IU.Root.BlockIncidence.CountablePackets
