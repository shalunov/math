module
public import GraphHostPooling

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
namespace BlockIncidence

open SimpleGraph
open SimpleGraph.Walk

/-- One family of indexed pieces. Membership may include isolated points;
all edges of a piece are supported on its stated vertex set. -/
structure System (V B : Type u) where
  members : B → Set V
  piece : B → SimpleGraph V
  supported : ∀ {i x y}, (piece i).Adj x y → x ∈ members i ∧ y ∈ members i

variable {V B W I : Type u}
def System.graph (S : System V B) : SimpleGraph V := ⨆ b, S.piece b

def System.incidence (S : System V B) : SimpleGraph (V ⊕ B) where
  Adj
    | .inl x, .inr b | .inr b, .inl x => x ∈ S.members b
    | _, _ => False
  symm.symm := by rintro (x|b) (y|c) h <;> exact h
  loopless.irrefl := by rintro (x|b) h <;> exact h

theorem System.piece_le (S : System V B) (b : B) : S.piece b ≤ S.graph :=
  le_iSup S.piece b

theorem System.pointPiece (S : System V B) {x : V} {b : B} (h : x ∈ S.members b) :
    S.incidence.Adj (Sum.inl x) (Sum.inr b) := h

/-- The literal cycle-free predicate, identical to Mathlib IsAcyclic.
The pinned stock cache has Paths but not the higher Acyclic module. -/
def CycleFree (H : SimpleGraph W) : Prop := ∀ ⦃v : W⦄ (c : H.Walk v v), ¬c.IsCycle

theorem CycleFree.unique_walk_path {H : SimpleGraph W} (h : CycleFree H)
    {x y : W} (p q : H.Walk x y) (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  classical
  by_contra hn
  obtain ⟨a,b,r,s,_,_,hCycle⟩ := hp.exists_isCycle_of_ne hq hn
  exact h _ hCycle

/- Adapted directly from Mathlib.Combinatorics.SimpleGraph.Acyclic
at 56a005855ea17e0b0958f73ec801ae140b0a1679,
SimpleGraph.IsAcyclic.isPath_iff_isChain, Apache-2.0, Kyle Miller. -/
theorem CycleFree.path_of_chain {H : SimpleGraph W} (hG : CycleFree H)
    {v w : W} (p : H.Walk v w) (h : List.IsChain (· ≠ ·) p.edges) : p.IsPath := by
  classical
  induction p with
  | nil => simp
  | @cons u' v' _ head tail ih =>
    have hcc := List.isChain_cons.mp (edges_cons _ _ ▸ h)
    refine cons_isPath_iff head tail |>.mpr ⟨ih hcc.2, ?_⟩
    rcases tail.length.eq_zero_or_pos with h' | h'
    · simp [nil_iff_support_eq.mp (length_eq_zero_iff.mp h'), head.ne]
    · by_contra hh
      apply hG <| cons head (tail.takeUntil u' hh)
      simp only [isCycle_def, isTrail_def, edges_cons, List.nodup_cons, ne_eq, reduceCtorEq,
        not_false_eq_true, support_cons, List.tail_cons, true_and]
      have : cons head (tail.takeUntil u' hh) |>.support.tail.Nodup :=
        tail.isPath_def.mp (ih hcc.2) |>.sublist <| List.IsInfix.sublist
          ⟨[], (tail.dropUntil u' hh).support.tail, by simp [← support_append]⟩
      refine ⟨⟨?_, edges_nodup_of_support_nodup this⟩, this⟩
      by_contra hhh
      refine hcc.1 s(u', v') ?_ rfl
      rw [← tail.cons_tail_eq (by simp [not_nil_iff_lt_length, h'])]
      have := IsPath.mk' this |>.eq_snd_of_mem_edges (Sym2.eq_swap ▸ hhh)
      simp [this, snd_takeUntil head.ne]

/-- A walk segmented into maximal same-piece chunks. The tag index records
the first piece so a direction change in the incidence walk cannot backtrack. -/
inductive Chunks (S : System V B) : V → V → Option B → Type u
  | nil (x : V) : Chunks S x x none
  | cons {x y z : V} {t : Option B} (b : B)
      (p : (S.piece b).Walk x y) (hne : x ≠ y)
      (hx : x ∈ S.members b) (hy : y ∈ S.members b)
      (tail : Chunks S y z t) (ht : t ≠ some b) :
      Chunks S x z (some b)

namespace Chunks
variable {S : System V B} {x y : V} {t : Option B}

def flatten : {x y : V} → {t : Option B} → Chunks S x y t → S.graph.Walk x y
  | _, _, _, .nil _ => .nil
  | _, _, _, .cons b p _ _ _ q _ => (p.mapLe (S.piece_le b)).append q.flatten

def skeleton : {x y : V} → {t : Option B} → Chunks S x y t → S.incidence.Walk (.inl x) (.inl y)
  | _, _, _, .nil _ => .nil
  | _, _, _, .cons _ _ _ hx hy q _ =>
    .cons (S.pointPiece hx) (.cons (S.pointPiece hy).symm q.skeleton)

@[simp] theorem length_flatten_nil (x : V) : (flatten (.nil x : Chunks S x x none)).length = 0 := rfl

theorem length_flatten_cons {x y z : V} {t : Option B} (b : B)
    (p : (S.piece b).Walk x y) (hne : x ≠ y) (hx : x ∈ S.members b) (hy : y ∈ S.members b)
    (q : Chunks S y z t) (ht : t ≠ some b) :
    (flatten (.cons b p hne hx hy q ht)).length = p.length + q.flatten.length := by
  simp [flatten]

/-- Every genuine simple path has such a decomposition: a same-piece
prefix is merged, and the new chunk cannot return to its starting point. -/
theorem of_isPath {x y : V} (p : S.graph.Walk x y) (hp : p.IsPath) :
    ∃ (t : Option B) (c : Chunks S x y t), c.flatten = p := by
  induction p with
  | nil => exact ⟨none,.nil _,rfl⟩
  | @cons x y z h q ih =>
    obtain ⟨b,hb⟩ := SimpleGraph.iSup_adj.mp h
    obtain ⟨hx,hy⟩ := S.supported hb
    obtain ⟨t,c,hc⟩ := ih ((cons_isPath_iff h q).mp hp).1
    cases c with
    | nil =>
      subst q
      exact ⟨some b,.cons b (.cons hb .nil) h.ne hx hy (.nil y) (by simp),rfl⟩
    | @cons _ v _ t d p hne hdy hdv tail htd =>
      by_cases he : b = d
      · subst d
        have hIn : v ∈ q.support := by
          rw [← hc]
          exact support_subset_support_append_left _ _ ((p.mapLe (S.piece_le b)).end_mem_support)
        have hn : x ≠ v := fun hv => ((cons_isPath_iff h q).mp hp).2 (hv.symm ▸ hIn)
        refine ⟨some b,.cons b (.cons hb p) hn hx hdv tail htd,?_⟩
        change Walk.cons h (.cons b p hne hdy hdv tail htd : Chunks S y z (some b)).flatten = _
        rw [hc]
      · refine ⟨some b,.cons b (.cons hb .nil) h.ne hx hy (.cons d p hne hdy hdv tail htd)
            (fun h => he (Option.some.inj h).symm),?_⟩
        change Walk.cons h (.cons d p hne hdy hdv tail htd : Chunks S y z (some d)).flatten = _
        rw [hc]

/-- Since each chunk has distinct endpoints and consecutive colors differ,
the projected walk has no adjacent repeated undirected edge. -/
theorem skeleton_chain (c : Chunks S x y t) : List.IsChain (· ≠ ·) c.skeleton.edges := by
  induction c with
  | nil => simp [skeleton]
  | @cons x y z t b p hne hx hy q ht ih =>
    change List.IsChain (· ≠ ·) (s((Sum.inl x : V ⊕ B), Sum.inr b) ::
      s((Sum.inr b : V ⊕ B), Sum.inl y) :: q.skeleton.edges)
    apply List.isChain_cons_cons.mpr
    refine ⟨?_,?_⟩
    · intro h
      rcases Sym2.eq_iff.mp h with h | h
      · cases h.1
      · exact hne (Sum.inl.inj h.1)
    · cases q with
      | nil => simp [skeleton]
      | @cons _ v _ t d p' hd hdx hdy tail htd =>
        apply List.isChain_cons_cons.mpr
        refine ⟨?_,ih⟩
        intro h
        rcases Sym2.eq_iff.mp h with h | h
        · cases h.1
        · exact ht (congrArg some (Sum.inr.inj h.1).symm)

theorem skeleton_path (c : Chunks S x y t) (hS : CycleFree S.incidence) : c.skeleton.IsPath :=
  hS.path_of_chain c.skeleton c.skeleton_chain

end Chunks

#print axioms Chunks.of_isPath
#print axioms Chunks.skeleton_path

/-- Both sorts embed at once. Local reflection is required only for
original endpoints belonging to the same original piece. -/
structure System.Map (S : System V B) (T : System W I) where
  point : V ↪ W
  tag : B ↪ I
  mapMem : ∀ {b x}, x ∈ S.members b → point x ∈ T.members (tag b)
  mapEdge : ∀ {b x y}, (S.piece b).Adj x y → (T.piece (tag b)).Adj (point x) (point y)
  reflectEdge : ∀ {b x y}, x ∈ S.members b → y ∈ S.members b →
    (T.piece (tag b)).Adj (point x) (point y) → (S.piece b).Adj x y

variable {S : System V B} {T : System W I}

namespace System.Map

def graphHom (e : S.Map T) : S.graph →g T.graph where
  toFun := e.point
  map_rel' := fun h => SimpleGraph.iSup_adj.mpr (by
    obtain ⟨b,hb⟩ := SimpleGraph.iSup_adj.mp h
    exact ⟨e.tag b,e.mapEdge hb⟩)

def incidenceHom (e : S.Map T) : S.incidence →g T.incidence where
  toFun := Sum.map e.point e.tag
  map_rel' := by
    rintro (x|b) (y|c) h
    · exact h
    · exact e.mapMem h
    · exact e.mapMem h
    · exact h

theorem incidenceHom_injective (e : S.Map T) : Function.Injective e.incidenceHom := by
  rintro (x|b) (y|c) h
  · exact congrArg Sum.inl (e.point.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (e.tag.injective (Sum.inr.inj h))

end System.Map

/-- The exact local diameter ceiling used in the printed sparse proof. -/
def DiameterTwo (S : System V B) : Prop :=
  ∀ b x y, x ∈ S.members b → y ∈ S.members b → (S.piece b).edist x y ≤ 2

theorem local_edist_le_host_walk (e : S.Map T) (hTwo : DiameterTwo S) {b : B}
    {x y : V} (hx : x ∈ S.members b) (hy : y ∈ S.members b) (hne : x ≠ y)
    (p : (T.piece (e.tag b)).Walk (e.point x) (e.point y)) :
    S.graph.edist x y ≤ (p.length : ℕ∞) := by
  have hNot0 : p.length ≠ 0 := by
    intro h0
    have he := p.edist_le
    rw [h0,Nat.cast_zero,le_zero_iff] at he
    exact hne (e.point.injective (SimpleGraph.edist_eq_zero_iff.mp he))
  by_cases h : p.length = 1
  · have ha := e.reflectEdge hx hy (p.adj_of_length_eq_one h)
    have hGraph : S.graph.Adj x y := SimpleGraph.iSup_adj.mpr ⟨b,ha⟩
    rw [h,Nat.cast_one,SimpleGraph.edist_eq_one_iff_adj.mpr hGraph]
  · have ht : (2 : ℕ∞) ≤ p.length := by
      exact_mod_cast (show 2 ≤ p.length by omega)
    exact (SimpleGraph.edist_anti (S.piece_le b)).trans ((hTwo b x y hx hy).trans ht)

theorem Chunks.skeleton_head? {x y : V} {t : Option B} (p : Chunks S x y t)
    (e : S.Map T) :
    (p.skeleton.support.map (Sum.map e.point e.tag)).head? = some (.inl (e.point x)) := by
  cases p <;> rfl

theorem Chunks.skeleton_head?_unmapped {x y : W} {t : Option I} (p : Chunks T x y t) :
    p.skeleton.support.head? = some (.inl x) := by
  cases p <;> rfl

/-- Matching incidence paths identifies the pieces and the intermediate
points, not just the total distances. Each host chunk can be replaced
by a route no longer in the corresponding original piece. -/
theorem Chunks.compare_length (e : S.Map T) (hTwo : DiameterTwo S)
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
      have hFirst := local_edist_le_host_walk e hTwo hx hy hne p'
      have hLast := ih tail' hRest
      rw [length_flatten_cons,Nat.cast_add]
      exact SimpleGraph.edist_triangle.trans (add_le_add hFirst hLast)

/-- In a cycle-free incidence host, a locally induced map of pieces of
diameter at most two is a global distance-preserving injection.  The
host pieces may themselves be arbitrary and there is no bounded-degree
or finite-size hypothesis in this metric theorem. -/
theorem System.Map.preservesEDist (e : S.Map T)
    (hConn : S.graph.Preconnected) (hAcyc : CycleFree T.incidence)
    (hTwo : DiameterTwo S) :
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
  have he : pg.skeleton.map e.incidenceHom = qg.skeleton :=
    hAcyc.unique_walk_path _ _ hPS hQS
  have hh : pg.skeleton.support.map (Sum.map e.point e.tag) = qg.skeleton.support := by
    have hs := congrArg Walk.support he
    rw [Walk.support_map] at hs
    exact hs
  apply le_antisymm
  · calc
      _ ≤ ((p.map e.graphHom).length : ℕ∞) := (p.map e.graphHom).edist_le
      _ = S.graph.edist x y := by rw [Walk.length_map,hpD,hSR.coe_dist_eq_edist]
  · have h := pg.compare_length e hTwo qg hh
    rwa [hqg,hqD,hTR.coe_dist_eq_edist] at h

def System.Map.toIsometricEmbedding (e : S.Map T)
    (hConn : S.graph.Preconnected) (hAcyc : CycleFree T.incidence)
    (hTwo : DiameterTwo S) : S.graph ↪g T.graph where
  toFun := e.point
  inj' := e.point.injective
  map_rel_iff' := by
    intro x y
    change T.graph.Adj (e.point x) (e.point y) ↔ S.graph.Adj x y
    rw [← SimpleGraph.edist_eq_one_iff_adj,← SimpleGraph.edist_eq_one_iff_adj]
    rw [e.preservesEDist hConn hAcyc hTwo x y]

#print axioms System.Map.preservesEDist
#print axioms System.Map.toIsometricEmbedding

end BlockIncidence
end IU.Root
