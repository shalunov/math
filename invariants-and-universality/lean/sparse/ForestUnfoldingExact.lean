module
public import BlockIncidenceUnfold
public import SingularSparseConnector

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.ForestHost
open Unfold InternalSparse
noncomputable section

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Removing a real edge drops exactly one neighbor at its first endpoint,
including when the endpoint has finite degree. -/
theorem cut_valency_add_one {a b : V} (h : G.Adj a b) :
    valency (G.deleteEdges {s(a,b)}) a + 1 = valency G a := by
  classical
  let v : G.neighborSet a := ⟨b,h⟩
  let e : ((G.deleteEdges {s(a,b)}).neighborSet a) ≃ {w : G.neighborSet a // w ≠ v} :=
    ⟨fun x => ⟨⟨x.val,(deleteEdges_adj.mp x.property).1⟩,fun he =>
        (deleteEdges_adj.mp x.property).2 (Set.mem_singleton_iff.mpr
          (congrArg (fun y : V => s(a,y)) (congrArg Subtype.val he)))⟩,
      fun x => ⟨x.val.val,deleteEdges_adj.mpr ⟨x.val.property,fun he => by
        obtain he | he := Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)
        · exact x.property (Subtype.ext he.2)
        · exact h.ne he.1⟩⟩,
      fun _ => rfl,fun _ => rfl⟩
  change Cardinal.mk ((G.deleteEdges {s(a,b)}).neighborSet a) + 1 = Cardinal.mk (G.neighborSet a)
  rw [Cardinal.mk_congr e, ← Cardinal.mk_option]
  exact Cardinal.mk_congr (Equiv.optionSubtypeNe v)

theorem cut_valency_off {a b x : V} (ha : x ≠ a) (hb : x ≠ b) :
    valency (G.deleteEdges {s(a,b)}) x = valency G x := by
  refine Cardinal.mk_congr ⟨fun y => ⟨y.val,(deleteEdges_adj.mp y.property).1⟩,
    fun y => ⟨y.val,deleteEdges_adj.mpr ⟨y.property,fun hy => ?_⟩⟩,
    fun _ => rfl,fun _ => rfl⟩
  exact (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hy)).elim
    (fun he => ha he.1) (fun he => hb he.1)

theorem cut_valency_le (G : SimpleGraph V) (a b x : V) :
    valency (G.deleteEdges {s(a,b)}) x ≤ valency G x := by
  let f (v : (G.deleteEdges {s(a,b)}).neighborSet x) : G.neighborSet x :=
    ⟨v.val,(deleteEdges_adj.mp v.property).1⟩
  exact Cardinal.mk_le_of_injective (f := f) (fun _ _ h => Subtype.ext (congrArg (fun p : G.neighborSet x => p.val) h))

theorem paired_cut_valency (f : G →g H) (hf : Function.Injective f)
    (hv : PreservesValency G H f) {a b : V} (ha : G.Adj a b) :
    ∀ x, valency (G.deleteEdges {s(a,b)}) x =
      valency (H.deleteEdges {s(f a,f b)}) (f x) := by
  intro x
  by_cases hxa : x = a
  · subst x
    exact Cardinal.add_one_inj.mp ((cut_valency_add_one ha).trans
      ((hv a).trans (cut_valency_add_one (f.map_adj ha)).symm))
  by_cases hxb : x = b
  · subst x
    rw [Sym2.eq_swap (a := a) (b := b),Sym2.eq_swap (a := f a) (b := f b)]
    exact Cardinal.add_one_inj.mp ((cut_valency_add_one ha.symm).trans
      ((hv b).trans (cut_valency_add_one (f.map_adj ha.symm)).symm))
  rw [cut_valency_off hxa hxb,cut_valency_off (fun h => hxa (hf h)) (fun h => hxb (hf h))]
  exact hv x

theorem map_cut_edge_iff (f : G →g H) (hf : Function.Injective f) (a b x y : V) :
    s(f x,f y) = s(f a,f b) ↔ s(x,y) = s(a,b) := by
  simp only [Sym2.eq_iff, hf.eq_iff]

def cutHom (f : G →g H) (hf : Function.Injective f) (a b : V) :
    G.deleteEdges {s(a,b)} →g H.deleteEdges {s(f a,f b)} where
  toFun := f
  map_rel' := fun h => deleteEdges_adj.mpr ⟨f.map_adj (deleteEdges_adj.mp h).1, fun he =>
    (deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mpr
      ((map_cut_edge_iff f hf _ _ _ _).mp (Set.mem_singleton_iff.mp he)))⟩

theorem cutHom_apply (f : G →g H) (hf : Function.Injective f) (a b x : V) :
    cutHom f hf a b x = f x := rfl

/-- Image paths in an acyclic target cannot bypass the removed edge, even
if after cutting the source has many components. -/
theorem paired_cut_isometry (hG : G.Preconnected) (hH : CycleFree H)
    (f : G →g H) (hf : Function.Injective f) (a b : V) :
    ∀ x y, (H.deleteEdges {s(f a,f b)}).edist (f x) (f y) =
      (G.deleteEdges {s(a,b)}).edist x y := by
  classical
  intro x y
  let cutG := G.deleteEdges {s(a,b)}
  let cutH := H.deleteEdges {s(f a,f b)}
  change cutH.edist (f x) (f y) = cutG.edist x y
  apply le_antisymm
  · rw [edist_eq_sInf (G := cutG)]
    refine le_sInf ?_
    rintro _ ⟨p,rfl⟩
    have hm := cutH.edist_le (p.map (cutHom f hf a b))
    rwa [length_map] at hm
  · rw [edist_eq_sInf (G := cutH)]
    refine le_sInf ?_
    rintro _ ⟨p,rfl⟩
    let q : G.Path x y := choosePath hG x y
    let p' := p.bypass
    have hp' : p'.IsPath := p.bypass_isPath
    have hEq : q.val.map f = p'.mapLe (H.deleteEdges_le _) :=
      hH.unique_walk_path _ _ (q.property.map hf)
        ((isPath_mapLe _).mpr hp')
    have hNot : s(a,b) ∉ q.val.edges := by
      intro hep
      have he : s(f a,f b) ∈ (q.val.map f).edges := by
        rw [edges_map]
        exact List.mem_map.mpr ⟨s(a,b),hep,by rw [Sym2.map_mk]⟩
      rw [hEq,edges_mapLe_eq_edges] at he
      have hp := p'.edges_subset_edgeSet he
      rw [edgeSet_deleteEdges] at hp
      exact hp.2 (Set.mem_singleton _)
    let q' : cutG.Walk x y := q.val.toDeleteEdge s(a,b) hNot
    have hlenQ : q'.length = q.val.length := by
      have h := congrArg Walk.length (mapLe_toDeleteEdges_eq {s(a,b)}
        (p := q.val) (fun _ hh hm => hNot (Set.mem_singleton_iff.mp hm ▸ hh)))
      rw [length_mapLe] at h
      exact h
    have hlen : q.val.length = p'.length := by
      have h := congrArg Walk.length hEq
      rwa [length_map,length_mapLe] at h
    have hLe : (q'.length : ℕ∞) ≤ p.length := by
      rw [hlenQ,hlen]
      exact_mod_cast p.length_bypass_le_length
    exact (cutG.edist_le q').trans hLe

theorem cycleFree_of_le (hH : CycleFree H) {K : SimpleGraph W} (h : K ≤ H) :
    CycleFree K := by
  intro w p hp
  exact hH (p.mapLe h) (hp.mapLe h)

/-- The first-step copy of a neighbor of the chosen root. -/
def firstHistory {a r : W} (h : H.Adj a r) : History H r :=
  ⟨a,[r],⟨h,by simp,rfl⟩⟩

/-- Keep the whole unfolding and remove just its singled-out initial edge.
The unused component need not be discarded. -/
def orientedForest {a r : W} (h : H.Adj a r) : SimpleGraph (History H r) :=
  (History.graph H r).deleteEdges {s(firstHistory h,History.bottom H r)}

theorem orientedForest_cycleFree {a r : W} (h : H.Adj a r) : CycleFree (orientedForest h) :=
  cycleFree_of_le (History.cycleFree H r) (deleteEdges_le _)

theorem orientedForest_cap {κ : Cardinal.{u}} {a r : W} (h : H.Adj a r)
    (hκ : ∀ x, valency H x < κ) (x : History H r) :
    valency (orientedForest h) x < κ :=
  (cut_valency_le _ _ _ _).trans_lt ((History.valency_eq x).trans_lt (hκ x.head))

theorem lift_self (hG : G.Preconnected) (hAcyc : CycleFree G)
    (f : G →g H) (hf : Function.Injective f) (r : V) :
    liftPoint hG f hf r r = History.bottom H (f r) := by
  classical
  have he : (choosePath hG r r).val = Walk.nil :=
    hAcyc.unique_walk_path _ _ (choosePath hG r r).property (by simp)
  refine History.eq_of_data ?_ ?_
  · rfl
  · change ((choosePath hG r r).val.map f).support.tail = []
    rw [he]
    rfl

theorem lift_first (hG : G.Preconnected) (hAcyc : CycleFree G)
    (f : G →g H) (hf : Function.Injective f) {a r : V} (h : G.Adj a r) :
    liftPoint hG f hf r a = firstHistory (f.map_adj h) := by
  classical
  have he : (choosePath hG a r).val = h.toWalk :=
    hAcyc.unique_walk_path _ _ (choosePath hG a r).property (.of_adj h)
  refine History.eq_of_data ?_ ?_
  · rfl
  · change ((choosePath hG a r).val.map f).support.tail = [f r]
    rw [he]
    rfl

/-- Exact oriented-edge unfolding. All receiving ambient degrees are taken
in the actual forest after the cut, and distances include infinity. -/
theorem oriented_forest_lift (hG : G.Preconnected) (hAcyc : CycleFree G)
    (f : G →g H) (hf : Function.Injective f) (hv : PreservesValency G H f)
    {a r : V} (h : G.Adj a r) :
    ∃ e : G.deleteEdges {s(a,r)} ↪g orientedForest (f.map_adj h),
      (∀ x, (e x).head = f x) ∧ e r = History.bottom H (f r) ∧
      PreservesValency (G.deleteEdges {s(a,r)}) (orientedForest (f.map_adj h)) e ∧
      PreservesEDist (G.deleteEdges {s(a,r)}) (orientedForest (f.map_adj h)) e := by
  classical
  let g : G →g History.graph H (f r) := liftHom hG hAcyc f hf r
  have hg : Function.Injective g := liftPoint_injective hG f hf r
  have hhead (x : V) : (g x).head = f x := rfl
  have hr : g r = History.bottom H (f r) := lift_self hG hAcyc f hf r
  have ha : g a = firstHistory (f.map_adj h) := lift_first hG hAcyc f hf h
  have deg : PreservesValency G (History.graph H (f r)) g := fun x =>
    (hv x).trans ((History.valency_eq (g x)).trans (congrArg (valency H) (hhead x))).symm
  have hCut (x y : V) : (orientedForest (f.map_adj h)).edist (g x) (g y) =
      (G.deleteEdges {s(a,r)}).edist x y := by
    unfold orientedForest
    rw [← hr,← ha]
    exact paired_cut_isometry hG (History.cycleFree H (f r)) g hg a r x y
  let e : G.deleteEdges {s(a,r)} ↪g orientedForest (f.map_adj h) :=
    ⟨⟨g,hg⟩,fun {x y} => by
      rw [← edist_eq_one_iff_adj,← edist_eq_one_iff_adj]
      exact iff_of_eq (congrArg (fun d : ℕ∞ => d = 1) (hCut x y))⟩
  refine ⟨e,hhead,hr,?_,fun x y => hCut x y⟩
  intro x
  change valency (G.deleteEdges {s(a,r)}) x = valency (orientedForest (f.map_adj h)) (g x)
  unfold orientedForest
  rw [← hr,← ha]
  exact paired_cut_valency g hg deg h x

/-- Size, acyclicity, and the actual strict cap for every forest copy. -/
theorem oriented_forest_host_bounds {κ : Cardinal.{u}} {a r : W} (h : H.Adj a r)
    (hκ : ℵ₀ ≤ κ) (hW : Cardinal.mk W ≤ κ) (hDeg : ∀ x, valency H x < κ) :
    Cardinal.mk (History H r) ≤ κ ∧ CycleFree (orientedForest h) ∧
      ∀ x, valency (orientedForest h) x < κ :=
  ⟨History.mk_le hκ hW,orientedForest_cycleFree h,orientedForest_cap h hDeg⟩

#print axioms cut_valency_add_one
#print axioms paired_cut_isometry
#print axioms oriented_forest_lift
#print axioms oriented_forest_host_bounds

/-- An induced copy transfers cycles in either direction, provided the whole
cycle lies in the copy. -/
theorem cycle_staying_in_image {f : G ↪g H} (hG : CycleFree G) {x : W}
    (p : H.Walk x x) (hp : p.IsCycle) (hs : ∀ v ∈ p.support, v ∈ Set.range f) : False := by
  let q := p.induce (Set.range f) hs
  have hq : q.IsCycle := by
    apply Walk.IsCycle.of_map (f := (Embedding.induce (Set.range f)).toHom)
    have he : q.map (Embedding.induce (Set.range f)).toHom = p := p.map_induce hs
    rwa [he]
  let e := f.isoInduceRange.symm
  exact hG (q.map e.toEmbedding.toHom) (hq.map e.injective)

theorem induced_cycleFree (hH : CycleFree H) (f : G ↪g H) : CycleFree G :=
  fun _ p hp => hH (p.map f.toHom) (hp.map f.injective)

theorem neighbor_valency_of_fills (f : G ↪g H) (x : V) (h : FillsStar G H f x) :
    valency G x = valency H (f x) := by
  apply Cardinal.mk_congr
  apply Equiv.ofBijective (f.mapNeighborSet x)
  refine ⟨(f.mapNeighborSet x).injective,?_⟩
  rintro ⟨y,hy⟩
  rw [← h] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨⟨z,hz⟩,rfl⟩

theorem sigma_reachable_same {I : Type u} {X : I → Type u} (A : ∀ i, SimpleGraph (X i))
    {x y : Σ i, X i} (h : (sigmaGraph A).Reachable x y) : x.1 = y.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.choose.trans ih

theorem sigma_cycleFree {I : Type u} {X : I → Type u} (A : ∀ i, SimpleGraph (X i))
    (hA : ∀ i, CycleFree (A i)) : CycleFree (sigmaGraph A) := by
  classical
  intro z p hp
  apply cycle_staying_in_image (f := sigmaGraphIn A z.1) (hA z.1) p hp
  intro w hw
  have he := sigma_reachable_same A (p.takeUntil w hw).reachable
  cases w with
  | mk j y =>
    change z.1 = j at he
    subst j
    exact ⟨y,rfl⟩

/-- Exact weak embedding into the induced low-degree part of an arbitrary host. -/
def strictSub {κ : Cardinal.{u}} (H : SimpleGraph W) : Set W :=
  {x | valency H x < κ}

theorem strictSub_cap {κ : Cardinal.{u}} (H : SimpleGraph W) (x : strictSub (κ := κ) H) :
    valency (H.induce (strictSub H)) x < κ :=
  (Cardinal.mk_le_of_injective ((Embedding.induce _ : H.induce _ ↪g H).mapNeighborSet x).injective)
    |>.trans_lt x.property

def trimWeak {κ : Cardinal.{u}} (f : G →g H) (hv : PreservesValency G H f)
    (hG : ∀ x, valency G x < κ) : G →g H.induce (strictSub (κ := κ) H) where
  toFun x := ⟨f x,(hv x).symm.trans_lt (hG x)⟩
  map_rel' := fun h => f.map_adj h

theorem trimWeak_exact {κ : Cardinal.{u}} (f : G →g H) (hi : Function.Injective f)
    (hv : PreservesValency G H f) (hG : ∀ x, valency G x < κ) :
    Function.Injective (trimWeak f hv hG) ∧
      PreservesValency G (H.induce (strictSub H)) (trimWeak f hv hG) := by
  have hf : Function.Injective (trimWeak f hv hG) := fun _ _ h =>
    hi (congrArg (fun z : strictSub (κ := κ) H => z.val) h)
  refine ⟨hf,fun x => le_antisymm ?_ ?_⟩
  · let g (y : G.neighborSet x) : (H.induce (strictSub H)).neighborSet (trimWeak f hv hG x) :=
      ⟨trimWeak f hv hG y.val,(trimWeak f hv hG).map_adj y.property⟩
    exact Cardinal.mk_le_of_injective (f := g)
      (fun _ _ h => Subtype.ext (hf (congrArg (fun z => z.val) h)))
  · exact (Cardinal.mk_le_of_injective
      ((Embedding.induce _ : H.induce _ ↪g H).mapNeighborSet (trimWeak f hv hG x)).injective)
      |>.trans_eq (hv x).symm

abbrev OrientedEdge (H : SimpleGraph W) :=
  {p : W × W // H.Adj p.1 p.2}

abbrev BankIndex (κ : Cardinal.{u}) (H : SimpleGraph W) := κ.out × OrientedEdge H
abbrev BankVerts (κ : Cardinal.{u}) (H : SimpleGraph W) :=
  Σ i : BankIndex κ H, History H i.2.val.2

def bankGraph (κ : Cardinal.{u}) (H : SimpleGraph W) : SimpleGraph (BankVerts κ H) :=
  sigmaGraph (fun i => orientedForest i.2.property)

theorem bankGraph_cycleFree (κ : Cardinal.{u}) (H : SimpleGraph W) : CycleFree (bankGraph κ H) :=
  sigma_cycleFree _ (fun i => orientedForest_cycleFree i.2.property)

theorem bankGraph_cap {κ : Cardinal.{u}} (H : SimpleGraph W) (h : ∀ x, valency H x < κ) :
    ∀ x, valency (bankGraph κ H) x < κ := by
  rintro ⟨i,x⟩
  exact (sigmaGraphIn_valency (fun j : BankIndex κ H => orientedForest j.2.property) i x).symm.trans_lt
    (orientedForest_cap i.2.property h x)

theorem bankGraph_size {κ : Cardinal.{u}} (H : SimpleGraph W)
    (hκ : ℵ₀ ≤ κ) (hW : Cardinal.mk W ≤ κ) :
    Cardinal.mk (BankVerts κ H) ≤ κ := by
  have prodW : Cardinal.mk (W × W) ≤ κ := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact (mul_le_mul' hW hW).trans_eq (Cardinal.mul_eq_self hκ)
  have hIndex : Cardinal.mk (BankIndex κ H) ≤ κ := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id,Cardinal.mk_out]
    exact (mul_le_mul' le_rfl ((Cardinal.mk_subtype_le _).trans prodW)).trans_eq
      (Cardinal.mul_eq_self hκ)
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ _ (fun i => History.mk_le hκ hW)).trans
    (by rw [Cardinal.sum_const']; exact (mul_le_mul' hIndex le_rfl).trans_eq (Cardinal.mul_eq_self hκ))

/-- Every edge in the source component stays, and the only possible extra
edge at a source vertex is the one connector edge, now cut. -/
theorem old_fillsStar_after_cut {I Z : Type u} {X : I → Type u}
    (A : ∀ i, SimpleGraph (X i)) (C : SimpleGraph Z) (r : ∀ i, X i) (slot : I ↪ Z)
    (i : I) :
    ∃ f : A i ↪g (SparseConnector.attach A C r slot).deleteEdges
        {s(SparseConnector.crownIn A C r slot (slot i),
          SparseConnector.oldIn A C r slot i (r i))},
      (∀ x, f x = SparseConnector.oldIn A C r slot i x) ∧
      ∀ x, FillsStar (A i) ((SparseConnector.attach A C r slot).deleteEdges
        {s(SparseConnector.crownIn A C r slot (slot i),
          SparseConnector.oldIn A C r slot i (r i))}) f x := by
  let H := SparseConnector.attach A C r slot
  let o := SparseConnector.oldIn A C r slot i
  let a := SparseConnector.crownIn A C r slot (slot i)
  let b := o (r i)
  let K := H.deleteEdges {s(a,b)}
  have hc (x y : X i) : s(o x,o y) ≠ s(a,b) := fun he => by
    rcases Sym2.eq_iff.mp he with ⟨he,_⟩ | ⟨_,he⟩
    · change (Sum.inl ⟨i,x⟩ : SparseConnector.Attached (X := X) (Z := Z)) =
        Sum.inr (slot i) at he
      cases he
    · change (Sum.inl ⟨i,y⟩ : SparseConnector.Attached (X := X) (Z := Z)) =
        Sum.inr (slot i) at he
      cases he
  let f : A i ↪g K := ⟨o.toEmbedding,fun {x y} => by
    change K.Adj (o x) (o y) ↔ (A i).Adj x y
    rw [deleteEdges_adj]
    exact ⟨fun h => o.map_adj_iff.mp h.1,fun h => ⟨o.map_adj_iff.mpr h,hc x y⟩⟩⟩
  refine ⟨f,fun _ => rfl,fun x => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact f.toHom.map_adj hy
  · intro y hz
    obtain ⟨hh,hdel⟩ := deleteEdges_adj.mp hz
    rcases y with (⟨j,y⟩|z)
    · have hw : (sigmaGraph A).Adj ⟨i,x⟩ ⟨j,y⟩ := hh
      obtain ⟨he,hwy⟩ := hw
      change i = j at he
      subst j
      exact ⟨y,hwy,rfl⟩
    · have hw : z = slot i ∧ x = r i := hh
      obtain ⟨rfl,rfl⟩ := hw
      exact (hdel (Set.mem_singleton_iff.mpr Sym2.eq_swap)).elim

theorem connector_attached_cycleFree {I Z : Type u} {X : I → Type u}
    (A : ∀ i, SimpleGraph (X i)) (C : SimpleGraph Z) (r : ∀ i, X i) (slot : I ↪ Z)
    (hA : ∀ i, CycleFree (A i)) (hC : ∀ ⦃x y⦄, C.Adj x y → C.IsBridge s(x,y)) :
    CycleFree (SparseConnector.attach A C r slot) := by
  intro x p hp
  obtain ⟨i,hi⟩ := SparseConnector.noConnectorCycle A C r slot hC p hp
  exact cycle_staying_in_image (f := SparseConnector.oldIn A C r slot i) (hA i) p hp
    (fun y hy => (hi y hy).elim fun z hz => ⟨z,hz.symm⟩)

theorem component_size (G : SimpleGraph V) :
    Cardinal.mk G.ConnectedComponent ≤ Cardinal.mk V := by
  exact Cardinal.mk_le_of_surjective (f := G.connectedComponentMk) (fun c => c.exists_rep)

theorem component_cast_val (G : SimpleGraph V) {p q : G.ConnectedComponent} (e : p = q)
    (x : ↑p.supp) : (cast (congrArg (fun c : G.ConnectedComponent => (↑c.supp : Type u)) e) x :
      ↑q.supp).val = x.val := by
  subst q
  rfl

def componentIso (G : SimpleGraph V) : G ≃g
    sigmaGraph (fun i : G.ConnectedComponent => i.toSimpleGraph) where
  toFun x := ⟨G.connectedComponentMk x,⟨x,rfl⟩⟩
  invFun x := x.2.val
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨j,⟨x,hx⟩⟩
    change G.connectedComponentMk x = j at hx
    subst j
    rfl
  map_rel_iff' := by
    intro x y
    let p := G.connectedComponentMk x
    let q := G.connectedComponentMk y
    let xx : ↑p.supp := ⟨x,rfl⟩
    change (∃ he : p = q, G.Adj
      (cast (congrArg (fun c : G.ConnectedComponent => (↑c.supp : Type u)) he) xx :
        ↑q.supp).val y) ↔ G.Adj x y
    constructor
    · rintro ⟨he,ha⟩
      rwa [component_cast_val G he xx] at ha
    · intro h
      have he : p = q := ConnectedComponent.connectedComponentMk_eq_of_adj h
      refine ⟨he,?_⟩
      rw [component_cast_val G he xx]
      exact h

/-- Uniformly assemble a componentwise embedding into distinct summands. -/
def sigmaEmbedding {I J : Type u} {X : I → Type u} {Y : J → Type u}
    {A : ∀ i, SimpleGraph (X i)} {B : ∀ j, SimpleGraph (Y j)}
    (m : I ↪ J) (f : ∀ i, A i ↪g B (m i)) : sigmaGraph A ↪g sigmaGraph B :=
  ⟨⟨fun x => ⟨m x.1,f x.1 x.2⟩,by
    rintro ⟨i,x⟩ ⟨j,y⟩ hh
    have hij : i = j := m.injective (congrArg Sigma.fst hh)
    subst j
    have hh' : (⟨m i,f i x⟩ : Σ j,Y j) = ⟨m i,f i y⟩ := hh
    have hxy := (f i).injective (eq_of_heq (Sigma.mk.inj hh').2)
    subst y
    rfl⟩,by
      rintro ⟨i,x⟩ ⟨j,y⟩
      change (sigmaGraph B).Adj ⟨m i,f i x⟩ ⟨m j,f j y⟩ ↔ (sigmaGraph A).Adj ⟨i,x⟩ ⟨j,y⟩
      by_cases h : i = j
      · subst j
        exact (sigmaGraphIn B _).map_adj_iff.trans
          ((f i).map_adj_iff.trans (sigmaGraphIn A _).map_adj_iff.symm)
      · have h' : m i ≠ m j := fun he => h (m.injective he)
        simp [sigmaGraph,h,h']⟩

theorem sigmaEmbedding_valency {I J : Type u} {X : I → Type u} {Y : J → Type u}
    {A : ∀ i, SimpleGraph (X i)} {B : ∀ j, SimpleGraph (Y j)}
    (m : I ↪ J) (f : ∀ i, A i ↪g B (m i))
    (hv : ∀ i, PreservesValency (A i) (B (m i)) (f i)) :
    PreservesValency (sigmaGraph A) (sigmaGraph B) (sigmaEmbedding m f) := by
  rintro ⟨i,x⟩
  exact (sigmaGraphIn_valency A i x).symm.trans ((hv i x).trans
    (sigmaGraphIn_valency B (m i) (f i x)))

theorem sigmaEmbedding_isometry {I J : Type u} {X : I → Type u} {Y : J → Type u}
    {A : ∀ i, SimpleGraph (X i)} {B : ∀ j, SimpleGraph (Y j)}
    (m : I ↪ J) (f : ∀ i, A i ↪g B (m i))
    (hd : ∀ i, PreservesEDist (A i) (B (m i)) (f i)) :
    PreservesEDist (sigmaGraph A) (sigmaGraph B) (sigmaEmbedding m f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  change (sigmaGraph B).edist ⟨m i,f i x⟩ ⟨m j,f j y⟩ = (sigmaGraph A).edist ⟨i,x⟩ ⟨j,y⟩
  by_cases hij : i = j
  · subst j
    exact (sigmaGraphIn_isometry B (m i) (f i x) (f i y)).trans
      ((hd i x y).trans (sigmaGraphIn_isometry A i x y).symm)
  · rw [edist_eq_top_of_not_reachable (fun h => hij (m.injective (sigma_reachable_same B h))),
      edist_eq_top_of_not_reachable (fun h => hij (sigma_reachable_same A h))]

/-- Using separate copies per chosen component tag, undo all the connector
edges in one host bank. The weak map is used only before unfolding. -/
theorem attached_into_bank {κ : Cardinal.{u}} {I Z : Type u} {X : I → Type u}
    {A : ∀ i, SimpleGraph (X i)} {C : SimpleGraph Z} {r : ∀ i, X i} {slot : I ↪ Z}
    (idx : I ↪ κ.out)
    (hConn : (SparseConnector.attach A C r slot).Preconnected)
    (hFree : CycleFree (SparseConnector.attach A C r slot))
    (f : SparseConnector.attach A C r slot →g H) (hf : Function.Injective f)
    (hv : PreservesValency (SparseConnector.attach A C r slot) H f) :
    ∃ e : sigmaGraph A ↪g bankGraph κ H,
      PreservesValency (sigmaGraph A) (bankGraph κ H) e ∧
      PreservesEDist (sigmaGraph A) (bankGraph κ H) e := by
  let L := SparseConnector.attach A C r slot
  let a (i : I) := SparseConnector.crownIn A C r slot (slot i)
  let b (i : I) := SparseConnector.oldIn A C r slot i (r i)
  have he (i : I) : L.Adj (a i) (b i) := ⟨rfl,rfl⟩
  let ij (i : I) : BankIndex κ H := ⟨idx i,⟨⟨f (a i),f (b i)⟩,f.map_adj (he i)⟩⟩
  let m : I ↪ BankIndex κ H := ⟨ij,fun _ _ h =>
    idx.injective (congrArg (fun v : BankIndex κ H => v.1) h)⟩
  have all (i : I) : ∃ e : A i ↪g orientedForest (f.map_adj (he i)),
      PreservesValency (A i) (orientedForest (f.map_adj (he i))) e ∧
      PreservesEDist (A i) (orientedForest (f.map_adj (he i))) e := by
    obtain ⟨u,_,hu⟩ := old_fillsStar_after_cut A C r slot i
    obtain ⟨v,_,_,hv',hd⟩ := oriented_forest_lift hConn hFree f hf hv (he i)
    have huD : PreservesEDist _ _ u := anchor_distance_criterion u ∅
      (fun x _ => hu x) (by simp)
    refine ⟨v.comp u,fun x => (neighbor_valency_of_fills u x (hu x)).trans (hv' (u x)),?_⟩
    exact fun x y => (hd (u x) (u y)).trans (huD x y)
  choose e hVal hDist using all
  let B (j : BankIndex κ H) := orientedForest j.2.property
  exact ⟨sigmaEmbedding (B := B) m e,sigmaEmbedding_valency (B := B) m e hVal,
    sigmaEmbedding_isometry (B := B) m e hDist⟩

abbrev ForestCode (κ : Cardinal.{u}) := {G : CappedGraph κ // CycleFree G.val.graph}
abbrev TreeCode (κ : Cardinal.{u}) :=
  {G : ForestCode κ // Cardinal.mk G.val.val.verts = κ ∧ G.val.val.graph.Connected}

def ForestCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : ForestCode κ) => ∃ f : G.val.val.graph ↪g H.val.val.graph,
    PreservesValency G.val.val.graph H.val.val.graph f ∧ PreservesEDist G.val.val.graph H.val.val.graph f) q

def WeakTreeCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : TreeCode κ) (H : GraphCode κ) => ∃ f : G.val.val.val.graph →g H.graph,
    Function.Injective f ∧ PreservesValency G.val.val.val.graph H.graph f) q

def unrollReceiver {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (H : GraphCode κ) : ForestCode κ :=
  let K := H.graph.induce (strictSub (κ := κ) H.graph)
  let hCard := bankGraph_size K hκ ((Cardinal.mk_subtype_le _).trans H.cardVertsLe)
  let e := GraphCode.normalIso (bankGraph κ K) hCard
  ⟨⟨GraphCode.ofGraph (bankGraph κ K) hCard,
    fun x => (valency_iso e.symm x).trans_lt (bankGraph_cap K (strictSub_cap H.graph) _)⟩,
    induced_cycleFree (bankGraph_cycleFree κ K) e.symm.toEmbedding⟩

/-- Exact first equality of 17.4.1, including arbitrary weak hosts and
test trees of size exactly κ. No countable-block assertion is used. -/
theorem uni_val_unroll_weak_tree_clause {κ q : Cardinal.{u}} (hκ : κ.IsSingular) :
    ForestCover κ q ↔ WeakTreeCover κ q := by
  classical
  constructor
  · intro h
    exact cofinalAt_of_coding (fun G : TreeCode κ => G.val) (fun H : ForestCode κ => H.val.val)
      (fun _ _ ⟨f,hv,_⟩ => ⟨f.toHom,f.injective,hv⟩) q h
  · intro h
    obtain ⟨J,T,hJ,hT,hLeaves⟩ := SparseConnector.singular_leaf_bank hκ
    let Z := SparseConnector.Crown T
    let C := SparseConnector.crown T
    let build (F : ForestCode κ) : TreeCode κ := by
      let G := F.val.val.graph
      let A (i : G.ConnectedComponent) := i.toSimpleGraph
      let a (i : G.ConnectedComponent) : i.supp := Classical.choice i.connected_toSimpleGraph.nonempty
      have hI : Cardinal.mk G.ConnectedComponent ≤ κ := (component_size G).trans F.val.val.cardVertsLe
      let idx : G.ConnectedComponent ↪ SparseConnector.Leaves T :=
        Classical.choice ((Cardinal.le_def _ _).mp (hI.trans_eq hLeaves.symm))
      let slot : G.ConnectedComponent ↪ Z := idx.trans (SparseConnector.leafEmbedding T)
      let L := SparseConnector.attach A C a slot
      have hSize : Cardinal.mk (SparseConnector.Attached (X := fun i : G.ConnectedComponent => ↑i.supp) (Z := Z)) = κ :=
        SparseConnector.attach_size hκ.aleph0_le hI
          (fun _ => (Cardinal.mk_subtype_le _).trans F.val.val.cardVertsLe)
          (SparseConnector.crown_size T hκ.aleph0_le hJ.le hLeaves)
      let e := GraphCode.normalIso L hSize.le
      have hConn := SparseConnector.attach_connected A C a slot
        (SparseConnector.crown_connected T) (fun i => i.connected_toSimpleGraph)
      have hFree := connector_attached_cycleFree A C a slot
        (fun i => induced_cycleFree F.property (Embedding.induce i.supp))
        (fun {_ _} => SparseConnector.crown_edge_bridge T)
      have hCap (x) : valency L x < κ := SparseConnector.attach_cap A C a slot hκ.aleph0_le
        (fun i y => (Cardinal.mk_le_of_injective
          ((Embedding.induce i.supp : A i ↪g G).mapNeighborSet y).injective).trans_lt (F.val.property y.val))
        (SparseConnector.crown_strict_cap T hκ.aleph0_le hJ hT) x
      exact ⟨⟨⟨GraphCode.ofGraph L hSize.le,fun x => (valency_iso e.symm x).trans_lt (hCap _)⟩,
        induced_cycleFree hFree e.symm.toEmbedding⟩,
        (Cardinal.mk_congr e.toEquiv).symm.trans hSize, Connected.map e.toEmbedding.toHom e.surjective hConn⟩
    refine cofinalAt_of_coding build (unrollReceiver hκ.aleph0_le) ?_ q h
    intro F H hb
    obtain ⟨f,hf,hv⟩ := hb
    -- Expose just the normalized attachment used in build.
    let G := F.val.val.graph
    let A (i : G.ConnectedComponent) := i.toSimpleGraph
    let a (i : G.ConnectedComponent) : i.supp := Classical.choice i.connected_toSimpleGraph.nonempty
    have hI : Cardinal.mk G.ConnectedComponent ≤ κ := (component_size G).trans F.val.val.cardVertsLe
    let idx : G.ConnectedComponent ↪ SparseConnector.Leaves T :=
      Classical.choice ((Cardinal.le_def _ _).mp (hI.trans_eq hLeaves.symm))
    let slot : G.ConnectedComponent ↪ Z := idx.trans (SparseConnector.leafEmbedding T)
    let L := SparseConnector.attach A C a slot
    have hSize : Cardinal.mk (SparseConnector.Attached (X := fun i : G.ConnectedComponent => ↑i.supp) (Z := Z)) = κ :=
      SparseConnector.attach_size hκ.aleph0_le hI
        (fun _ => (Cardinal.mk_subtype_le _).trans F.val.val.cardVertsLe)
        (SparseConnector.crown_size T hκ.aleph0_le hJ.le hLeaves)
    let e := GraphCode.normalIso L hSize.le
    let g : L →g H.graph := f.comp e.toEmbedding.toHom
    have hg : Function.Injective g := hf.comp e.injective
    have hvg : PreservesValency L H.graph g := fun x => (valency_iso e x).trans (hv (e x))
    have hCap (x) : valency L x < κ := SparseConnector.attach_cap A C a slot hκ.aleph0_le
      (fun i y => (Cardinal.mk_le_of_injective
        ((Embedding.induce i.supp : A i ↪g G).mapNeighborSet y).injective).trans_lt (F.val.property y.val))
      (SparseConnector.crown_strict_cap T hκ.aleph0_le hJ hT) x
    let K := H.graph.induce (strictSub (κ := κ) H.graph)
    let g' : L →g K := trimWeak g hvg hCap
    obtain ⟨hIn,hVal⟩ := trimWeak_exact g hg hvg hCap
    let idx' : G.ConnectedComponent ↪ κ.out :=
      Classical.choice ((Cardinal.le_def _ _).mp (hI.trans_eq (Cardinal.mk_out _).symm))
    have hConn := SparseConnector.attach_connected A C a slot
      (SparseConnector.crown_connected T) (fun i => i.connected_toSimpleGraph)
    have hFree := connector_attached_cycleFree A C a slot
      (fun i => induced_cycleFree F.property (Embedding.induce i.supp))
      (fun {_ _} => SparseConnector.crown_edge_bridge T)
    obtain ⟨w,hwV,hwD⟩ := attached_into_bank idx' hConn.preconnected hFree g' hIn hVal
    let d := GraphCode.normalIso (bankGraph κ K)
      (bankGraph_size K hκ.aleph0_le ((Cardinal.mk_subtype_le _).trans H.cardVertsLe))
    let o := componentIso G
    refine ⟨d.toEmbedding.comp (w.comp o.toEmbedding),
      fun x => (valency_iso o x).trans ((hwV (o x)).trans (valency_iso d _)),?_⟩
    exact fun x y => (preservesEDist_of_iso d _ _).trans
      ((hwD (o x) (o y)).trans (preservesEDist_of_iso o x y))

#print axioms uni_val_unroll_weak_tree_clause

end
end IU.Root.BlockIncidence.ForestHost
