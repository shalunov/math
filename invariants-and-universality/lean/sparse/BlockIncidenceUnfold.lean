module
public import BlockIncidenceMetric

@[expose] public section

namespace IU.Root.BlockIncidence.Unfold
open SimpleGraph
open SimpleGraph.Walk
open scoped Cardinal
universe z

variable {W : Type z}
/-- Nonbacktracking walks stored backwards, as an endpoint and the list
of preceding vertices. The empty history ends at the chosen root. -/
def Valid (H : SimpleGraph W) (root : W) : W → List W → Prop
  | x, [] => x = root
  | x, y :: ys => H.Adj x y ∧ ys.head? ≠ some x ∧ Valid H root y ys

structure History (H : SimpleGraph W) (root : W) where
  head : W
  tail : List W
  valid : Valid H root head tail

variable {H : SimpleGraph W} {root : W}
namespace History

theorem eq_of_data {a b : History H root} (hh : a.head = b.head) (ht : a.tail = b.tail) :
    a = b := by
  cases a
  cases b
  cases hh
  cases ht
  rfl

def bottom (H : SimpleGraph W) (root : W) : History H root := ⟨root,[],rfl⟩

def IsChild (p q : History H root) : Prop := q.tail = p.head :: p.tail

def graph (H : SimpleGraph W) (root : W) : SimpleGraph (History H root) where
  Adj p q := IsChild p q ∨ IsChild q p
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := by
    intro p h
    have hh : p.tail = p.head :: p.tail := h.elim id id
    have hn := congrArg List.length hh
    simp only [List.length_cons] at hn
    omega

theorem IsChild.rank {p q : History H root} (h : IsChild p q) :
    q.tail.length = p.tail.length+1 := by rw [h]; rfl

theorem IsChild.edge {p q : History H root} (h : IsChild p q) : H.Adj p.head q.head := by
  have hq := q.valid
  rw [h] at hq
  exact hq.1.symm

theorem IsChild.parent_unique {p a b : History H root} (ha : IsChild a p) (hb : IsChild b p) :
    a = b := by
  have hu : a.head :: a.tail = b.head :: b.tail := ha.symm.trans hb
  exact eq_of_data (List.cons.inj hu).1 (List.cons.inj hu).2

theorem IsChild.child_head_inj {p a b : History H root} (ha : IsChild p a) (hb : IsChild p b)
    (h : a.head = b.head) : a = b := eq_of_data h (ha.trans hb.symm)

theorem IsChild.no_return {p a b : History H root} (ha : IsChild p a) (hb : IsChild b p) :
    a.head ≠ b.head := by
  have hu := a.valid
  rw [ha] at hu
  have hn : p.tail.head? ≠ some a.head := hu.2.1
  rw [hb] at hn
  exact fun h => hn (congrArg some h.symm)

def projection (H : SimpleGraph W) (root : W) : graph H root →g H where
  toFun := History.head
  map_rel' := fun h => h.elim IsChild.edge (fun h => h.edge.symm)

theorem star_endpoint_injective (p : History H root) :
    Function.Injective (fun q : (graph H root).neighborSet p => q.val.head) := by
  intro a b h
  apply Subtype.ext
  rcases a.property with ha | ha <;> rcases b.property with hb | hb
  · exact ha.child_head_inj hb h
  · exact (ha.no_return hb h).elim
  · exact (hb.no_return ha h.symm).elim
  · exact ha.parent_unique hb

theorem star_endpoint_surjective (p : History H root) (x : H.neighborSet p.head) :
    ∃ q : (graph H root).neighborSet p, q.val.head = x.val := by
  classical
  by_cases h : p.tail.head? = some x.val
  · cases ht : p.tail with
    | nil => simp [ht] at h
    | cons y ys =>
      have hy : y = x.val := by simpa [ht] using h
      have hv : Valid H root y ys := by
        have hv := p.valid
        rw [ht] at hv
        exact hv.2.2
      let q : History H root := ⟨y,ys,hv⟩
      exact ⟨⟨q,Or.inr ht⟩,hy⟩
  · let q : History H root := ⟨x.val,p.head :: p.tail,⟨x.property.symm,h,p.valid⟩⟩
    exact ⟨⟨q,Or.inl rfl⟩,rfl⟩

/-- Every history has exactly one neighbor over each base neighbor:
the previous copy or its new extension. This is the actual host star. -/
noncomputable def starEquiv (p : History H root) :
    (graph H root).neighborSet p ≃ H.neighborSet p.head := by
  let f (q : (graph H root).neighborSet p) : H.neighborSet p.head :=
    ⟨q.val.head,(projection H root).map_adj q.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    exact star_endpoint_injective p (congrArg Subtype.val h)
  · intro x
    obtain ⟨q,hq⟩ := star_endpoint_surjective p x
    exact ⟨q,Subtype.ext hq⟩

theorem valency_eq (p : History H root) :
    valency (graph H root) p = valency H p.head := Cardinal.mk_congr (starEquiv p)

theorem exists_maxDepth {l : List (History H root)} (h : l ≠ []) :
    ∃ p ∈ l, ∀ q ∈ l, q.tail.length ≤ p.tail.length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases hl : l = []
    · subst l
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨p,hp,hMax⟩ := ih hl
      by_cases hA : a.tail.length ≤ p.tail.length
      · refine ⟨p,List.mem_cons_of_mem _ hp,fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hA
        · exact hMax q hq
      · refine ⟨a,List.mem_cons_self,fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact (hMax q hq).trans (le_of_not_ge hA)

theorem parent_of_adj_le {p q : History H root} (h : (graph H root).Adj p q)
    (hr : q.tail.length ≤ p.tail.length) : IsChild q p := by
  rcases h with h | h
  · have he := h.rank
    omega
  · exact h

/-- Nonbacktracking histories really are acyclic. At a maximal-depth
vertex of a proposed cycle the two cycle neighbors would both be its
unique parent. -/
theorem cycleFree (H : SimpleGraph W) (root : W) : CycleFree (graph H root) := by
  classical
  intro x p hp
  obtain ⟨m,hm,hMax⟩ := exists_maxDepth p.support_ne_nil
  let r := p.rotate m hm
  have hr : r.IsCycle := hp.rotate hm
  have hS : r.snd ∈ p.support := (mem_support_rotate_iff p m hm).mp
    (r.getVert_mem_support 1)
  have hP : r.penultimate ∈ p.support := (mem_support_rotate_iff p m hm).mp
    (r.getVert_mem_support (r.length-1))
  have hs := parent_of_adj_le (r.adj_snd hr.not_nil) (hMax _ hS)
  have ht := parent_of_adj_le (r.adj_penultimate hr.not_nil).symm (hMax _ hP)
  exact hr.snd_ne_penultimate (hs.parent_unique ht)

theorem mk_le {κ : Cardinal.{z}} (hκ : ℵ₀ ≤ κ) (hW : Cardinal.mk W ≤ κ) :
    Cardinal.mk (History H root) ≤ κ := by
  have he : Cardinal.mk (History H root) ≤ Cardinal.mk (W × List W) :=
    Cardinal.mk_le_of_injective (f := fun p : History H root => (p.head,p.tail))
      (fun _ _ h => eq_of_data (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hl : Cardinal.mk (List W) ≤ κ := by
    let _ : Nonempty W := ⟨root⟩
    rw [Cardinal.mk_list_eq_max]
    exact max_le hκ hW
  exact he.trans (by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hW hl).trans_eq (Cardinal.mul_eq_self hκ))

end History

#print axioms History.starEquiv
#print axioms History.cycleFree
#print axioms History.mk_le
end IU.Root.BlockIncidence.Unfold

namespace IU.Root.BlockIncidence.Unfold
open SimpleGraph
open SimpleGraph.Walk
universe l
variable {V W : Type l} {G : SimpleGraph V} {H : SimpleGraph W}

theorem valid_of_path {x r : W} (p : H.Walk x r) (hp : p.IsPath) :
    Valid H r x p.support.tail := by
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    have hRest := (cons_isPath_iff h p).mp hp
    have hInd := ih hRest.1
    cases p with
    | nil => exact ⟨h,by simp,hInd⟩
    | @cons _ v _ h' q =>
      change H.Adj x y ∧ q.support.head? ≠ some x ∧ Valid H z y q.support
      refine ⟨h,?_,hInd⟩
      intro hh
      apply hRest.2
      have hMem : x ∈ q.support := List.mem_of_mem_head? hh
      exact List.mem_cons.mpr (Or.inr hMem)

def History.ofPath {x r : W} (p : H.Walk x r) (hp : p.IsPath) : History H r :=
  ⟨x,p.support.tail,valid_of_path p hp⟩

theorem cycleFree_snd_of_adj {r x y : V} (hG : CycleFree G) {p : G.Walk x r}
    (hp : p.IsPath) (h : G.Adj x y) (hy : y ∈ p.support) : y = p.snd := by
  classical
  have hE := hG.unique_walk_path (p.takeUntil y hy) h.toWalk (hp.takeUntil hy) (.of_adj h)
  exact (congrArg Walk.snd hE).symm.trans (snd_takeUntil h.ne.symm p hy)

noncomputable def choosePath (hG : G.Preconnected) (x r : V) : G.Path x r := by
  classical
  exact Classical.choice ((hG x r).elim fun p => ⟨p.toPath⟩)

noncomputable def liftPoint (hG : G.Preconnected) (f : G →g H) (hf : Function.Injective f)
    (r x : V) : History H (f r) :=
  History.ofPath ((choosePath hG x r).val.map f) ((choosePath hG x r).property.map hf)

theorem liftPoint_head (hG : G.Preconnected) (f : G →g H) (hf : Function.Injective f) (r x : V) :
    (liftPoint hG f hf r x).head = f x := rfl

theorem liftPoint_injective (hG : G.Preconnected) (f : G →g H) (hf : Function.Injective f) (r : V) :
    Function.Injective (liftPoint hG f hf r) :=
  fun _ _ h => hf (congrArg History.head h)

theorem liftPoint_edge (hG : G.Preconnected) (hAcyc : CycleFree G)
    (f : G →g H) (hf : Function.Injective f) (r : V) {x y : V} (h : G.Adj x y) :
    (History.graph H (f r)).Adj (liftPoint hG f hf r x) (liftPoint hG f hf r y) := by
  classical
  let p := choosePath hG x r
  let q := choosePath hG y r
  have move_to_child (he : q.val = Walk.cons h.symm p.val) :
      History.IsChild (liftPoint hG f hf r x) (liftPoint hG f hf r y) := by
    change (q.val.map f).support.tail = f x :: (p.val.map f).support.tail
    rw [he]
    change (p.val.map f).support = _
    exact ((p.val.map f).head_support ▸ List.cons_head_tail (p.val.map f).support_ne_nil).symm
  have move_to_parent (he : p.val = Walk.cons h q.val) :
      History.IsChild (liftPoint hG f hf r y) (liftPoint hG f hf r x) := by
    change (p.val.map f).support.tail = f y :: (q.val.map f).support.tail
    rw [he]
    change (q.val.map f).support = _
    exact ((q.val.map f).head_support ▸ List.cons_head_tail (q.val.map f).support_ne_nil).symm
  by_cases hy : y ∈ p.val.support
  · have hs := cycleFree_snd_of_adj hAcyc p.property h hy
    have hne : ¬ p.val.Nil := by
      intro hNil
      have hSupp := (nil_iff_support_eq).mp hNil
      have he : y = x := by simpa [hSupp] using hy
      exact h.ne he.symm
    have ht : p.val.tail.IsPath := p.property.tail
    have e : p.val = Walk.cons h q.val := by
      have tq : p.val.tail.copy hs.symm rfl = q.val :=
        hAcyc.unique_walk_path _ _ (by simpa using ht) q.property
      have p0 := p.val.cons_tail_eq hne
      cases hs
      change p.val.tail = q.val at tq
      rw [← tq]
      exact p0.symm
    exact Or.inr (move_to_parent e)
  · exact Or.inl (move_to_child
      (hAcyc.unique_walk_path _ _ q.property (p.property.cons hy (h := h.symm))))

noncomputable def liftHom (hG : G.Preconnected) (hAcyc : CycleFree G)
    (f : G →g H) (hf : Function.Injective f) (r : V) : G →g History.graph H (f r) where
  toFun := liftPoint hG f hf r
  map_rel' := fun h => liftPoint_edge hG hAcyc f hf r h

#print axioms liftHom
end IU.Root.BlockIncidence.Unfold

namespace IU.Root.BlockIncidence

open SimpleGraph
open scoped Cardinal
universe r

variable {V B W I : Type r}
namespace System

/-- The actual local degree contributions, one entry per incident edge
and per piece in which it occurs. -/
abbrev DegreePacket (S : System V B) (x : V) :=
  Σ b : B, (S.piece b).neighborSet x

theorem valency_le_degreePacket (S : System V B) (x : V) :
    valency S.graph x ≤ Cardinal.mk (S.DegreePacket x) := by
  classical
  let slot (y : S.graph.neighborSet x) := (SimpleGraph.iSup_adj.mp y.property).choose
  let f (y : S.graph.neighborSet x) : S.DegreePacket x :=
    ⟨slot y,⟨y.val,(SimpleGraph.iSup_adj.mp y.property).choose_spec⟩⟩
  exact Cardinal.mk_le_of_injective (f := f) (fun _ _ h =>
    Subtype.ext (congrArg (fun p : S.DegreePacket x => p.2.val) h))

end System

namespace Unfold
open History
noncomputable section
variable (T : System W I) (root : W)
abbrev IncHistory := History T.incidence (.inl root)

def PointCopy : Type r := {p : IncHistory T root // ∃ x : W, p.head = .inl x}
def PieceCopy : Type r := {p : IncHistory T root // ∃ b : I, p.head = .inr b}

def pointOrigin (p : PointCopy T root) : W := p.property.choose
def pieceOrigin (p : PieceCopy T root) : I := p.property.choose

theorem pointOrigin_spec (p : PointCopy T root) : p.val.head = .inl (pointOrigin T root p) :=
  p.property.choose_spec
theorem pieceOrigin_spec (p : PieceCopy T root) : p.val.head = .inr (pieceOrigin T root p) :=
  p.property.choose_spec

/-- A copied block uses all its incident point histories, including the
parent, and the exact original adjacency between their endpoint points. -/
def copiedSystem : System (PointCopy T root) (PieceCopy T root) where
  members b := {x | (History.graph T.incidence (.inl root)).Adj x.val b.val}
  piece b := {
    Adj x y := ((History.graph T.incidence (.inl root)).Adj x.val b.val) ∧
      ((History.graph T.incidence (.inl root)).Adj y.val b.val) ∧
      (T.piece (pieceOrigin T root b)).Adj (pointOrigin T root x) (pointOrigin T root y)
    symm.symm := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
    loopless.irrefl := fun _ h => h.2.2.ne rfl }
  supported := fun h => ⟨h.1,h.2.1⟩

def toHistoryHom :
    (copiedSystem T root).incidence →g History.graph T.incidence (.inl root) where
  toFun
    | .inl p => p.val
    | .inr b => b.val
  map_rel' := by
    rintro (x|b) (y|c) h
    · exact h.elim
    · exact h
    · change (History.graph T.incidence (.inl root)).Adj y.val b.val at h
      exact h.symm
    · exact h.elim

theorem toHistoryHom_injective : Function.Injective (toHistoryHom T root) := by
  rintro (x|b) (y|c) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have H := (pointOrigin_spec T root x).symm.trans (congrArg History.head h)
    have hh := H.trans (pieceOrigin_spec T root c)
    cases hh
  · have H := (pieceOrigin_spec T root b).symm.trans (congrArg History.head h)
    have hh := H.trans (pointOrigin_spec T root y)
    cases hh
  · exact congrArg Sum.inr (Subtype.ext h)

theorem copiedSystem_cycleFree : CycleFree (copiedSystem T root).incidence :=
  fun _ p hp => History.cycleFree T.incidence (.inl root) (p.map (toHistoryHom T root))
    (hp.map (toHistoryHom_injective T root))

/-- Map individual actual degree contributions, not the labels on copies.
Two same-base tag slots over a point coincide by the checked local star
bijection at that point, and then the next point is unique at that slot. -/
def copiedDegreePacket (x : PointCopy T root) :
    (copiedSystem T root).DegreePacket x ↪ T.DegreePacket (pointOrigin T root x) where
  toFun q := ⟨pieceOrigin T root q.1,⟨pointOrigin T root q.2.val,q.2.property.2.2⟩⟩
  inj' := by
    rintro ⟨a,y⟩ ⟨b,z⟩ h
    have hTag : pieceOrigin T root a = pieceOrigin T root b := congrArg Sigma.fst h
    have hA : a = b := by
      apply Subtype.ext
      exact congrArg (fun w : (History.graph T.incidence (.inl root)).neighborSet x.val => w.val)
        (History.star_endpoint_injective x.val
        (a₁ := ⟨a.val,y.property.1⟩) (a₂ := ⟨b.val,z.property.1⟩)
        ((pieceOrigin_spec T root a).trans ((congrArg Sum.inr hTag).trans
          (pieceOrigin_spec T root b).symm)))
    subst b
    have hPoint : pointOrigin T root y.val = pointOrigin T root z.val :=
      congrArg (fun p : T.DegreePacket (pointOrigin T root x) => p.2.val) h
    have hy : y.val = z.val := by
      apply Subtype.ext
      exact congrArg (fun w : (History.graph T.incidence (.inl root)).neighborSet a.val => w.val)
        (History.star_endpoint_injective a.val
        (a₁ := ⟨y.val.val,(y.property.2.1).symm⟩)
        (a₂ := ⟨z.val.val,(z.property.2.1).symm⟩)
        ((pointOrigin_spec T root y.val).trans ((congrArg Sum.inl hPoint).trans
          (pointOrigin_spec T root z.val).symm)))
    have he : y = z := Subtype.ext hy
    cases he
    rfl

theorem copiedSystem_valency_le (x : PointCopy T root) :
    valency (copiedSystem T root).graph x ≤ Cardinal.mk (T.DegreePacket (pointOrigin T root x)) :=
  ((copiedSystem T root).valency_le_degreePacket x).trans
    (Cardinal.mk_le_of_injective (copiedDegreePacket T root x).injective)

theorem copiedPoint_size {κ : Cardinal.{r}} (hκ : ℵ₀ ≤ κ)
    (hW : Cardinal.mk W ≤ κ) (hI : Cardinal.mk I ≤ κ) :
    Cardinal.mk (PointCopy T root) ≤ κ := by
  have hS : Cardinal.mk (W ⊕ I) ≤ κ := by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add hW hI).trans_eq (Cardinal.add_eq_self hκ)
  exact (Cardinal.mk_subtype_le _).trans (History.mk_le hκ hS)

section LiftMap
variable {S : System V B} (e : S.Map T)
variable (hSConn : S.incidence.Preconnected) (hSFree : CycleFree S.incidence) (start : V)

def liftAll :
    S.incidence →g History.graph T.incidence (.inl (e.point start)) :=
  liftHom hSConn hSFree e.incidenceHom e.incidenceHom_injective (.inl start)

def liftPointCopy (x : V) : PointCopy T (e.point start) :=
  ⟨liftAll T e hSConn hSFree start (.inl x),⟨e.point x,rfl⟩⟩

theorem liftPointCopy_origin (x : V) :
    pointOrigin T (e.point start) (liftPointCopy T e hSConn hSFree start x) = e.point x := by
  have h := pointOrigin_spec T (e.point start) (liftPointCopy T e hSConn hSFree start x)
  exact (Sum.inl.inj h).symm

def liftPieceCopy (b : B) : PieceCopy T (e.point start) :=
  ⟨liftAll T e hSConn hSFree start (.inr b),⟨e.tag b,rfl⟩⟩

theorem liftPieceCopy_origin (b : B) :
    pieceOrigin T (e.point start) (liftPieceCopy T e hSConn hSFree start b) = e.tag b := by
  have h := pieceOrigin_spec T (e.point start) (liftPieceCopy T e hSConn hSFree start b)
  exact (Sum.inr.inj h).symm

def liftSystemMap : S.Map (copiedSystem T (e.point start)) where
  point := ⟨liftPointCopy T e hSConn hSFree start,fun _ _ h =>
    Sum.inl.inj (liftPoint_injective hSConn e.incidenceHom e.incidenceHom_injective
      (.inl start) (congrArg Subtype.val h))⟩
  tag := ⟨liftPieceCopy T e hSConn hSFree start,fun _ _ h =>
    Sum.inr.inj (liftPoint_injective hSConn e.incidenceHom e.incidenceHom_injective
      (.inl start) (congrArg Subtype.val h))⟩
  mapMem := fun h => (liftAll T e hSConn hSFree start).map_adj (S.pointPiece h)
  mapEdge := by
    intro b x y h
    obtain ⟨hx,hy⟩ := S.supported h
    refine ⟨(liftAll T e hSConn hSFree start).map_adj (S.pointPiece hx),
      (liftAll T e hSConn hSFree start).map_adj (S.pointPiece hy),?_⟩
    change (T.piece (pieceOrigin T _ (liftPieceCopy T e hSConn hSFree start b))).Adj
      (pointOrigin T _ (liftPointCopy T e hSConn hSFree start x))
      (pointOrigin T _ (liftPointCopy T e hSConn hSFree start y))
    rw [liftPointCopy_origin,liftPointCopy_origin,liftPieceCopy_origin]
    exact e.mapEdge h
  reflectEdge := by
    intro b x y hx hy h
    apply e.reflectEdge hx hy
    have hh := h.2.2
    change (T.piece (pieceOrigin T _ (liftPieceCopy T e hSConn hSFree start b))).Adj
      (pointOrigin T _ (liftPointCopy T e hSConn hSFree start x))
      (pointOrigin T _ (liftPointCopy T e hSConn hSFree start y)) at hh
    rw [liftPointCopy_origin,liftPointCopy_origin,liftPieceCopy_origin] at hh
    exact hh

include hSConn hSFree in
/-- The actual separating-blocks step of the sparse metric upper proof.
No hypothesis is placed on a host metric. The only budgets are actual
degree-packet sizes and the original guest's actual valencies. -/
theorem lifted_block_embedding
    (hGraph : S.graph.Preconnected) (hTwo : DiameterTwo S)
    (hPacket : ∀ x, Cardinal.mk (T.DegreePacket (e.point x)) ≤ valency S.graph x) :
    ∃ f : S.graph ↪g (copiedSystem T (e.point start)).graph,
      PreservesEDist S.graph (copiedSystem T (e.point start)).graph f ∧
      PreservesValency S.graph (copiedSystem T (e.point start)).graph f := by
  let g := liftSystemMap T e hSConn hSFree start
  let ff := g.toIsometricEmbedding hGraph (copiedSystem_cycleFree T (e.point start)) hTwo
  refine ⟨ff,g.preservesEDist hGraph (copiedSystem_cycleFree T (e.point start)) hTwo,fun x => ?_⟩
  apply le_antisymm
  · let k (y : S.graph.neighborSet x) :
        (copiedSystem T (e.point start)).graph.neighborSet (ff x) :=
      ⟨ff y.val,ff.toHom.map_adj y.property⟩
    exact Cardinal.mk_le_of_injective (f := k) (fun _ _ h =>
      Subtype.ext (ff.injective (congrArg Subtype.val h)))
  · exact (copiedSystem_valency_le T (e.point start) (ff x)).trans
      (by rw [show pointOrigin T (e.point start) (ff x) = e.point x from
        liftPointCopy_origin T e hSConn hSFree start x]; exact hPacket x)

end LiftMap

#print axioms copiedSystem_cycleFree
#print axioms copiedSystem_valency_le
#print axioms lifted_block_embedding

/-- The printed host pools all possible starting points, without multiplying
the number of hosts in a covering family. -/
def allStartGraph (T : System W I) :
    SimpleGraph (Σ root : W, PointCopy T root) :=
  sigmaGraph (fun root => (copiedSystem T root).graph)

theorem allStart_size (T : System W I) {κ : Cardinal.{r}} (hκ : ℵ₀ ≤ κ)
    (hW : Cardinal.mk W ≤ κ) (hI : Cardinal.mk I ≤ κ) :
    Cardinal.mk (Σ root : W, PointCopy T root) ≤ κ := by
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : W => κ) := Cardinal.sum_le_sum _ _ fun root =>
      copiedPoint_size T root hκ hW hI
    _ = Cardinal.mk W * κ := Cardinal.sum_const' _ _
    _ ≤ κ*κ := mul_le_mul' hW le_rfl
    _ = κ := Cardinal.mul_eq_self hκ

theorem allStart_valency_le (T : System W I) (x : Σ root : W, PointCopy T root) :
    valency (allStartGraph T) x ≤ Cardinal.mk (T.DegreePacket (pointOrigin T x.1 x.2)) := by
  obtain ⟨r,x⟩ := x
  exact (sigmaGraphIn_valency (fun root => (copiedSystem T root).graph) r x).symm.le.trans
    (copiedSystem_valency_le T r x)

theorem allStart_strict_cap (T : System W I) (κ : Cardinal.{r})
    (hP : ∀ x, Cardinal.mk (T.DegreePacket x) < κ)
    (x : Σ root : W, PointCopy T root) : valency (allStartGraph T) x < κ :=
  (allStart_valency_le T x).trans_lt (hP (pointOrigin T x.1 x.2))

theorem allStart_embedding (T : System W I) {S : System V B} (e : S.Map T)
    (hSConn : S.incidence.Preconnected) (hSFree : CycleFree S.incidence) (start : V)
    (hGraph : S.graph.Preconnected) (hTwo : DiameterTwo S)
    (hPacket : ∀ x, Cardinal.mk (T.DegreePacket (e.point x)) ≤ valency S.graph x) :
    ∃ f : S.graph ↪g allStartGraph T, PreservesEDist S.graph (allStartGraph T) f ∧
      PreservesValency S.graph (allStartGraph T) f := by
  obtain ⟨f,hd,hv⟩ := lifted_block_embedding T e hSConn hSFree start hGraph hTwo hPacket
  let g := sigmaGraphIn (fun root => (copiedSystem T root).graph) (e.point start)
  exact ⟨g.comp f,fun x y =>
    (sigmaGraphIn_isometry _ (e.point start) (f x) (f y)).trans (hd x y),
    fun x => (hv x).trans (sigmaGraphIn_valency (fun root => (copiedSystem T root).graph) (e.point start) (f x))⟩

#print axioms allStart_size
#print axioms allStart_strict_cap
#print axioms allStart_embedding

end
end Unfold
end IU.Root.BlockIncidence
