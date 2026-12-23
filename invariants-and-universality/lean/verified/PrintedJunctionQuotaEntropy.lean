module
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sort

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Instances.ENNReal.Lemmas

public import JaffeInvariantEntropyFinal
public import JaffeInvariantEntropy
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import all EntropyEnvelope
import all JaffeInvariantEntropy

public section

open Set Function
open scoped Classical
namespace InvariantsUniversality.Transport.JunctionGeometry

variable {I : Type*} {G : SimpleGraph I}

theorem induced_connected_tree_path_stays
    (hG : G.IsAcyclic) {A : Set I} (hc : (G.induce A).Preconnected)
    {x y : I} (hx : x∈A) (hy : y∈A) (w : G.Walk x y) (hw : w.IsPath) :
    ∀ a∈w.support, a∈A := by
  let x' : A := ⟨x,hx⟩
  let y' : A := ⟨y,hy⟩
  obtain ⟨p,hp,_⟩ := (hc x' y').exists_path_of_dist
  let f := SimpleGraph.Embedding.induce (G := G) A
  have hpath : (p.map f.toHom).IsPath := hp.map f.injective
  have eq : p.map f.toHom=w :=
    congrArg Subtype.val ((hG.subsingleton_path x y).elim ⟨_,hpath⟩ ⟨w,hw⟩)
  intro a ha
  have hEq : (p.map f.toHom).support=w.support :=
    congrArg (fun q : G.Walk x y => q.support) eq
  have hmem : a ∈ p.support.map f.toHom := by
    rw [← SimpleGraph.Walk.support_map,hEq]
    exact ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hmem
  exact b.property

/-- In a tree the closer neighbor of a vertex, relative to a fixed root,
is unique. Both proposed edges give the same shortest path's last edge. -/
theorem unique_tree_closer_neighbor (hG : G.IsTree) (root v : I) {a b : I}
    (ha : G.Adj a v) (hb : G.Adj b v)
    (hda : G.dist root a+1=G.dist root v) (hdb : G.dist root b+1=G.dist root v) :
    a=b := by
  obtain ⟨p,hp⟩ := hG.connected.exists_walk_length_eq_dist root a
  obtain ⟨q,hq⟩ := hG.connected.exists_walk_length_eq_dist root b
  have hp' : (p.concat ha).length=G.dist root v := by rw [SimpleGraph.Walk.length_concat,hp,hda]
  have hq' : (q.concat hb).length=G.dist root v := by rw [SimpleGraph.Walk.length_concat,hq,hdb]
  have hEq : p.concat ha=q.concat hb :=
    congrArg Subtype.val ((hG.isAcyclic.subsingleton_path root v).elim
      ⟨_,(p.concat ha).isPath_of_length_eq_dist hp'⟩ ⟨_,(q.concat hb).isPath_of_length_eq_dist hq'⟩)
  simpa using congrArg SimpleGraph.Walk.penultimate hEq

theorem existence_tree_closer_neighbor (hG : G.IsTree) {root v : I} (hr : root ≠ v) :
    ∃ a, G.Adj a v ∧ G.dist root a+1=G.dist root v := by
  obtain ⟨p,hp⟩ := hG.connected.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hr rfl).elim
  | @cons _ a _ ha p =>
    refine ⟨a,ha.symm,?_⟩
    have hL : G.dist v root=p.length+1 := hp.symm
    have hD : G.dist a root≤p.length := G.dist_le p
    rw [G.dist_comm (u := root) (v := a),G.dist_comm (u := root) (v := v)]
    obtain h | h := hG.dist_eq_dist_add_one_of_adj root ha
    · rw [G.dist_comm (u := root) (v := a),G.dist_comm (u := root) (v := v)] at h
      omega
    · rw [G.dist_comm (u := root) (v := a),G.dist_comm (u := root) (v := v)] at h
      omega

#print axioms induced_connected_tree_path_stays
#print axioms unique_tree_closer_neighbor
#print axioms existence_tree_closer_neighbor

/-- A simple path that initially travels away from a root keeps doing
so: a first decrease would revisit the unique closer neighbor. -/
theorem tree_path_strict_away (hG : G.IsTree) (root : I) {v w : I} (q : G.Walk v w)
    (hq : q.IsPath) (h₀ : G.dist root q.snd=G.dist root v+1) :
    ∀ i≤q.length, G.dist root (q.getVert i)=G.dist root v+i := by
  have hD : ∀ i, i<q.length →
      G.dist root (q.getVert (i+1))=G.dist root (q.getVert i)+1 := by
    intro i
    induction i with
    | zero =>
      intro h
      rw [q.getVert_zero]
      exact h₀
    | succ i ih =>
      intro h
      have hi : i<q.length := by omega
      have ha := q.adj_getVert_succ hi
      have hb := q.adj_getVert_succ h
      have hd := ih hi
      obtain e | e := hG.dist_eq_dist_add_one_of_adj root hb
      · exfalso
        have eq := unique_tree_closer_neighbor hG root (q.getVert (i+1)) ha hb.symm hd.symm e.symm
        have eq' : i=i+1+1 := hq.getVert_injOn (by simp only [mem_ofPred_eq]; omega)
          (by simp only [mem_ofPred_eq]; omega) eq
        omega
      · exact e
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hlt : i<q.length := by omega
    have e := hD i hlt
    change G.dist root (q.getVert (i+1))=G.dist root v+(i+1)
    rw [e,ih hlt.le,Nat.add_assoc]

/-- Running intersection gives the *literal separator* for every
distance-ordered parent-first assembly, with arbitrary ties. -/
theorem tree_runningIntersection_earlier_overlap
    {V : Type*} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (root child par : I) (hAdj : G.Adj par child)
    (hPar : G.dist root par+1=G.dist root child)
    {H : Set I} (hNot : child∉H) (hOrd : ∀ z∈H, G.dist root z≤G.dist root child) :
    (⋃ v∈H,C v) ∩ C child ⊆ C par := by
  rintro d ⟨hd₁,hd₂⟩
  obtain ⟨j,hj'⟩ := mem_iUnion.mp hd₁
  obtain ⟨hj,hd₃⟩ := mem_iUnion.mp hj'
  have hne : child≠j := fun eq => hNot (eq.symm ▸ hj)
  obtain ⟨p,hp,_⟩ := (hG.connected child j).exists_path_of_dist
  have hAdjP : G.Adj child p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)
  have he : p.snd=par := by
    obtain h | h := hG.dist_eq_dist_add_one_of_adj root hAdjP
    · exact unique_tree_closer_neighbor hG root child hAdjP.symm hAdj h.symm hPar
    · have hh := tree_path_strict_away hG root p hp h p.length le_rfl
      rw [p.getVert_length] at hh
      have hpos : 0<p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
        (SimpleGraph.Walk.not_nil_of_ne hne)
      have hD := hOrd j hj
      omega
  have hstay := induced_connected_tree_path_stays hG.isAcyclic (hRI d)
    (x := child) (y := j) (show d∈C child from hd₂) (show d∈C j from hd₃) p hp
  rw [← he]
  exact hstay p.snd (p.getVert_mem_support 1)

#print axioms tree_runningIntersection_earlier_overlap

/-- Enumerating the vertices by root distance and a finite tie-break
gives the complete actual parent-first separator condition. -/
theorem finite_tree_parent_first_order
    {V : Type*} [Fintype I] (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected) (root : I) :
    ∃ hN : 0<Fintype.card I, ∃ e : Fin (Fintype.card I)≃I,
      e ⟨0,hN⟩=root ∧ ∀ j : Fin (Fintype.card I), j≠⟨0,hN⟩ →
        ∃ i : Fin (Fintype.card I), i<j ∧ G.Adj (e i) (e j) ∧
          ((⋃ k : Fin (Fintype.card I), ⋃ (_ : k<j), C (e k)) ∩ C (e j)) ⊆ C (e i) := by
  classical
  let N := Fintype.card I
  have hN : 0<N := Fintype.card_pos_iff.2 ⟨root⟩
  let id : I≃Fin N := Fintype.equivFin I
  let code (v : I) := G.dist root v*N+(id v).val
  have cLT {a b : I} (h : G.dist root a<G.dist root b) : code a<code b := by
    calc
      code a < G.dist root a*N+N := Nat.add_lt_add_left (id a).isLt _
      _ = (G.dist root a+1)*N := by rw [Nat.add_mul,one_mul]
      _ ≤ G.dist root b*N := Nat.mul_le_mul_right N h
      _ ≤ code b := Nat.le_add_right _ _
  have cMono {a b : I} (h : code a≤code b) : G.dist root a≤G.dist root b :=
    le_of_not_gt (fun hn => (not_lt_of_ge h) (cLT hn))
  have cInj : Injective code := by
    intro a b eq
    have ed : G.dist root a=G.dist root b := le_antisymm (cMono eq.le) (cMono eq.ge)
    apply id.injective
    apply Fin.ext
    change G.dist root a*N+(id a).val=G.dist root b*N+(id b).val at eq
    rwa [ed,Nat.add_left_cancel_iff] at eq
  let _ : LinearOrder I := LinearOrder.lift' code cInj
  let e₀ : Fin N≃o I := Fintype.orderIsoFinOfCardEq I rfl
  let e := e₀.toEquiv
  have em {i j : Fin N} (h : i≤j) : code (e i)≤code (e j) := e₀.monotone h
  have eFirst : e ⟨0,hN⟩=root := by
    have hh : G.dist root (e ⟨0,hN⟩)≤G.dist root root := by
      have h := em (show (⟨0,hN⟩ : Fin N)≤e.symm root from Nat.zero_le _)
      rw [e.apply_symm_apply] at h
      exact cMono h
    rw [SimpleGraph.dist_self] at hh
    have hZ := Nat.eq_zero_of_le_zero hh
    exact ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hZ).resolve_right
      (fun hx => hx (hG.connected root _))).symm
  refine ⟨hN,e,eFirst,fun j hj => ?_⟩
  have hne : root≠e j := by
    rw [← eFirst]
    exact fun h => hj (e.injective h.symm)
  obtain ⟨par,hAdj,hDist⟩ := existence_tree_closer_neighbor hG hne
  let i := e.symm par
  have ei : e i=par := e.apply_symm_apply par
  have hij : i<j := by
    apply e₀.lt_iff_lt.mp
    change code (e i)<code (e j)
    rw [ei]
    exact cLT (by omega)
  refine ⟨i,hij,ei ▸ hAdj,?_⟩
  let A : Set I := {v | e.symm v<j}
  have hNot : e j∉A := by simp [A]
  have hOrd : ∀ v∈A, G.dist root v≤G.dist root (e j) := by
    intro v hv
    have hh := em (show e.symm v≤j from hv.le)
    rw [e.apply_symm_apply] at hh
    exact cMono hh
  rw [ei]
  apply (show (⋃ k : Fin N, ⋃ (_ : k<j), C (e k)) ∩ C (e j) ⊆
    (⋃ v∈A, C v) ∩ C (e j) from ?_).trans
      (tree_runningIntersection_earlier_overlap hG C hRI root (e j) par hAdj hDist hNot hOrd)
  rintro d ⟨hd,he⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hd
  obtain ⟨hk',hk''⟩ := mem_iUnion.mp hk
  exact ⟨mem_iUnion.2 ⟨e k,mem_iUnion.2 ⟨by simpa [A] using hk',hk''⟩⟩,he⟩

#print axioms finite_tree_parent_first_order

/-- The side of an oriented cut containing its final vertex. -/
def junctionCutSide (G : SimpleGraph I) (u v : I) : Set I :=
  {x | (G.deleteEdges {s(u,v)}).Reachable v x}

theorem junctionCutSide_contains_final (u v : I) : v∈junctionCutSide G u v :=
  SimpleGraph.Reachable.rfl

theorem junctionCutSide_excludes_initial (hG : G.IsTree) {u v : I} (h : G.Adj u v) :
    u∉junctionCutSide G u v := by
  intro hu
  exact (SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic h)) hu.symm

theorem junctionCutSide_complement (hG : G.IsTree) {u v : I} (h : G.Adj u v) :
    (junctionCutSide G u v)ᶜ=junctionCutSide G v u := by
  let G' := G.deleteEdges {s(u,v)}
  have hex {x y : I} (p : G.Walk x y) (hy : G'.Reachable v y ∨ G'.Reachable u y) :
      G'.Reachable v x ∨ G'.Reachable u x := by
    induction p with
    | nil => exact hy
    | @cons x y _ hxy p ih =>
      by_cases he : s(x,y)=s(u,v)
      · have hx : x = u ∨ x = v := Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_left x y)
        rcases hx with rfl | rfl
        · exact Or.inr SimpleGraph.Reachable.rfl
        · exact Or.inl SimpleGraph.Reachable.rfl
      · have ha : G'.Adj y x := ((SimpleGraph.deleteEdges_adj).2 ⟨hxy,by simpa using he⟩).symm
        exact (ih hy).imp (fun hh => hh.trans ha.reachable) (fun hh => hh.trans ha.reachable)
  ext x
  change ¬G'.Reachable v x ↔ (G.deleteEdges {s(v,u)}).Reachable u x
  rw [Sym2.eq_swap (a := v) (b := u)]
  constructor
  · intro h
    exact (hex (hG.connected x v).some (Or.inl SimpleGraph.Reachable.rfl)).resolve_left h
  · intro h hx
    exact junctionCutSide_excludes_initial hG ‹G.Adj u v› (hx.trans h.symm)

theorem junctionCutSide_cross_edge (hG : G.IsTree) {u v x y : I}
    (h : G.Adj u v) (ha : G.Adj x y) (hx : x∈junctionCutSide G u v) (hy : y∉junctionCutSide G u v) :
    x=v ∧ y=u := by
  have he : s(x,y)=s(u,v) := by
    by_contra hne
    have h' : (G.deleteEdges {s(u,v)}).Adj x y :=
      SimpleGraph.deleteEdges_adj.mpr ⟨ha,by simpa using hne⟩
    exact hy (hx.trans h'.reachable)
  have hm : x=u ∨ x=v := Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_left x y)
  have hn : y=u ∨ y=v := Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_right x y)
  exact ⟨hm.resolve_left (fun hxy => junctionCutSide_excludes_initial hG h (hxy ▸ hx)),
    hn.resolve_right (fun hxy => hy (by rw [hxy]; exact junctionCutSide_contains_final u v))⟩

theorem junctionCutSide_connected (u v : I) : (G.induce (junctionCutSide G u v)).Connected := by
  let G' := G.deleteEdges {s(u,v)}
  let A := junctionCutSide G u v
  have : Nonempty A := ⟨⟨v,junctionCutSide_contains_final u v⟩⟩
  refine ⟨?_⟩
  intro x y
  have hx : G'.Reachable v x.val := x.property
  have hy : G'.Reachable v y.val := y.property
  let w := (hx.symm.trans hy).some
  have hs (z : I) (hz : z∈w.support) : z∈A := by
    exact hx.trans ((w.takeUntil z hz).reachable)
  let p := w.induce A hs
  have hle : G'.induce A ≤ G.induce A := fun _ _ h => (SimpleGraph.deleteEdges_adj.mp h).1
  exact (p.mapLe hle).reachable

/-- The two component coordinate unions of an actual edge cut overlap
in exactly the edge separator. -/
theorem junctionCutSide_coordinate_overlap {V : Type*} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    {u v : I} (h : G.Adj u v) :
    (⋃ x∈junctionCutSide G u v, C x) ∩ (⋃ x∈(junctionCutSide G u v)ᶜ, C x)=C u∩C v := by
  ext d
  constructor
  · intro hd
    obtain ⟨x,hx⟩ := mem_iUnion.mp hd.1
    obtain ⟨hx,hdx⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp hd.2
    obtain ⟨hy,hdy⟩ := mem_iUnion.mp hy
    obtain ⟨p,hp,_⟩ := (hG.connected x y).exists_path_of_dist
    have hn : ¬ (G.deleteEdges {s(u,v)}).Reachable x y := fun hh => hy (hx.trans hh)
    have he := p.mem_edges_of_not_reachable_deleteEdges hn
    have hstay := induced_connected_tree_path_stays hG.isAcyclic (hRI d) hdx hdy p hp
    exact ⟨hstay u (p.fst_mem_support_of_mem_edges he),hstay v (p.snd_mem_support_of_mem_edges he)⟩
  · intro hd
    exact ⟨mem_iUnion.2 ⟨v,mem_iUnion.2 ⟨junctionCutSide_contains_final u v,hd.2⟩⟩,
      mem_iUnion.2 ⟨u,mem_iUnion.2 ⟨junctionCutSide_excludes_initial hG h,hd.1⟩⟩⟩

#print axioms junctionCutSide_complement
#print axioms junctionCutSide_connected
#print axioms junctionCutSide_coordinate_overlap

/-- The closest vertex of a connected subtree is the first point of
that subtree on every path from the ambient root. -/
theorem tree_subtree_closest_on_root_path (hG : G.IsTree) (root : I) {A : Set I}
    (hc : (G.induce A).Preconnected) {a x : I} (ha : a∈A) (hx : x∈A)
    (hmin : ∀ v∈A, G.dist root a≤G.dist root v)
    (p : G.Walk root x) (hp : p.IsPath) : a∈p.support := by
  by_cases hax : a=x
  · exact hax.symm ▸ p.end_mem_support
  obtain ⟨q,hq,hql⟩ := (hG.connected a x).exists_path_of_dist
  have hs := induced_connected_tree_path_stays hG.isAcyclic hc ha hx q hq q.snd
    (q.getVert_mem_support 1)
  have hsd := hmin q.snd hs
  have hAdj := q.adj_snd (SimpleGraph.Walk.not_nil_of_ne hax)
  have hAway : G.dist root q.snd=G.dist root a+1 := by
    obtain e | e := hG.dist_eq_dist_add_one_of_adj root hAdj
    · omega
    · exact e
  have he := tree_path_strict_away hG root q hq hAway q.length le_rfl
  rw [q.getVert_length] at he
  obtain ⟨r,hr⟩ := hG.connected.exists_walk_length_eq_dist root a
  have hl : (r.append q).length=G.dist root x := by rw [SimpleGraph.Walk.length_append,hr,he]
  have hPaths : r.append q=p :=
    congrArg Subtype.val ((hG.isAcyclic.subsingleton_path root x).elim
      ⟨_,(r.append q).isPath_of_length_eq_dist hl⟩ ⟨_,hp⟩)
  rw [← hPaths]
  exact r.support_subset_support_append_left q r.end_mem_support

theorem tree_root_path_later_in_subtree {A : Set I} (hG : G.IsTree)
    (hc : (G.induce A).Preconnected) {root x a b : I}
    (p : G.Walk root x) (hp : p.IsPath) (hl : p.length=G.dist root x)
    (ha : a∈p.support) (hb : b∈p.support) (hax : a∈A) (hx : x∈A)
    (hDist : G.dist root a≤G.dist root b) : b∈A := by
  classical
  let q := p.takeUntil a ha
  let r := p.dropUntil a ha
  have hr : r.IsPath := hp.dropUntil ha
  have hs : q.append r=p := p.take_spec ha
  have hstay := induced_connected_tree_path_stays hG.isAcyclic hc hax hx r hr
  by_cases hm : b∈r.support
  · exact hstay b hm
  have hbq : b∈q.support := by
    rw [← hs,SimpleGraph.Walk.support_append,List.mem_append] at hb
    exact hb.resolve_right (fun h => hm (List.mem_of_mem_tail h))
  have hlq : q.length=G.dist root a :=
    SimpleGraph.length_eq_dist_of_subwalk hl (p.isSubwalk_takeUntil ha)
  have hlb : (q.takeUntil b hbq).length=G.dist root b :=
    SimpleGraph.length_eq_dist_of_subwalk hlq (q.isSubwalk_takeUntil hbq)
  have hEq : (q.takeUntil b hbq).length=q.length :=
    le_antisymm (q.length_takeUntil_le_length hbq) (by rwa [hlq,hlb])
  have hba : b=a := by
    rw [← q.getVert_length_takeUntil hbq,hEq,q.getVert_length]
  exact hba.symm ▸ hax

/-- Finite Helly for actual connected vertex sets in a finite tree. -/
theorem finite_tree_connected_helly [Fintype I] {J : Type*} [Fintype J] [Nonempty J]
    (hG : G.IsTree) (U : J→Set I)
    (hC : ∀ j, (G.induce (U j)).Preconnected)
    (hPair : ∀ i j, (U i∩U j).Nonempty) : (⋂ j,U j).Nonempty := by
  classical
  obtain ⟨root⟩ := hG.connected.nonempty
  have ham (j : J) : ∃ a∈U j, ∀ x∈U j, G.dist root a≤G.dist root x := by
    have he : (Finset.univ.filter (fun v => v∈U j)).Nonempty := by
      obtain ⟨x,hx,_⟩ := hPair j j
      exact ⟨x,Finset.mem_filter.2 ⟨Finset.mem_univ _,hx⟩⟩
    obtain ⟨a,ha,hm⟩ := Finset.exists_min_image _ (G.dist root) he
    exact ⟨a,(Finset.mem_filter.1 ha).2,fun x hx => hm x (Finset.mem_filter.2 ⟨Finset.mem_univ _,hx⟩)⟩
  choose a ha hmin using ham
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => G.dist root (a i)) Finset.univ_nonempty
  refine ⟨a k,mem_iInter.2 (fun i => ?_)⟩
  obtain ⟨x,hxi,hxk⟩ := hPair i k
  obtain ⟨p,hp,hl⟩ := (hG.connected root x).exists_path_of_dist
  have hi := tree_subtree_closest_on_root_path hG root (hC i) (ha i) hxi (hmin i) p hp
  have hk' := tree_subtree_closest_on_root_path hG root (hC k) (ha k) hxk (hmin k) p hp
  exact tree_root_path_later_in_subtree hG (hC i) p hp hl hi hk' (ha i) hxi (hk i (Finset.mem_univ _))

#print axioms finite_tree_connected_helly

/-- An oriented edge points away from a root exactly when the root
lies outside its final-side half-tree. -/
theorem root_on_cut_final_side_iff (hG : G.IsTree) (root : I)
    {u v : I} (h : G.Adj u v) :
    root∈junctionCutSide G u v ↔ G.dist root v < G.dist root u := by
  have aux (u v : I) (h : G.Adj u v) (hR : root∈junctionCutSide G u v) :
      G.dist root v+1=G.dist root u := by
    obtain ⟨p,hp,hlen⟩ := (hG.connected root v).exists_path_of_dist
    have hs : u∉p.support := fun hu =>
      junctionCutSide_excludes_initial hG h (induced_connected_tree_path_stays hG.isAcyclic
        (junctionCutSide_connected (G := G) u v).preconnected hR
        (junctionCutSide_contains_final u v) p hp u hu)
    let q := p.concat h.symm
    have hq : q.IsPath := hp.concat hs h.symm
    obtain ⟨r,hr,hR⟩ := (hG.connected root u).exists_path_of_dist
    have he : q=r := congrArg Subtype.val ((hG.isAcyclic.subsingleton_path root u).elim ⟨q,hq⟩ ⟨r,hr⟩)
    rw [← hR,← he,show q.length=p.length+1 from SimpleGraph.Walk.length_concat p h.symm,hlen]
  constructor
  · intro hR
    have h := aux u v h hR
    omega
  · intro hh
    by_contra hR
    have hr : root∈junctionCutSide G v u := by rw [← junctionCutSide_complement hG h]; exact hR
    have h := aux v u h.symm hr
    omega

/-- Exact finite obstruction: no allowed root is equivalent to two
forbidden directed edges with disjoint final-side half-trees. -/
theorem finite_tree_no_root_iff_disjoint_requirements [Fintype I] {J : Type*} [Fintype J]
    (hG : G.IsTree) (u v : J→I) (_hAdj : ∀ i, G.Adj (u i) (v i)) :
    (⋂ j, junctionCutSide G (u j) (v j))=∅ ↔
      ∃ i j, Disjoint (junctionCutSide G (u i) (v i)) (junctionCutSide G (u j) (v j)) := by
  let S (i : J) := junctionCutSide G (u i) (v i)
  change (⋂ j,S j)=∅ ↔ _
  constructor
  · intro he
    have hJ : Nonempty J := by
      by_contra h
      have : IsEmpty J := not_nonempty_iff.mp h
      obtain ⟨root⟩ := hG.connected.nonempty
      have aux : root∈⋂ j,S j := mem_iInter.2 (fun j => isEmptyElim j)
      simp only [he,mem_empty_iff_false] at aux
    by_contra hn
    have hp (i j : J) : (S i∩S j).Nonempty :=
      Set.not_disjoint_iff_nonempty_inter.mp (fun hd => hn ⟨i,j,hd⟩)
    obtain ⟨r,hr⟩ := finite_tree_connected_helly hG S
      (fun i => (junctionCutSide_connected (G := G) (u i) (v i)).preconnected) hp
    simp only [he,mem_empty_iff_false] at hr
  · rintro ⟨i,j,hd⟩
    exact eq_empty_iff_forall_notMem.2 (fun x hx =>
      Set.disjoint_left.mp hd (mem_iInter.1 hx i) (mem_iInter.1 hx j))

#print axioms root_on_cut_final_side_iff
#print axioms finite_tree_no_root_iff_disjoint_requirements

def coordinatesOfCliques {V : Type*} (C : I→Set V) (A : Set I) : Set V :=
  ⋃ i∈A,C i

theorem mem_coordinatesOfCliques {V : Type*} {C : I→Set V} {A : Set I} {x : V} :
    x∈coordinatesOfCliques C A ↔ ∃ i∈A,x∈C i := by simp [coordinatesOfCliques]

/-- The coincident-edge case of a conflicting pair is exactly the
opposite orientation, not a spurious empty or repeated witness. -/
theorem disjoint_cut_same_edge_opposite {u v a b : I}
    (h : Disjoint (junctionCutSide G u v) (junctionCutSide G a b))
    (he : s(u,v)=s(a,b)) : u=b ∧ v=a := by
  obtain ⟨rfl,rfl⟩ | hr := Sym2.eq_iff.mp he
  · exact (Set.disjoint_left.mp h (junctionCutSide_contains_final u v)
      (junctionCutSide_contains_final u v)).elim
  · exact hr

/-- For two distinct conflicting cuts, their middle is a connected
induced subtree containing both boundary parents. Its coordinate
overlap with either boundary child is exactly that edge separator. -/
theorem disjoint_cut_middle_certificate {V : Type*}
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    {u v a b : I} (hu : G.Adj u v) (ha : G.Adj a b)
    (hdis : Disjoint (junctionCutSide G u v) (junctionCutSide G a b))
    (hneq : s(u,v)≠s(a,b)) :
    let L := junctionCutSide G u v
    let R := junctionCutSide G a b
    let M := (L∪R)ᶜ
    u∈M ∧ a∈M ∧ (G.induce M).Connected ∧
      (M∪L)=Rᶜ ∧ (M∪R)=Lᶜ ∧
      coordinatesOfCliques C M∩C v=C u∩C v ∧
      coordinatesOfCliques C M∩C b=C a∩C b ∧
      coordinatesOfCliques C (M∪L)∩coordinatesOfCliques C (M∪R)=coordinatesOfCliques C M := by
  let L := junctionCutSide G u v
  let R := junctionCutSide G a b
  let M := (L∪R)ᶜ
  have hvL : v∈L := junctionCutSide_contains_final u v
  have hbR : b∈R := junctionCutSide_contains_final a b
  have hUR : u∉R := by
    intro h
    have hvR : v∉R := fun hh => Set.disjoint_left.mp hdis hvL hh
    obtain ⟨h₁,h₂⟩ := junctionCutSide_cross_edge hG ha hu h hvR
    exact hneq (Sym2.eq_iff.2 (Or.inr ⟨h₁,h₂⟩))
  have hAL : a∉L := by
    intro h
    have hbL : b∉L := fun hh => Set.disjoint_left.mp hdis hh hbR
    obtain ⟨h₁,h₂⟩ := junctionCutSide_cross_edge hG hu ha h hbL
    exact hneq (Sym2.eq_iff.2 (Or.inr ⟨h₂.symm,h₁.symm⟩))
  have huM : u∈M := by
    rintro (h | h)
    · exact junctionCutSide_excludes_initial hG hu h
    · exact hUR h
  have haM : a∈M := by
    rintro (h | h)
    · exact hAL h
    · exact junctionCutSide_excludes_initial hG ha h
  have hML : M∪L=Rᶜ := by
    ext x
    have hx : x∈L → x∉R := fun h => Set.disjoint_left.mp hdis h
    change (¬ (x∈L ∨ x∈R)) ∨ x∈L ↔ ¬ x∈R
    tauto
  have hMR : M∪R=Lᶜ := by
    ext x
    have hx : x∈R → x∉L := fun h hh => Set.disjoint_left.mp hdis hh h
    change (¬ (x∈L ∨ x∈R)) ∨ x∈R ↔ ¬ x∈L
    tauto
  have hcL : (G.induce Lᶜ).Connected := by
    rw [show Lᶜ=junctionCutSide G v u from junctionCutSide_complement hG hu]
    exact junctionCutSide_connected _ _
  have hcR : (G.induce Rᶜ).Connected := by
    rw [show Rᶜ=junctionCutSide G b a from junctionCutSide_complement hG ha]
    exact junctionCutSide_connected _ _
  have hcM : (G.induce M).Connected := by
    have : Nonempty M := ⟨⟨u,huM⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p,hp,_⟩ := (hG.connected x.val y.val).exists_path_of_dist
    have hsL := induced_connected_tree_path_stays hG.isAcyclic hcL.preconnected
      (show x.val∈Lᶜ from fun h => x.property (Or.inl h))
      (show y.val∈Lᶜ from fun h => y.property (Or.inl h)) p hp
    have hsR := induced_connected_tree_path_stays hG.isAcyclic hcR.preconnected
      (show x.val∈Rᶜ from fun h => x.property (Or.inr h))
      (show y.val∈Rᶜ from fun h => y.property (Or.inr h)) p hp
    exact (p.induce M (fun z hz h => h.elim (hsL z hz) (hsR z hz))).reachable
  have hO₁ : coordinatesOfCliques C L ∩ coordinatesOfCliques C Lᶜ=C u∩C v :=
    junctionCutSide_coordinate_overlap hG C hRI hu
  have hO₂ : coordinatesOfCliques C R ∩ coordinatesOfCliques C Rᶜ=C a∩C b :=
    junctionCutSide_coordinate_overlap hG C hRI ha
  refine ⟨huM,haM,hcM,hML,hMR,?_,?_,?_⟩
  · ext d
    constructor
    · intro hh
      obtain ⟨x,hx,hdx⟩ := mem_coordinatesOfCliques.mp hh.1
      have hh' : d∈coordinatesOfCliques C L ∩ coordinatesOfCliques C Lᶜ :=
        ⟨mem_coordinatesOfCliques.2 ⟨v,hvL,hh.2⟩,
         mem_coordinatesOfCliques.2 ⟨x,fun hh => hx (Or.inl hh),hdx⟩⟩
      rwa [hO₁] at hh'
    · intro hh
      exact ⟨mem_coordinatesOfCliques.2 ⟨u,huM,hh.1⟩,hh.2⟩
  · ext d
    constructor
    · intro hh
      obtain ⟨x,hx,hdx⟩ := mem_coordinatesOfCliques.mp hh.1
      have hh' : d∈coordinatesOfCliques C R ∩ coordinatesOfCliques C Rᶜ :=
        ⟨mem_coordinatesOfCliques.2 ⟨b,hbR,hh.2⟩,
         mem_coordinatesOfCliques.2 ⟨x,fun hh => hx (Or.inr hh),hdx⟩⟩
      rwa [hO₂] at hh'
    · intro hh
      exact ⟨mem_coordinatesOfCliques.2 ⟨a,haM,hh.1⟩,hh.2⟩
  · ext d
    constructor
    · intro hh
      obtain ⟨x,hx,hdx⟩ := mem_coordinatesOfCliques.mp hh.1
      obtain ⟨y,hy,hdy⟩ := mem_coordinatesOfCliques.mp hh.2
      obtain hx | hx := hx
      · exact mem_coordinatesOfCliques.2 ⟨x,hx,hdx⟩
      obtain hy | hy := hy
      · exact mem_coordinatesOfCliques.2 ⟨y,hy,hdy⟩
      have hh' : d∈coordinatesOfCliques C L ∩ coordinatesOfCliques C Lᶜ :=
        ⟨mem_coordinatesOfCliques.2 ⟨x,hx,hdx⟩,
         mem_coordinatesOfCliques.2 ⟨y,fun hh => Set.disjoint_left.mp hdis hh hy,hdy⟩⟩
      rw [hO₁] at hh'
      exact mem_coordinatesOfCliques.2 ⟨u,huM,hh'.1⟩
    · intro hh
      obtain ⟨x,hx,hdx⟩ := mem_coordinatesOfCliques.mp hh
      exact ⟨mem_coordinatesOfCliques.2 ⟨x,Or.inl hx,hdx⟩,
        mem_coordinatesOfCliques.2 ⟨x,Or.inl hx,hdx⟩⟩

#print axioms disjoint_cut_same_edge_opposite
#print axioms disjoint_cut_middle_certificate

section AdjacentCanonicalRoot

variable {I V : Type*} {G : SimpleGraph I}

theorem adjacent_root_distance_offset (hG : G.IsTree) {r t x : I}
    (hrt : G.Adj r t) :
    (x∈junctionCutSide G r t → G.dist r x=G.dist t x+1) ∧
      (x∉junctionCutSide G r t → G.dist t x=G.dist r x+1) := by
  have h := root_on_cut_final_side_iff hG x hrt
  have hn := hG.dist_eq_dist_add_one_of_adj x hrt
  have ex : G.dist x r=G.dist r x := SimpleGraph.dist_comm
  have ey : G.dist x t=G.dist t x := SimpleGraph.dist_comm
  rw [ex,ey] at h hn
  constructor
  · intro hx
    have hh := h.1 hx
    omega
  · intro hx
    have hh : G.dist r x≤G.dist t x := le_of_not_gt (fun hy => hx (h.2 hy))
    omega

theorem noncentral_edges_stay_in_one_cut_side (hG : G.IsTree)
    {r t a b : I} (hrt : G.Adj r t) (hab : G.Adj a b) (hne : s(a,b)≠s(r,t)) :
    a∈junctionCutSide G r t ↔ b∈junctionCutSide G r t := by
  constructor
  · intro ha
    by_contra hb
    obtain ⟨e₁,e₂⟩ := junctionCutSide_cross_edge hG hrt hab ha hb
    exact hne (Sym2.eq_iff.2 (Or.inr ⟨e₁,e₂⟩))
  · intro hb
    by_contra ha
    obtain ⟨e₁,e₂⟩ := junctionCutSide_cross_edge hG hrt hab.symm hb ha
    exact hne (Sym2.eq_iff.2 (Or.inl ⟨e₂,e₁⟩))

theorem adjacent_root_internal_orientations_eq (hG : G.IsTree)
    {r t a b : I} (hrt : G.Adj r t) (hab : G.Adj a b) (hne : s(a,b)≠s(r,t)) :
    G.dist r a<G.dist r b ↔ G.dist t a<G.dist t b := by
  have hside := noncentral_edges_stay_in_one_cut_side hG hrt hab hne
  by_cases h : a∈junctionCutSide G r t
  · have e₁ := (adjacent_root_distance_offset hG (x := a) hrt).1 h
    have e₂ := (adjacent_root_distance_offset hG (x := b) hrt).1 (hside.1 h)
    omega
  · have e₁ := (adjacent_root_distance_offset hG (x := a) hrt).2 h
    have e₂ := (adjacent_root_distance_offset hG (x := b) hrt).2 (fun hh => h (hside.2 hh))
    omega

theorem private_child_coordinate_not_on_opposite_edge_side (hG : G.IsTree)
    (C : I→Set V) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    {a b : I} (h : G.Adj a b) :
    Disjoint (C b\C a) (coordinatesOfCliques C (junctionCutSide G a b)ᶜ) := by
  apply Set.disjoint_left.2
  intro d hd hW
  have e := junctionCutSide_coordinate_overlap hG C hRI h
  have hL : d∈coordinatesOfCliques C (junctionCutSide G a b) :=
    mem_coordinatesOfCliques.2 ⟨b,junctionCutSide_contains_final a b,hd.1⟩
  change coordinatesOfCliques C (junctionCutSide G a b) ∩
    coordinatesOfCliques C (junctionCutSide G a b)ᶜ=C a∩C b at e
  have hh : d∈C a∩C b := e ▸ (show d∈coordinatesOfCliques C (junctionCutSide G a b) ∩
    coordinatesOfCliques C (junctionCutSide G a b)ᶜ from ⟨hL,hW⟩)
  exact hd.2 hh.1

/-- No internal write of one half can hit a coordinate observed
in the other half. This is exactly a running-intersection consequence,
not an independence assumption on the clique data. -/
theorem internal_away_write_disjoint_opposite_half (hG : G.IsTree)
    (C : I→Set V) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    {r t a b : I} (hrt : G.Adj r t) (hab : G.Adj a b)
    (ha : a∈junctionCutSide G r t) (_hb : b∈junctionCutSide G r t)
    (hOut : G.dist r a<G.dist r b) :
    Disjoint (C b\C a) (coordinatesOfCliques C (junctionCutSide G r t)ᶜ) := by
  have hCr : r∉junctionCutSide G a b := fun hr =>
    (not_lt_of_ge hOut.le) ((root_on_cut_final_side_iff hG r hab).1 hr)
  have hW : (junctionCutSide G r t)ᶜ⊆(junctionCutSide G a b)ᶜ := by
    intro x hx hx'
    have hR : r∈(junctionCutSide G r t)ᶜ := junctionCutSide_excludes_initial hG hrt
    have hBack : (G.induce (junctionCutSide G r t)ᶜ).Connected := by
      rw [junctionCutSide_complement hG hrt]
      exact junctionCutSide_connected _ _
    obtain ⟨p,hp,_⟩ := (hG.connected r x).exists_path_of_dist
    have hStay := induced_connected_tree_path_stays hG.isAcyclic hBack.preconnected hR hx p hp
    have hn : ¬ (G.deleteEdges {s(a,b)}).Reachable r x := by
      intro hrx
      exact hCr (hx'.trans hrx.symm)
    have he := p.mem_edges_of_not_reachable_deleteEdges hn
    exact hStay a (p.fst_mem_support_of_mem_edges he) ha
  have hIncl : coordinatesOfCliques C (junctionCutSide G r t)ᶜ ⊆
      coordinatesOfCliques C (junctionCutSide G a b)ᶜ := by
    intro d hd
    obtain ⟨i,hi,hix⟩ := mem_coordinatesOfCliques.mp hd
    exact mem_coordinatesOfCliques.2 ⟨i,hW hi,hix⟩
  exact (private_child_coordinate_not_on_opposite_edge_side hG C hRI hab).mono_right hIncl

#print axioms adjacent_root_internal_orientations_eq
#print axioms internal_away_write_disjoint_opposite_half

end AdjacentCanonicalRoot

section SortedPhysicalEdges
variable {I : Type*} [Fintype I] {G : SimpleGraph I}

noncomputable def rootEdgeRank (G : SimpleGraph I) (r : I) (e : I×I) : ℕ :=
  G.dist r e.2 * Fintype.card (I×I) + (Fintype.equivFin (I×I) e).val

theorem rootEdgeRank_lt_of_dist_lt {r : I} {a b : I×I} (h : G.dist r a.2 < G.dist r b.2) :
    rootEdgeRank G r a<rootEdgeRank G r b := by
  let N := Fintype.card (I×I)
  calc
    rootEdgeRank G r a<G.dist r a.2*N+N := Nat.add_lt_add_left (Fintype.equivFin (I×I) a).isLt _
    _=(G.dist r a.2+1)*N := by rw [Nat.add_mul,one_mul]
    _≤G.dist r b.2*N := Nat.mul_le_mul_right _ h
    _≤rootEdgeRank G r b := Nat.le_add_right _ _

theorem rootEdgeRank_injective (G : SimpleGraph I) (r : I) :
    Injective (rootEdgeRank G r) := by
  intro a b eq
  have hD : G.dist r a.2=G.dist r b.2 := by
    have h₁ : ¬ G.dist r a.2<G.dist r b.2 := fun h => (rootEdgeRank_lt_of_dist_lt h).ne eq
    have h₂ : ¬ G.dist r b.2<G.dist r a.2 := fun h => (rootEdgeRank_lt_of_dist_lt h).ne eq.symm
    omega
  apply (Fintype.equivFin (I×I)).injective
  apply Fin.ext
  unfold rootEdgeRank at eq
  rwa [hD,Nat.add_left_cancel_iff] at eq

noncomputable def rootEdgeList (G : SimpleGraph I) (r : I) : List (I×I) := by
  classical
  let _ := LinearOrder.lift' (rootEdgeRank G r) (rootEdgeRank_injective G r)
  exact (Finset.univ.filter (fun e : I×I => G.Adj e.1 e.2 ∧ G.dist r e.1<G.dist r e.2)).sort

theorem mem_rootEdgeList {r : I} {e : I×I} :
    e∈rootEdgeList G r ↔ G.Adj e.1 e.2 ∧ G.dist r e.1<G.dist r e.2 := by
  classical
  simp [rootEdgeList]

theorem rootEdgeList_nodup (G : SimpleGraph I) (r : I) :
    (rootEdgeList G r).Nodup := by
  classical
  exact Finset.sort_nodup _ _

theorem rootEdgeList_pairwise (G : SimpleGraph I) (r : I) :
    (rootEdgeList G r).Pairwise (fun a b => rootEdgeRank G r a≤rootEdgeRank G r b) := by
  classical
  let _ := LinearOrder.lift' (rootEdgeRank G r) (rootEdgeRank_injective G r)
  change (rootEdgeList G r).Pairwise (fun a b => a≤b)
  exact Finset.pairwise_sort _ _

theorem adjacent_root_edgeRank_le_equiv_same_side (hG : G.IsTree)
    {r t : I} (h : G.Adj r t) {e f : I×I}
    (hS : e.2∈junctionCutSide G r t ↔ f.2∈junctionCutSide G r t) :
    rootEdgeRank G r e≤rootEdgeRank G r f ↔ rootEdgeRank G t e≤rootEdgeRank G t f := by
  have hx := adjacent_root_distance_offset hG (x := e.2) h
  have hy := adjacent_root_distance_offset hG (x := f.2) h
  by_cases he : e.2∈junctionCutSide G r t
  · unfold rootEdgeRank
    rw [hx.1 he,hy.1 (hS.1 he),Nat.add_mul,Nat.add_mul]
    simp only [one_mul]
    omega
  · unfold rootEdgeRank
    rw [hx.2 he,hy.2 (fun hh => he (hS.2 hh)),Nat.add_mul,Nat.add_mul]
    simp only [one_mul]
    omega

theorem actual_adjacent_root_internal_list_eq (hG : G.IsTree)
    {r t : I} (h : G.Adj r t) (side : Bool) :
    let accept (e : I×I) :=
      decide (s(e.1,e.2)≠s(r,t) ∧ decide (e.2∈junctionCutSide G r t)=side)
    (rootEdgeList G r).filter accept=(rootEdgeList G t).filter accept := by
  classical
  let accept (e : I×I) :=
    decide (s(e.1,e.2)≠s(r,t) ∧ decide (e.2∈junctionCutSide G r t)=side)
  let A := (rootEdgeList G r).filter accept
  let B := (rootEdgeList G t).filter accept
  have nA : A.Nodup := (rootEdgeList_nodup _ _).filter _
  have nB : B.Nodup := (rootEdgeList_nodup _ _).filter _
  have hPerm : A.Perm B := (List.perm_ext_iff_of_nodup nA nB).2 (by
    intro e
    simp only [A,B,List.mem_filter,mem_rootEdgeList,accept,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ha,hd⟩,hne,hs⟩
      exact ⟨⟨ha,(adjacent_root_internal_orientations_eq hG h ha hne).1 hd⟩,hne,hs⟩
    · rintro ⟨⟨ha,hd⟩,hne,hs⟩
      exact ⟨⟨ha,(adjacent_root_internal_orientations_eq hG h ha hne).2 hd⟩,hne,hs⟩)
  let R (a b : I×I) := rootEdgeRank G r a≤rootEdgeRank G r b
  let _ : Std.Antisymm R := ⟨fun _ _ e₁ e₂ => (rootEdgeRank_injective G r) (le_antisymm e₁ e₂)⟩
  have psA : List.Pairwise R A := (rootEdgeList_pairwise _ _).filter _
  have psB : List.Pairwise R B := ((rootEdgeList_pairwise G t).filter accept).imp_of_mem (by
    intro a b ha hb hab
    apply (adjacent_root_edgeRank_le_equiv_same_side hG h ?_).2 hab
    have aa := (of_decide_eq_true ((List.mem_filter.1 ha).2)).2
    have bb := (of_decide_eq_true ((List.mem_filter.1 hb).2)).2
    simpa only [decide_eq_decide] using aa.trans bb.symm)
  exact List.Perm.eq_of_pairwise' psA psB hPerm

/-- The central edge is the only boundary crossing in the two rooted
programs. Only old-side edges of depth one can precede it. -/
theorem actual_root_central_edge_split (hG : G.IsTree)
    {r t : I} (h : G.Adj r t) :
    ∃ pre post,
      rootEdgeList G r=pre++(r,t)::post ∧
      (∀ e∈pre, G.Adj e.1 e.2 ∧ e.1=r ∧ e.2∉junctionCutSide G r t) ∧
      ∀ e∈pre++post, s(e.1,e.2)≠s(r,t) := by
  have one : G.dist r t=1 := SimpleGraph.dist_eq_one_iff_adj.2 h
  have hm : (r,t)∈rootEdgeList G r := mem_rootEdgeList.2 ⟨h,by simp [one]⟩
  obtain ⟨pre,post,hL⟩ := List.append_of_mem hm
  have hP := rootEdgeList_pairwise G r
  rw [hL] at hP
  have hPair := (List.pairwise_append.1 hP).2.2
  have nod := rootEdgeList_nodup G r
  rw [hL] at nod
  have hNot : (r,t)∉pre++post := by
    intro he
    obtain he | he := List.mem_append.1 he
    · exact (List.pairwise_append.1 nod).2.2 (r,t) he (r,t) (List.mem_cons_self ..) rfl
    · exact ((List.nodup_cons.1 (List.pairwise_append.1 nod).2.1).1 he)
  have hAll (e : I×I) (he : e∈pre++post) :
      G.Adj e.1 e.2 ∧ G.dist r e.1<G.dist r e.2 := by
    apply mem_rootEdgeList.1
    rw [hL]
    exact (List.mem_append.1 he).elim (List.mem_append_left _)
      (fun hx => List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hNE (e : I×I) (he : e∈pre++post) : s(e.1,e.2)≠s(r,t) := by
    intro eq
    obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := Sym2.eq_iff.mp eq
    · exact hNot ((@Prod.ext I I e (r,t) h₁ h₂) ▸ he)
    · have hd := (hAll e he).2
      rw [h₁,h₂,one,SimpleGraph.dist_self] at hd
      exact (Nat.not_lt_zero _) hd
  refine ⟨pre,post,hL,fun e he => ?_,hNE⟩
  have hp : e∈pre++post := List.mem_append_left _ he
  have eh := (hAll e hp)
  have hh := hPair e he (r,t) (List.mem_cons_self ..)
  have hd : G.dist r e.2≤G.dist r t := le_of_not_gt
    (fun hn => (not_lt_of_ge hh) (rootEdgeRank_lt_of_dist_lt hn))
  rw [one] at hd
  have hz : G.dist r e.1=0 := by omega
  have ha : e.1=r := ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hz).resolve_right
    (fun hN => hN (hG.connected r e.1))).symm
  refine ⟨eh.1,ha,?_⟩
  rw [← (noncentral_edges_stay_in_one_cut_side hG h eh.1 (hNE e hp)),ha]
  exact junctionCutSide_excludes_initial hG h

#print axioms actual_adjacent_root_internal_list_eq
#print axioms actual_root_central_edge_split

end SortedPhysicalEdges

section ActualParentTrace
variable {I V : Type*} [Fintype I] {G : SimpleGraph I}

def visitedCliques (root : I) (l : List (I×I)) : Set I :=
  {i | i=root ∨ ∃ e∈l,e.2=i}

noncomputable def stateHeadCoordinates (C : I→Set V) (root : I) (l : List (I×I)) : Set V :=
  coordinatesOfCliques C (visitedCliques root l)

omit [Fintype I] in
theorem stateHeadCoordinates_nil (C : I→Set V) (r : I) :
    stateHeadCoordinates C r []=C r := by simp [stateHeadCoordinates,visitedCliques,coordinatesOfCliques]

omit [Fintype I] in
theorem stateHeadCoordinates_snoc (C : I→Set V) (r : I) (pre : List (I×I)) (e : I×I) :
    stateHeadCoordinates C r (pre++[e])=stateHeadCoordinates C r pre∪C e.2 := by
  ext x
  change x∈coordinatesOfCliques C (visitedCliques r (pre++[e])) ↔ _
  rw [mem_coordinatesOfCliques]
  simp only [visitedCliques,mem_ofPred_eq,List.mem_append,List.mem_singleton,
    stateHeadCoordinates,mem_union,mem_coordinatesOfCliques]
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain he | ⟨f,hf,e'⟩ := hi
    · exact Or.inl ⟨i,Or.inl he,hx⟩
    · obtain hf | rfl := hf
      · exact Or.inl ⟨i,Or.inr ⟨f,hf,e'⟩,hx⟩
      · exact Or.inr (e'.symm ▸ hx)
  · rintro (⟨i,hi,hx⟩ | hx)
    · obtain rfl | ⟨f,hf,he⟩ := hi
      · exact ⟨_,Or.inl rfl,hx⟩
      · exact ⟨i,Or.inr ⟨f,Or.inl hf,he⟩,hx⟩
    · exact ⟨e.2,Or.inr ⟨e,Or.inr rfl,rfl⟩,hx⟩

theorem rootEdgeList_contains_parent_once (hG : G.IsTree) (r : I) {v : I} (h : v≠r) :
    ∃! p : I, (p,v)∈rootEdgeList G r := by
  obtain ⟨p,hA,hD⟩ := existence_tree_closer_neighbor hG (Ne.symm h)
  refine ⟨p,mem_rootEdgeList.2 ⟨hA,by dsimp; omega⟩,fun q hQ => ?_⟩
  obtain ⟨hq,hN⟩ := mem_rootEdgeList.1 hQ
  change G.dist r q<G.dist r v at hN
  change G.Adj q v at hq
  have e := hG.dist_eq_dist_add_one_of_adj r hq
  exact unique_tree_closer_neighbor hG r v hq hA (by omega) hD

theorem rootEdgeList_all_cliques_visited (hG : G.IsTree) (r : I) :
    visitedCliques r (rootEdgeList G r)=univ := by
  apply eq_univ_iff_forall.2
  intro v
  by_cases h : v=r
  · exact Or.inl h
  obtain ⟨p,hp,_⟩ := rootEdgeList_contains_parent_once hG r h
  exact Or.inr ⟨(p,v),hp,rfl⟩

theorem rootEdgeList_length (hG : G.IsTree) (r : I) :
    (rootEdgeList G r).length=Fintype.card I-1 := by
  classical
  let E := {e : I×I // e∈rootEdgeList G r}
  let _ := Fintype.ofFinite E
  let f (e : E) : {v : I // v≠r} := ⟨e.val.2,fun h => by
    have hh := (mem_rootEdgeList.1 e.property).2
    rw [h,SimpleGraph.dist_self] at hh
    exact (Nat.not_lt_zero _) hh⟩
  have hF : Function.Bijective f := by
    constructor
    · intro e e' eq
      have he := congrArg Subtype.val eq
      change e.val.2=e'.val.2 at he
      obtain ⟨p,_,hp⟩ := rootEdgeList_contains_parent_once hG r (f e).property
      apply Subtype.ext
      apply Prod.ext _ he
      apply (hp e.val.1 e.property).trans
      have h' := e'.property
      generalize E0 : e'.val=ee at h' he
      exact (hp ee.1 (show (ee.1,e.val.2)∈rootEdgeList G r by
        rw [he]; exact h')).symm
    · intro v
      obtain ⟨p,hp,_⟩ := rootEdgeList_contains_parent_once hG r v.property
      exact ⟨⟨(p,v.val),hp⟩,rfl⟩
  let l := rootEdgeList G r
  have hCard : Fintype.card E=(rootEdgeList G r).length := by
    let e : E≃{x // x∈l.toFinset} := Equiv.subtypeEquivRight (fun x => by simp [l])
    rw [Fintype.card_congr e,Fintype.card_coe,List.toFinset_card_of_nodup (rootEdgeList_nodup G r)]
  rw [← hCard,Fintype.card_congr (Equiv.ofBijective f hF)]
  have : Unique {x : I // x=r} := ⟨⟨r,rfl⟩,fun x => Subtype.ext x.property⟩
  simpa only [ne_eq,Fintype.card_unique] using Fintype.card_subtype_compl (fun x : I => x=r)

theorem rootEdgeList_parent_first_overlap
    (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    {r : I} {pre post : List (I×I)} {e : I×I}
    (h : rootEdgeList G r=pre++e::post) :
    e.1∈visitedCliques r pre ∧
      stateHeadCoordinates C r pre∩C e.2=C e.1∩C e.2 := by
  have en : e∈rootEdgeList G r := by rw [h]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have eA := mem_rootEdgeList.1 en
  have eD := hG.dist_eq_dist_add_one_of_adj r eA.1
  have hp : G.dist r e.1+1=G.dist r e.2 := by omega
  have pW := rootEdgeList_pairwise G r
  rw [h] at pW
  have pE := (List.pairwise_append.1 pW).2.2
  have nd := rootEdgeList_nodup G r
  rw [h] at nd
  have hBelow {a b : I×I} (hab : rootEdgeRank G r a≤rootEdgeRank G r b) :
      G.dist r a.2≤G.dist r b.2 := le_of_not_gt (fun hh =>
        (not_lt_of_ge hab) (rootEdgeRank_lt_of_dist_lt hh))
  have hPar : e.1∈visitedCliques r pre := by
    by_cases he : e.1=r
    · exact Or.inl he
    obtain ⟨p,hp',_⟩ := rootEdgeList_contains_parent_once hG r he
    rw [h] at hp'
    obtain hx | hx := List.mem_append.1 hp'
    · exact Or.inr ⟨(p,e.1),hx,rfl⟩
    · obtain hx | hx := List.mem_cons.1 hx
      · have he' := congrArg Prod.snd hx
        change e.1=e.2 at he'
        exact (eA.2.ne (congrArg (G.dist r) he')).elim
      · have hne := (List.pairwise_cons.1 (List.pairwise_append.1 pW).2.1).1 (p,e.1) hx
        have hp'' := hBelow hne
        dsimp at hp''
        omega
  refine ⟨hPar,subset_antisymm ?_ ?_⟩
  · refine subset_inter ?_ inter_subset_right
    apply tree_runningIntersection_earlier_overlap hG C hRI r e.2 e.1 eA.1 hp
    · rintro (hr | ⟨b,hb,hb'⟩)
      · have hx := eA.2
        rw [hr,SimpleGraph.dist_self] at hx
        exact (Nat.not_lt_zero _) hx
      have hB := mem_rootEdgeList.1 (show b∈rootEdgeList G r by rw [h]; exact List.mem_append_left _ hb)
      have hbd := hG.dist_eq_dist_add_one_of_adj r hB.1
      have hh : G.dist r b.1+1=G.dist r b.2 := by omega
      have heq : b.1=e.1 := unique_tree_closer_neighbor hG r e.2
        (hb' ▸ hB.1) eA.1 (by rwa [← hb']) hp
      have eEq : b=e := Prod.ext heq hb'
      exact (List.pairwise_append.1 nd).2.2 b hb e (List.mem_cons_self ..) eEq
    · intro i hi
      obtain h0 | ⟨b,hB,hEq⟩ := hi
      · rw [h0,SimpleGraph.dist_self]
        exact Nat.zero_le _
      rw [← hEq]
      exact hBelow (pE b hB e (List.mem_cons_self ..))
  · exact fun d hd => ⟨mem_coordinatesOfCliques.2 ⟨e.1,hPar,hd.1⟩,hd.2⟩

#print axioms rootEdgeList_parent_first_overlap
#print axioms rootEdgeList_length

end ActualParentTrace

end InvariantsUniversality.Transport.JunctionGeometry


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
open InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.JunctionGeometry

variable {A L R : Type*} [MeasurableSpace A] [MeasurableEq A]
    [MeasurableSpace L] [StandardBorelSpace L] [Nonempty L]
    [MeasurableSpace R] [StandardBorelSpace R] [Nonempty R]

theorem joint_fair_shift_measurable : Measurable (fun u : Stream×Stream => shift u.1 u.2) := by
  apply measurable_pi_iff.mpr
  intro i
  let F : Stream×Stream → Bool×Bool := fun z => (z.1 i,z.2 i)
  have hF : Measurable F :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  change Measurable ((fun b : Bool×Bool => Bool.xor b.1 b.2) ∘ F)
  exact (Measurable.of_discrete (f := fun b : Bool×Bool => Bool.xor b.1 b.2)).comp hF

private theorem phase_xor (a b : Stream) : shift b (shift a b)=a := by
  funext n
  unfold shift
  generalize a n=x
  generalize b n=y
  cases x <;> cases y <;> rfl

/-- Actual relative phase packing of two diffuse branch-record laws.
It preserves each full branch marginal and equality of the original
middle record. The readout is a fixed Borel function, independent of
the phase parameter. -/
theorem two_diffuse_branch_phase_bank (μ : Measure L) (ν : Measure R)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : L → A) (t : R → A) (hs : Measurable s) (ht : Measurable t)
    (hSame : μ.map s = ν.map t)
    (hdL : ∀ᵐ a ∂μ.map s, NullSingletonClass (conditionalStandard (observationLaw μ s) a))
    (hdR : ∀ᵐ a ∂ν.map t, NullSingletonClass (conditionalStandard (observationLaw ν t) a)) :
    ∃ phase : L×R → Stream, ∃ γ : Stream → Measure (L×R),
      Measurable phase ∧ Measurable γ ∧
      ∀ p, (γ p).fst=μ ∧ (γ p).snd=ν ∧
        ∀ᵐ z ∂γ p, s z.1=t z.2 ∧ phase z=p := by
  obtain ⟨u,Q,hread,hwrite,_,hQ⟩ := exists_observation_fair_chart μ hs hdL
  obtain ⟨v,W,hread',hwrite',_,hW⟩ := exists_observation_fair_chart ν ht hdR
  let P := (μ.map s).prod (fair ℕ)
  let J (p : Stream) (w : A×Stream) : A×Stream := (w.1,shift p w.2)
  have hJ (p : Stream) : MeasurePreserving (J p) P P := by
    have hj := measurable_shift p
    refine ⟨measurable_fst.prodMk (hj.comp measurable_snd),?_⟩
    change P.map (Prod.map id (shift p)) = P
    rw [← Measure.map_prod_map _ _ measurable_id hj,Measure.map_id,fair_map_shift]
  have hW' : ∀ᵐ w ∂P, (t (W w),v (W w))=w := by
    rw [show P=(ν.map t).prod (fair ℕ) by rw [← hSame]]
    exact hW
  have mU := measurable_snd.comp hread.measurable
  have mV := measurable_snd.comp hread'.measurable
  let phase (z : L×R) := shift (u z.1) (v z.2)
  have mPhase : Measurable phase :=
    joint_fair_shift_measurable.comp ((mU.comp measurable_fst).prodMk (mV.comp measurable_snd))
  let F (p : Stream) (w : A×Stream) : L×R := (Q w,W (J p w))
  have mF : Measurable (fun z : Stream×(A×Stream) => F z.1 z.2) := by
    have mj : Measurable (fun z : Stream×(A×Stream) => J z.1 z.2) :=
      measurable_snd.fst.prodMk (joint_fair_shift_measurable.comp (measurable_fst.prodMk measurable_snd.snd))
    exact (hwrite.measurable.comp measurable_snd).prodMk (hwrite'.measurable.comp mj)
  let γ (p : Stream) := P.map (F p)
  have mFp (p : Stream) : Measurable (F p) := mF.comp measurable_prodMk_left
  have mG : Measurable γ := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have hZ : MeasurableSet ((fun z : Stream×(A×Stream) => F z.1 z.2) ⁻¹' B) := mF hB
    have hP := Kernel.measurable_kernel_prodMk_left (κ:=Kernel.const Stream P) hZ
    have hEq : (fun p => γ p B) =
        (fun p : Stream => (Kernel.const Stream P) p (Prod.mk p ⁻¹'
          ((fun z : Stream×(A×Stream) => F z.1 z.2) ⁻¹' B))) := by
      funext p
      change (P.map (F p)) B = _
      rw [Measure.map_apply (mFp p) hB,Kernel.const_apply]
      rfl
    rwa [hEq]
  refine ⟨phase,γ,mPhase,mG,?_⟩
  intro p
  have hM : (γ p).fst = μ := by
    change (P.map (F p)).fst=μ
    rw [Measure.fst,Measure.map_map measurable_fst (mFp p)]
    exact hwrite.map_eq
  have hN : (γ p).snd = ν := by
    change (P.map (F p)).snd=ν
    rw [Measure.snd,Measure.map_map measurable_snd (mFp p)]
    change P.map (W ∘ J p)=ν
    rw [← Measure.map_map hwrite'.measurable (hJ p).measurable,(hJ p).map_eq]
    rw [show P=(ν.map t).prod (fair ℕ) by rw [← hSame]]
    exact hwrite'.map_eq
  refine ⟨hM,hN,?_⟩
  have hEqMeas : MeasurableSet {z : L×R | s z.1=t z.2 ∧ phase z=p} :=
    (measurableSet_eq_fun (hs.comp measurable_fst) (ht.comp measurable_snd)).inter
      (measurableSet_eq_fun mPhase measurable_const)
  apply (ae_map_iff (mFp p).aemeasurable hEqMeas).2
  have hh : ∀ᵐ w ∂P, (t (W (J p w)),v (W (J p w)))=J p w :=
    ae_of_ae_map (hJ p).measurable.aemeasurable ((hJ p).map_eq.symm ▸ hW')
  filter_upwards [hQ,hh] with w h1 h2
  have ha := congrArg Prod.fst h1
  have hb := congrArg Prod.fst h2
  have hc := congrArg Prod.snd h1
  have hd := congrArg Prod.snd h2
  change s (Q w)=w.1 at ha
  change t (W (J p w))=w.1 at hb
  change u (Q w)=w.2 at hc
  change v (W (J p w))=shift p w.2 at hd
  change s (Q w)=t (W (J p w)) ∧ shift (u (Q w)) (v (W (J p w)))=p
  exact ⟨ha.trans hb.symm,by rw [hc,hd,phase_xor]⟩

#print axioms two_diffuse_branch_phase_bank

section SlicedConditional

open scoped MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]

omit [MeasurableEq A] in
theorem conditional_point_mass_measurable (ρ : Measure (A×Y)) :
    Measurable (fun z : A×Y => conditionalStandard ρ z.1 {z.2}) := by
  let κ := stdCondKernel ρ
  let L : Kernel (A×Y) Y := κ.comap Prod.fst measurable_fst
  let D : Set ((A×Y)×Y) := {w | w.1.2 = w.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst.snd measurable_snd
  have hm := Kernel.measurable_kernel_prodMk_left (κ:=L) hD
  have he : (fun z : A×Y => L z (Prod.mk z ⁻¹' D)) =
      (fun z : A×Y => conditionalStandard ρ z.1 {z.2}) := by
    funext z
    change conditionalStandard ρ z.1 (Prod.mk z ⁻¹' D) = _
    congr 1
    ext y
    exact eq_comm
  rwa [he] at hm


omit [MeasurableEq A] [MeasurableEq Y] in
/-- The actual conditional of a dominated sublaw is dominated after
multiplication by the derivative of its first-coordinate law. -/
theorem conditional_submeasure_scaled_le
    (ρ σ : Measure (A×Y)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (hLe : σ ≤ ρ) :
    ∀ᵐ a ∂ρ.fst, (σ.fst.rnDeriv ρ.fst a) • conditionalStandard σ a ≤ conditionalStandard ρ a := by
  let τ := ρ-σ
  have hb : σ+τ=ρ := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le hLe
  have ht : τ ≤ ρ := by
    rw [← hb]
    exact Measure.le_iff'.mpr (fun A => by rw [Measure.add_apply]; exact le_add_self)
  have htFin : IsFiniteMeasure τ :=
    ⟨(Measure.le_iff'.mp ht univ).trans_lt (measure_lt_top ρ univ)⟩
  have hF : σ.fst+τ.fst=ρ.fst := by rw [← Measure.fst_add,hb]
  have hS : σ.fst ≤ ρ.fst := by
    rw [← hF]
    exact Measure.le_iff'.mpr (fun A => by rw [Measure.add_apply]; exact le_self_add)
  have hT : τ.fst ≤ ρ.fst := by
    rw [← hF]
    exact Measure.le_iff'.mpr (fun A => by rw [Measure.add_apply]; exact le_add_self)
  let d (a : A) := min (σ.fst.rnDeriv ρ.fst a) 1
  let e (a : A) := min (τ.fst.rnDeriv ρ.fst a) 1
  have md : Measurable d := (Measure.measurable_rnDeriv _ _).min measurable_const
  have me : Measurable e := (Measure.measurable_rnDeriv _ _).min measurable_const
  have hd : d =ᵐ[ρ.fst] σ.fst.rnDeriv ρ.fst :=
    (Measure.rnDeriv_le_one_of_le hS).mono (fun _ h => min_eq_left h)
  have he : e =ᵐ[ρ.fst] τ.fst.rnDeriv ρ.fst :=
    (Measure.rnDeriv_le_one_of_le hT).mono (fun _ h => min_eq_left h)
  have wd : ρ.fst.withDensity d=σ.fst :=
    (withDensity_congr_ae hd).trans (Measure.withDensity_rnDeriv_eq _ _ hS.absolutelyContinuous)
  have we : ρ.fst.withDensity e=τ.fst :=
    (withDensity_congr_ae he).trans (Measure.withDensity_rnDeriv_eq _ _ hT.absolutelyContinuous)
  let K (a : A) : Measure Y := d a • conditionalStandard σ a+e a • conditionalStandard τ a
  have hfK (a : A) : IsFiniteMeasure (K a) := by
    refine ⟨?_⟩
    change (d a • conditionalStandard σ a + e a • conditionalStandard τ a) univ < ∞
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact (ENNReal.add_ne_top.mpr ⟨((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne,
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne⟩).lt_top
  have mK : Measurable K := by
    apply Measure.measurable_measure.2
    intro B hB
    change Measurable (fun a => (d a • conditionalStandard σ a+e a • conditionalStandard τ a) B)
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact (md.mul ((Measure.measurable_coe hB).comp (measurable_conditionalStandard σ))).add
      (me.mul ((Measure.measurable_coe hB).comp (measurable_conditionalStandard τ)))
  have hEq : ∀ᵐ a ∂ρ.fst, conditionalStandard ρ a=K a := by
    apply conditionalStandard_eq_of_rect ρ mK
    intro B C hB hC
    change (∫⁻ a in B, (d a • conditionalStandard σ a+e a • conditionalStandard τ a) C ∂ρ.fst)
      = ρ (B×ˢ C)
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    have hmσ : Measurable (fun a => conditionalStandard σ a C) :=
      (Measure.measurable_coe hC).comp (measurable_conditionalStandard σ)
    have hmτ : Measurable (fun a => conditionalStandard τ a C) :=
      (Measure.measurable_coe hC).comp (measurable_conditionalStandard τ)
    have hmD : Measurable (fun a => d a * conditionalStandard σ a C) := md.mul hmσ
    rw [lintegral_add_left hmD]
    change (∫⁻ a in B, (d * (fun a => conditionalStandard σ a C)) a ∂ρ.fst)+
      (∫⁻ a in B, (e * (fun a => conditionalStandard τ a C)) a ∂ρ.fst)=ρ (B×ˢ C)
    rw [← setLIntegral_withDensity_eq_setLIntegral_mul ρ.fst md hmσ hB,
      ← setLIntegral_withDensity_eq_setLIntegral_mul ρ.fst me hmτ hB,wd,we,
      conditionalStandard_rect σ hB hC,conditionalStandard_rect τ hB hC]
    rw [← Measure.add_apply,hb]
  filter_upwards [hd,hEq] with a ha hb'
  rw [← ha,hb']
  exact Measure.le_iff'.mpr (fun A => by rw [Measure.add_apply]; exact le_self_add)

omit [MeasurableEq A] in
/-- A dominated slice carried by the original nonatom flag has truly
diffuse conditional private records, not merely zero unconditioned point masses. -/
theorem nonatom_sublaw_is_conditionally_diffuse
    (ρ σ : Measure (A×Y)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (hLe : σ ≤ ρ)
    (hZero : ∀ᵐ z ∂σ, conditionalStandard ρ z.1 {z.2}=0) :
    ∀ᵐ a ∂σ.fst, NullSingletonClass (conditionalStandard σ a) := by
  have hBase : σ.fst ≪ ρ.fst := (Measure.map_mono hLe (by exact measurable_fst)).absolutelyContinuous
  have hK := hBase.ae_le (conditional_submeasure_scaled_le ρ σ hLe)
  have hP := Measure.rnDeriv_pos hBase
  have hZ : ∀ᵐ z ∂σ.fst ⊗ₘ stdCondKernel σ, conditionalStandard ρ z.1 {z.2}=0 := by
    rwa [← conditionalStandard_compProd σ]
  have hs := (Measure.ae_compProd_iff
    (measurableSet_eq_fun (conditional_point_mass_measurable ρ) measurable_const)).mp hZ
  filter_upwards [hK,hP,hs] with a hA hpos hS
  refine ⟨fun y => ?_⟩
  by_cases h : conditionalStandard ρ a {y}=0
  · have h0 := Measure.le_iff'.mp hA {y}
    rw [Measure.smul_apply,smul_eq_mul,h] at h0
    exact (mul_eq_zero.mp (le_antisymm h0 bot_le)).resolve_left hpos.ne'
  · have hc : ∀ᵐ x ∂conditionalStandard σ a, x∉({y} : Set Y) :=
      hS.mono fun x hx he => h ((mem_singleton_iff.mp he) ▸ hx)
    simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hc

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem full_record_diffuse_of_diffuse_boundary
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (f : Z → Y) (hf : Measurable f)
    [NullSingletonClass (μ.map f)] : NullSingletonClass μ := by
  refine ⟨fun z => ?_⟩
  apply le_antisymm _ bot_le
  calc
    μ {z} ≤ μ (f ⁻¹' {f z}) := measure_mono (singleton_subset_iff.mpr (mem_preimage.mpr (mem_singleton _)))
    _ = 0 := by rw [← Measure.map_apply hf (measurableSet_singleton _),measure_singleton]

#print axioms nonatom_sublaw_is_conditionally_diffuse
#print axioms full_record_diffuse_of_diffuse_boundary

end SlicedConditional

section SeparatorGlue

open scoped MeasureTheory ProbabilityTheory

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

theorem product_kernel_is_parent_first (κ : Kernel S X) (ℓ : Kernel S Y)
    [IsSFiniteKernel κ] [IsSFiniteKernel ℓ] :
    κ ×ₖ ℓ = κ ⊗ₖ (ℓ.comap Prod.fst measurable_fst) := by
  ext a B hB
  rw [Kernel.prod_apply' _ _ _ hB,Kernel.compProd_apply hB]
  rfl

theorem separator_left_parent_first (m : Measure S) (κ : Kernel S X) (ℓ : Kernel S Y)
    [IsSFiniteKernel κ] [IsSFiniteKernel ℓ] :
    (m ⊗ₘ (κ ×ₖ ℓ)).map (MeasurableEquiv.prodAssoc (α:=S) (β:=X) (γ:=Y)).symm =
        (m ⊗ₘ κ) ⊗ₘ (ℓ.comap Prod.fst measurable_fst) := by
  rw [product_kernel_is_parent_first,Measure.compProd_assoc]

theorem separator_product_swap (m : Measure S) [IsFiniteMeasure m]
    (κ : Kernel S X) (ℓ : Kernel S Y)
    [IsSFiniteKernel κ] [IsSFiniteKernel ℓ] :
    (m ⊗ₘ (κ ×ₖ ℓ)).map (Prod.map id Prod.swap) = m ⊗ₘ (ℓ ×ₖ κ) := by
  have hm : Measurable (Prod.map (id : S → S) (Prod.swap : X×Y → Y×X)) :=
    measurable_id.prodMap measurable_swap
  ext B hB
  rw [Measure.map_apply hm hB,Measure.compProd_apply (hm hB),Measure.compProd_apply hB]
  apply lintegral_congr
  intro a
  change (κ ×ₖ ℓ) a (Prod.swap ⁻¹' (Prod.mk a ⁻¹' B)) = (ℓ ×ₖ κ) a (Prod.mk a ⁻¹' B)
  rw [← Kernel.map_apply' _ measurable_swap _ (measurable_prodMk_left hB),Kernel.map_prod_swap]

/-- The exact same physical joint sublaw is obtained with either parent
clique first, and both original prescribed clique marginals are recovered. -/
theorem separator_two_clique_canonical_glue
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (L : Measure (S×X)) (R : Measure (S×Y))
    [IsFiniteMeasure L] [IsFiniteMeasure R] (hs : L.fst = R.fst) :
    let Q := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
    Q.map (fun z : S×(X×Y) => (z.1,z.2.1)) = L ∧
    Q.map (fun z : S×(X×Y) => (z.1,z.2.2)) = R ∧
    Q.map (fun z : S×(X×Y) => ((z.1,z.2.1),z.2.2)) =
      L ⊗ₘ ((stdCondKernel R).comap Prod.fst measurable_fst) ∧
    Q.map (fun z : S×(X×Y) => ((z.1,z.2.2),z.2.1)) =
      R ⊗ₘ ((stdCondKernel L).comap Prod.fst measurable_fst) := by
  let κ := stdCondKernel L
  let ℓ := stdCondKernel R
  let Q := L.fst ⊗ₘ (κ ×ₖ ℓ)
  let a : S×(X×Y) ≃ᵐ ((S×X)×Y) := MeasurableEquiv.prodAssoc.symm
  let b : S×(Y×X) ≃ᵐ ((S×Y)×X) := MeasurableEquiv.prodAssoc.symm
  let c : S×(X×Y) → S×(Y×X) := Prod.map id Prod.swap
  have mc : Measurable c := measurable_id.prodMap measurable_swap
  have ha : Q.map a = L ⊗ₘ (ℓ.comap Prod.fst measurable_fst) :=
    (separator_left_parent_first L.fst κ ℓ).trans (congrArg
      (fun M : Measure (S×X) => M ⊗ₘ (ℓ.comap Prod.fst measurable_fst))
      (conditionalStandard_compProd L).symm)
  have hb : Q.map (b ∘ c) = R ⊗ₘ (κ.comap Prod.fst measurable_fst) := by
    rw [← Measure.map_map b.measurable mc,show Q.map c = L.fst ⊗ₘ (ℓ ×ₖ κ)
      from separator_product_swap L.fst κ ℓ,hs]
    exact (separator_left_parent_first R.fst ℓ κ).trans (congrArg
      (fun M : Measure (S×Y) => M ⊗ₘ (κ.comap Prod.fst measurable_fst))
      (conditionalStandard_compProd R).symm)
  change Q.map (Prod.fst ∘ a)=L ∧ Q.map (Prod.fst ∘ (b ∘ c))=R ∧ _ ∧ _
  refine ⟨?_,?_,ha,hb⟩
  · rw [← Measure.map_map measurable_fst a.measurable,ha]
    exact Measure.fst_compProd _ _
  · rw [← Measure.map_map measurable_fst (b.measurable.comp mc),hb]
    exact Measure.fst_compProd _ _

#print axioms separator_two_clique_canonical_glue

end SeparatorGlue

section ExactLocalRN

open scoped MeasureTheory ProbabilityTheory

variable {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]

/-- The exact conditional derivative identity for a dominated physical
clique sublaw, tested on a single common conull set of separators. -/
theorem conditional_submeasure_RN_identity
    (ρ σ : Measure (S×Y)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (hAC : σ ≪ ρ) :
    ∀ᵐ s ∂ρ.fst, (σ.fst.rnDeriv ρ.fst s) • conditionalStandard σ s =
      (conditionalStandard ρ s).withDensity (fun y => σ.rnDeriv ρ (s,y)) := by
  have hf : σ.fst ≪ ρ.fst := hAC.map measurable_fst
  let d := σ.fst.rnDeriv ρ.fst
  let D := σ.rnDeriv ρ
  have md : Measurable d := Measure.measurable_rnDeriv _ _
  have mD : Measurable D := Measure.measurable_rnDeriv _ _
  have wd : ρ.fst.withDensity d = σ.fst :=
    Measure.withDensity_rnDeriv_eq _ _ hf
  have wD : ρ.withDensity D = σ :=
    Measure.withDensity_rnDeriv_eq _ _ hAC
  let C (n : Finset ℕ) : Set Y := ⋂ i ∈ n, MeasurableSpace.natGeneratingSequence Y i
  have hC (n : Finset ℕ) : MeasurableSet (C n) :=
    MeasurableSet.biInter n.countable_toSet fun i _ =>
      MeasurableSpace.measurableSet_natGeneratingSequence (α := Y) i
  have htest (n : Finset ℕ) : ∀ᵐ s ∂ρ.fst, d s*conditionalStandard σ s (C n) =
        ∫⁻ y in C n, D (s,y) ∂conditionalStandard ρ s := by
    have hL : Measurable (fun s => conditionalStandard σ s (C n)) :=
      (Measure.measurable_coe (hC n)).comp (measurable_conditionalStandard σ)
    have hR : Measurable (fun s => ∫⁻ y in C n, D (s,y) ∂conditionalStandard ρ s) := by
      have hN := (mD.indicator ((MeasurableSet.univ : MeasurableSet (univ : Set S)).prod (hC n))).lintegral_kernel_prod_right'
        (κ := stdCondKernel ρ)
      convert hN using 1
      funext s
      rw [← lintegral_indicator (hC n)]
      apply lintegral_congr
      intro y
      by_cases hy : y∈C n <;> simp [hy]
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (md.mul hL) hR
    intro B hB _
    change (∫⁻ s in B,(d * (fun s => conditionalStandard σ s (C n))) s ∂ρ.fst)=_
    rw [← setLIntegral_withDensity_eq_setLIntegral_mul ρ.fst md hL hB,wd,
      conditionalStandard_rect σ hB (hC n)]
    change σ (B ×ˢ C n) = ∫⁻ s in B, ∫⁻ y in C n, D (s,y) ∂stdCondKernel ρ s ∂ρ.fst
    rw [← Measure.setLIntegral_compProd (κ := stdCondKernel ρ) mD hB (hC n),
      ← conditionalStandard_compProd ρ,← withDensity_apply _ (hB.prod (hC n)),wD]
  filter_upwards [ae_all_iff.2 htest,Measure.rnDeriv_ne_top σ.fst ρ.fst] with s hs hfinite
  have : IsFiniteMeasure (d s • conditionalStandard σ s) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact hfinite.lt_top
  apply visibleCode_detects_finiteMeasure
  funext n
  change (d s • conditionalStandard σ s) (C n) =
    ((conditionalStandard ρ s).withDensity (fun y => D (s,y))) (C n)
  simpa only [Measure.smul_apply,smul_eq_mul,withDensity_apply _ (hC n)] using hs n

#print axioms conditional_submeasure_RN_identity

end ExactLocalRN

section TwoCliqueResidualRN

open scoped MeasureTheory ProbabilityTheory

variable {S X Y : Type*} [MeasurableSpace S]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Joint physical residual derivative in the two-clique join, exactly
the product of clique derivatives divided by the separator derivative. -/
theorem separator_residual_withDensity
    (L L' : Measure (S×X)) (R R' : Measure (S×Y))
    [IsFiniteMeasure L] [IsFiniteMeasure L'] [IsFiniteMeasure R] [IsFiniteMeasure R']
    (hM : L.fst=R.fst) (hM' : L'.fst=R'.fst) (hL : L'≪L) (hR : R'≪R) :
    let P := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
    let Q := L'.fst ⊗ₘ (stdCondKernel L' ×ₖ stdCondKernel R')
    let d (z : S×(X×Y)) :=
      L'.rnDeriv L (z.1,z.2.1)*R'.rnDeriv R (z.1,z.2.2) / L'.fst.rnDeriv L.fst z.1
    Measurable d ∧ Q=P.withDensity d := by
  let a := L'.rnDeriv L
  let b := R'.rnDeriv R
  let c := L'.fst.rnDeriv L.fst
  let d (z : S×(X×Y)) := a (z.1,z.2.1)*b (z.1,z.2.2)/c z.1
  let K := stdCondKernel L ×ₖ stdCondKernel R
  let K' := stdCondKernel L' ×ₖ stdCondKernel R'
  have ma : Measurable a := Measure.measurable_rnDeriv _ _
  have mb : Measurable b := Measure.measurable_rnDeriv _ _
  have mc : Measurable c := Measure.measurable_rnDeriv _ _
  have md : Measurable d := (ma.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).mul (mb.comp (measurable_fst.prodMk
    (measurable_snd.comp measurable_snd))) |>.div (mc.comp measurable_fst)
  refine ⟨md,?_⟩
  change L'.fst ⊗ₘ K' = (L.fst ⊗ₘ K).withDensity d
  have hc : L.fst.withDensity c=L'.fst :=
    Measure.withDensity_rnDeriv_eq _ _ (hL.map measurable_fst)
  have hr := conditional_submeasure_RN_identity R R' hR
  rw [← hM,← hM'] at hr
  have hl := conditional_submeasure_RN_identity L L' hL
  ext A hA
  rw [Measure.compProd_apply hA,← hc,lintegral_withDensity_eq_lintegral_mul _ mc
    (Kernel.measurable_kernel_prodMk_left hA),withDensity_apply _ hA,←lintegral_indicator hA,
    Measure.lintegral_compProd (md.indicator hA)]
  apply lintegral_congr_ae
  filter_upwards [hl,hr,Measure.rnDeriv_ne_top L'.fst L.fst] with s hl' hr' ht
  let B := Prod.mk s ⁻¹' A
  have hB : MeasurableSet B := measurable_prodMk_left hA
  have hRow : (K s).withDensity (fun y => a (s,y.1)*b (s,y.2)) =
      (c s*c s) • K' s := by
    change (((stdCondKernel L ×ₖ stdCondKernel R) s).withDensity
      (fun y : X×Y => a (s,y.1)*b (s,y.2))) =
      (c s*c s) • (stdCondKernel L' ×ₖ stdCondKernel R') s
    rw [Kernel.prod_apply,Kernel.prod_apply]
    change ((conditionalStandard L s).prod (conditionalStandard R s)).withDensity
      (fun y : X×Y => a (s,y.1)*b (s,y.2)) =
      (c s*c s) • (conditionalStandard L' s).prod (conditionalStandard R' s)
    have msa : Measurable (fun x => a (s,x)) := ma.comp measurable_prodMk_left
    have msb : Measurable (fun y => b (s,y)) := mb.comp measurable_prodMk_left
    rw [← prod_withDensity msa msb]
    change ((conditionalStandard L s).withDensity (fun x => a (s,x))).prod
      ((conditionalStandard R s).withDensity (fun y => b (s,y))) =
      (c s*c s) • (conditionalStandard L' s).prod (conditionalStandard R' s)
    rw [← hl',← hr',Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  have hf : Measurable (fun y : X×Y => a (s,y.1)*b (s,y.2)) :=
    (ma.comp (measurable_prodMk_left.comp measurable_fst)).mul
      (mb.comp (measurable_prodMk_left.comp measurable_snd))
  have hscale : (c s*c s)*(c s)⁻¹=c s := by
    by_cases hz : c s=0
    · simp [hz]
    · rw [mul_assoc,ENNReal.mul_inv_cancel hz ht,mul_one]
  have he : (K s).withDensity (fun y => d (s,y)) = c s • K' s := by
    have he' := withDensity_mul (K s) hf (measurable_const : Measurable (fun _ : X×Y => (c s)⁻¹))
    change (K s).withDensity (fun y : X×Y => d (s,y)) =
      ((K s).withDensity (fun y : X×Y => a (s,y.1)*b (s,y.2))).withDensity (fun _ => (c s)⁻¹) at he'
    rw [he',hRow,withDensity_const,smul_smul,mul_comm (c s)⁻¹,hscale]
  change c s * K' s B = ∫⁻ y, A.indicator d (s,y) ∂K s
  have hI : (fun y => A.indicator d (s,y)) = B.indicator (fun y => d (s,y)) := by
    funext y
    by_cases h : (s,y)∈A
    · exact (indicator_of_mem h d).trans (indicator_of_mem h _).symm
    · exact (indicator_of_notMem h d).trans (indicator_of_notMem h _).symm
  rw [hI,lintegral_indicator hB,← withDensity_apply _ hB,he,Measure.smul_apply,smul_eq_mul]

#print axioms separator_residual_withDensity

end TwoCliqueResidualRN

section PhysicalScreen

variable {S H Y : Type*} [MeasurableSpace S] [MeasurableEq S]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

omit [MeasurableEq S] in
/-- The actual next physical history, after dropping the repeated
separator in the symmetric two-clique join. -/
theorem parent_attach_physical_join
    (P : Measure H) [IsFiniteMeasure P] (sep : H→S) (msep : Measurable sep)
    (R : Measure (S×Y)) [IsFiniteMeasure R] (h : P.map sep=R.fst) :
    let L := observationLaw P sep
    let J := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
    let drop (z : S×(H×Y)) := z.2
    J.map drop=P ⊗ₘ (stdCondKernel R).comap sep msep := by
  let L := observationLaw P sep
  let J := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
  let A (z : S×(H×Y)) : (S×H)×Y := ((z.1,z.2.1),z.2.2)
  let D (z : (S×H)×Y) : H×Y := (z.1.2,z.2)
  have mA : Measurable A := (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have mD : Measurable D := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hL : L.fst=R.fst := (observationLaw_fst P msep).trans h
  change J.map (D ∘ A)=_
  rw [← Measure.map_map mD mA,(separator_two_clique_canonical_glue L R hL).2.2.1]
  ext B hB
  rw [Measure.map_apply mD hB,Measure.compProd_apply (mD hB),Measure.compProd_apply hB]
  have hF : Measurable (fun x : S×H =>
      ((stdCondKernel R).comap Prod.fst measurable_fst) x (Prod.mk x ⁻¹' (D ⁻¹' B))) :=
    Kernel.measurable_kernel_prodMk_left (mD hB)
  have e : Measurable (fun x : H => (sep x,x)) := msep.prodMk measurable_id
  have eL : L=P.map (fun x : H => (sep x,x)) := rfl
  rw [eL]
  rw [lintegral_map hF e]
  apply lintegral_congr
  intro x
  rfl
/-- The duplicated separator is almost surely the prescribed measurable
read of the physical history, not a new stochastic coordinate. -/
theorem physical_join_separator_graph
    (P : Measure H) [IsFiniteMeasure P] (sep : H→S) (msep : Measurable sep)
    (R : Measure (S×Y)) [IsFiniteMeasure R] (h : P.map sep=R.fst) :
    let L := observationLaw P sep
    let J := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
    ∀ᵐ z ∂J, z.1=sep z.2.1 := by
  let L := observationLaw P sep
  let J := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
  let a (z : S×(H×Y)) : S×H := (z.1,z.2.1)
  have ma : Measurable a := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hL : L.fst=R.fst := (observationLaw_fst P msep).trans h
  have hj : J.map a=L := (separator_two_clique_canonical_glue L R hL).1
  have h' : ∀ᵐ z ∂J.map a, z.1 = sep z.2 := by
    rw [hj,show L=P.map (fun x : H => (sep x,x)) from rfl]
    exact (ae_map_iff (msep.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (msep.comp measurable_snd))).2
        (Eventually.of_forall (fun _ => rfl))
  exact ae_of_ae_map ma.aemeasurable h'

omit [MeasurableEq S] [StandardBorelSpace H] [Nonempty H] [StandardBorelSpace Y] [Nonempty Y] in
/-- Independent fresh-coordinate attachments commute, including the
actual history and both physical coordinates, under the explicit swap. -/
theorem independent_attachment_commutes
    (P : Measure S) [IsFiniteMeasure P]
    (κ : Kernel S H) (ℓ : Kernel S Y)
    [IsSFiniteKernel κ] [IsSFiniteKernel ℓ] :
    let F (z : (S×H)×Y) : (S×Y)×H := ((z.1.1,z.2),z.1.2)
    ((P ⊗ₘ κ) ⊗ₘ ℓ.comap Prod.fst measurable_fst).map F =
      (P ⊗ₘ ℓ) ⊗ₘ κ.comap Prod.fst measurable_fst := by
  let a : S×(H×Y) ≃ᵐ (S×H)×Y := MeasurableEquiv.prodAssoc.symm
  let b : S×(Y×H) ≃ᵐ (S×Y)×H := MeasurableEquiv.prodAssoc.symm
  let c : S×(H×Y)→S×(Y×H) := Prod.map id Prod.swap
  have mc : Measurable c := measurable_id.prodMap measurable_swap
  let F (z : (S×H)×Y) : (S×Y)×H := ((z.1.1,z.2),z.1.2)
  have mF : Measurable F := (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst))
  change ((P ⊗ₘ κ) ⊗ₘ ℓ.comap Prod.fst measurable_fst).map F = _
  rw [← separator_left_parent_first P κ ℓ,Measure.map_map mF a.measurable]
  change (P ⊗ₘ (κ ×ₖ ℓ)).map (b ∘ c) = _
  rw [← Measure.map_map b.measurable mc,separator_product_swap P κ ℓ]
  exact separator_left_parent_first P ℓ κ

#print axioms parent_attach_physical_join
#print axioms physical_join_separator_graph
#print axioms independent_attachment_commutes

end PhysicalScreen

section CoordinateGlue

variable {V : Type*} {X : V→Type*} [∀ v, MeasurableSpace (X v)]

abbrev CoordinateRecord (U : Set V) (X : V→Type*) := ∀ v : U, X v.1

def restrictRecord {A B : Set V} (h : B ⊆ A) :
    CoordinateRecord A X → CoordinateRecord B X := fun x v => x ⟨v.1,h v.2⟩

theorem measurable_restrictRecord {A B : Set V} (h : B ⊆ A) :
    Measurable (restrictRecord (X := X) h) :=
  measurable_pi_iff.2 (fun v => measurable_pi_apply (⟨v.1,h v.2⟩ : A))

/-- A disjoint coordinate split is literally a measurable equivalence
with both coordinate restrictions as its projections. -/
noncomputable def splitCoordinateRecord {U A B : Set V}
    (hA : A⊆U) (hB : B⊆U) (hc : U⊆A∪B) (hd : Disjoint A B) :
    CoordinateRecord U X ≃ᵐ CoordinateRecord A X × CoordinateRecord B X := by
  classical
  let inv (z : CoordinateRecord A X × CoordinateRecord B X) (v : U) : X v.1 :=
    if h : v.1∈A then z.1 ⟨v.1,h⟩ else z.2 ⟨v.1,(hc v.2).resolve_left h⟩
  refine
    { toFun := fun z => (restrictRecord hA z,restrictRecord hB z)
      invFun := inv
      left_inv := ?_
      right_inv := ?_
      measurable_toFun := (measurable_restrictRecord hA).prodMk (measurable_restrictRecord hB)
      measurable_invFun := ?_ }
  · intro z
    funext v
    by_cases hv : v.1∈A <;> simp [inv,restrictRecord,hv]
  · intro z
    apply Prod.ext
    · funext v
      simp [inv,restrictRecord,v.2]
    · funext v
      have hv : v.1∉A := fun ha => (Set.disjoint_left.mp hd) ha v.2
      simp [inv,restrictRecord,hv]
  · apply measurable_pi_iff.2
    intro v
    change Measurable (fun z => inv z v)
    by_cases h : v.1∈A
    · have hm : Measurable (fun z : CoordinateRecord A X × CoordinateRecord B X => z.1 ⟨v.1,h⟩) :=
        (measurable_pi_apply (⟨v.1,h⟩ : A)).comp measurable_fst
      simpa only [inv,dite_eq_left h] using hm
    · have hm : Measurable (fun z : CoordinateRecord A X × CoordinateRecord B X =>
          z.2 ⟨v.1,(hc v.2).resolve_left h⟩) :=
        (measurable_pi_apply (⟨v.1,(hc v.2).resolve_left h⟩ : B)).comp measurable_snd
      simpa only [inv,dite_eq_right h] using hm

@[simp] lemma splitCoordinateRecord_fst {U A B : Set V}
    (hA : A⊆U) (hB : B⊆U) (hc : U⊆A∪B) (hd : Disjoint A B) (x : CoordinateRecord U X) :
    (splitCoordinateRecord hA hB hc hd x).1=restrictRecord hA x := by simp [splitCoordinateRecord]

@[simp] lemma splitCoordinateRecord_snd {U A B : Set V}
    (hA : A⊆U) (hB : B⊆U) (hc : U⊆A∪B) (hd : Disjoint A B) (x : CoordinateRecord U X) :
    (splitCoordinateRecord hA hB hc hd x).2=restrictRecord hB x := by simp [splitCoordinateRecord]

open scoped MeasureTheory ProbabilityTheory

variable [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

/-- One exact finite junction glue on an actual union of possibly
overlapping coordinate sets. The masses need not be probabilities. -/
theorem coordinate_two_clique_glue {A B : Set V}
    (Lmeasure : Measure (CoordinateRecord A X)) [IsFiniteMeasure Lmeasure]
    (μ : Measure (CoordinateRecord B X)) [IsFiniteMeasure μ]
    (h : Lmeasure.map (restrictRecord (inter_subset_left : A∩B ⊆ A)) =
      μ.map (restrictRecord (inter_subset_right : A∩B ⊆ B))) :
    ∃ ν : Measure (CoordinateRecord (A∪B) X), IsFiniteMeasure ν ∧
      ν.map (restrictRecord subset_union_left)=Lmeasure ∧ ν.map (restrictRecord subset_union_right)=μ := by
  let O := A∩B
  let L := A\B
  let R := B\A
  have hL : L⊆A := sdiff_subset
  have hR : R⊆B := sdiff_subset
  have hAL : A⊆O∪L := by
    intro v hv
    by_cases hb : v∈B
    · exact Or.inl ⟨hv,hb⟩
    · exact Or.inr ⟨hv,hb⟩
  have hBR : B⊆O∪R := fun v hv => by
    by_cases ha : v∈A
    · exact Or.inl ⟨ha,hv⟩
    · exact Or.inr ⟨hv,ha⟩
  have hoL : Disjoint O L := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁.2)
  have hoR : Disjoint O R := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁.1)
  have hd : Disjoint A R := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁)
  have hU : A∪B ⊆ A∪R := by
    intro v hv
    obtain ha | hb := hv
    · exact Or.inl ha
    · by_cases ha : v∈A
      · exact Or.inl ha
      · exact Or.inr ⟨hb,ha⟩
  let a := splitCoordinateRecord (X := X) (inter_subset_left : O⊆A) hL hAL hoL
  let b := splitCoordinateRecord (X := X) (inter_subset_right : O⊆B) hR hBR hoR
  let u := splitCoordinateRecord (X := X) (subset_union_left : A⊆A∪B)
    (hR.trans subset_union_right) hU hd
  let e : CoordinateRecord (A∪B) X ≃ᵐ CoordinateRecord O X ×
      (CoordinateRecord L X × CoordinateRecord R X) :=
    u.trans ((a.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc)
  let Lmeasure' := Lmeasure.map a
  let μ' := μ.map b
  have hh : Lmeasure'.fst=μ'.fst := by
    change (Lmeasure.map a).map Prod.fst=(μ.map b).map Prod.fst
    rw [Measure.map_map measurable_fst a.measurable,Measure.map_map measurable_fst b.measurable]
    exact h
  let J := Lmeasure'.fst ⊗ₘ (stdCondKernel Lmeasure' ×ₖ stdCondKernel μ')
  let ν := J.map e.symm
  have hj := separator_two_clique_canonical_glue Lmeasure' μ' hh
  have ef : (restrictRecord (X := X) (subset_union_left : A⊆A∪B)) ∘ e.symm =
      a.symm ∘ (fun z : CoordinateRecord O X × (CoordinateRecord L X × CoordinateRecord R X) => (z.1,z.2.1)) := by
    funext z
    apply a.injective
    have ee : e (e.symm z)=z := e.apply_symm_apply z
    change (a ((u (e.symm z)).1))=a (a.symm (z.1,z.2.1))
    rw [a.apply_symm_apply]
    exact congrArg (fun y => (y.1,y.2.1)) ee
  have eg : (restrictRecord (X := X) (subset_union_right : B⊆A∪B)) ∘ e.symm =
      b.symm ∘ (fun z : CoordinateRecord O X × (CoordinateRecord L X × CoordinateRecord R X) => (z.1,z.2.2)) := by
    funext z
    apply b.injective
    apply Prod.ext
    · change restrictRecord (X := X) (inter_subset_left : O⊆A)
        (restrictRecord (X := X) (subset_union_left : A⊆A∪B) (e.symm z)) = _
      change (a ((u (e.symm z)).1)).1 = _
      have ee : ((MeasurableEquiv.prodAssoc (α:=CoordinateRecord O X) (β:=CoordinateRecord L X)
          (γ:=CoordinateRecord R X)) ((a.prodCongr (MeasurableEquiv.refl _)) (u (e.symm z)))) = z :=
        e.apply_symm_apply z
      exact (congrArg Prod.fst ee).trans (congrArg Prod.fst (b.apply_symm_apply (z.1,z.2.2))).symm
    · change (u (e.symm z)).2 = _
      have ee : ((MeasurableEquiv.prodAssoc (α:=CoordinateRecord O X) (β:=CoordinateRecord L X)
          (γ:=CoordinateRecord R X)) ((a.prodCongr (MeasurableEquiv.refl _)) (u (e.symm z)))) = z :=
        e.apply_symm_apply z
      exact (congrArg (fun y => y.2.2) ee).trans
        (congrArg Prod.snd (b.apply_symm_apply (z.1,z.2.2))).symm
  have mF : Measurable (fun z : CoordinateRecord O X × (CoordinateRecord L X × CoordinateRecord R X) =>
      (z.1,z.2.1)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have mG : Measurable (fun z : CoordinateRecord O X × (CoordinateRecord L X × CoordinateRecord R X) =>
      (z.1,z.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine ⟨ν,inferInstance,?_,?_⟩
  · change (J.map e.symm).map (restrictRecord subset_union_left)=Lmeasure
    rw [Measure.map_map (measurable_restrictRecord _) e.symm.measurable,ef,
      ← Measure.map_map a.symm.measurable mF,hj.1]
    exact MeasurableEquiv.map_symm_map a
  · change (J.map e.symm).map (restrictRecord subset_union_right)=μ
    rw [Measure.map_map (measurable_restrictRecord _) e.symm.measurable,eg,
      ← Measure.map_map b.symm.measurable mG,hj.2.1]
    exact MeasurableEquiv.map_symm_map b

#print axioms coordinate_two_clique_glue

def finiteCliqueHead (C : ℕ→Set V) : ℕ→Set V
  | 0 => C 0
  | n+1 => finiteCliqueHead C n ∪ C (n+1)

omit [Countable V] in
theorem clique_subset_finiteHead (C : ℕ→Set V) {i n : ℕ} (h : i≤n) :
    C i ⊆ finiteCliqueHead C n := by
  induction n with
  | zero =>
    have e : i=0 := Nat.eq_zero_of_le_zero h
    subst i
    exact subset_rfl
  | succ n ih =>
    obtain eq | lt := eq_or_lt_of_le h
    · subst i
      exact subset_union_right
    · exact (ih (Nat.le_of_lt_succ lt)).trans subset_union_left

omit [∀ v, MeasurableSpace (X v)] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem restrictRecord_compose {A B D : Set V} (h : B⊆A) (k : D⊆B) :
    restrictRecord (X := X) k ∘ restrictRecord h = restrictRecord (k.trans h) := by
  funext x v
  simp only [Function.comp_apply,restrictRecord]

/-- Canonical-compatible gluing exists along every actual parent-first
coordinate order, including arbitrary finite subprobability budgets.
The overlap condition is a literal inclusion of coordinate sets. -/
theorem finite_parent_first_physical_completion
    (C : ℕ→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] (p : ℕ→ℕ) (hp : ∀ n, p n≤n)
    (hov : ∀ n, finiteCliqueHead C n ∩ C (n+1) ⊆ C (p n))
    (hSep : ∀ n, (μ (p n)).map (restrictRecord (hov n)) =
      (μ (n+1)).map (restrictRecord (inter_subset_right : finiteCliqueHead C n ∩ C (n+1) ⊆ C (n+1)))) :
    ∀ n, ∃ ν : Measure (CoordinateRecord (finiteCliqueHead C n) X), IsFiniteMeasure ν ∧
      ∀ i (hi : i≤n), ν.map (restrictRecord (clique_subset_finiteHead C hi))=μ i := by
  intro n
  induction n with
  | zero =>
    refine ⟨μ 0,(show IsFiniteMeasure (μ 0) from inferInstance),fun i hi => ?_⟩
    have e : i=0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact Measure.map_id
  | succ n ih =>
    obtain ⟨ν,hFin,hν⟩ := ih
    have h : ν.map (restrictRecord (inter_subset_left : finiteCliqueHead C n ∩ C (n+1) ⊆ finiteCliqueHead C n)) =
        (μ (n+1)).map (restrictRecord inter_subset_right) := by
      rw [← hSep n,← hν (p n) (hp n),Measure.map_map (measurable_restrictRecord _)
        (measurable_restrictRecord _),restrictRecord_compose]
    obtain ⟨ω,hW,hl,hr⟩ := coordinate_two_clique_glue ν (μ (n+1)) h
    refine ⟨ω,hW,fun i hi => ?_⟩
    obtain eq | lt := eq_or_lt_of_le hi
    · subst i
      exact hr
    · rw [← hν i (Nat.le_of_lt_succ lt),← hl,
        Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
      rfl

#print axioms finite_parent_first_physical_completion

/-- Two overlapping coordinate records can be assembled measurably.
On matching overlaps both original records are recovered exactly. -/
noncomputable def mergeCoordinateRecords {A B : Set V}
    (z : CoordinateRecord A X × CoordinateRecord B X) : CoordinateRecord (A∪B) X :=
  fun v => if h : v.1∈A then z.1 ⟨v.1,h⟩ else z.2 ⟨v.1,v.2.resolve_left h⟩

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem mergeCoordinateRecords_measurable {A B : Set V} :
    Measurable (mergeCoordinateRecords (X := X) (A := A) (B := B)) := by
  apply measurable_pi_iff.2
  intro v
  by_cases h : v.1∈A
  · have hm : Measurable (fun z : CoordinateRecord A X × CoordinateRecord B X =>
        z.1 ⟨v.1,h⟩) := (measurable_pi_apply (⟨v.1,h⟩ : A)).comp measurable_fst
    simpa only [mergeCoordinateRecords,dite_eq_left h] using hm
  · have hm : Measurable (fun z : CoordinateRecord A X × CoordinateRecord B X =>
        z.2 ⟨v.1,v.2.resolve_left h⟩) := (measurable_pi_apply (⟨v.1,v.2.resolve_left h⟩ : B)).comp measurable_snd
    simpa only [mergeCoordinateRecords,dite_eq_right h] using hm

omit [∀ v, MeasurableSpace (X v)] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem mergeCoordinateRecords_left {A B : Set V}
    (z : CoordinateRecord A X × CoordinateRecord B X) :
    restrictRecord (subset_union_left : A⊆A∪B) (mergeCoordinateRecords z)=z.1 := by
  funext v
  simp [restrictRecord,mergeCoordinateRecords,v.2]

omit [∀ v, MeasurableSpace (X v)] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem mergeCoordinateRecords_right {A B : Set V}
    (z : CoordinateRecord A X × CoordinateRecord B X)
    (hx : restrictRecord (inter_subset_left : A∩B⊆A) z.1 =
      restrictRecord (inter_subset_right : A∩B⊆B) z.2) :
    restrictRecord (subset_union_right : B⊆A∪B) (mergeCoordinateRecords z)=z.2 := by
  classical
  funext v
  by_cases ha : v.1∈A
  · have h := congrFun hx (⟨v.1,⟨ha,v.2⟩⟩ : ↥(A∩B : Set V))
    simpa only [restrictRecord,mergeCoordinateRecords,dite_eq_left ha] using h
  · simp [restrictRecord,mergeCoordinateRecords,ha]

/-- The calibrated phase lives on the original coordinate union, retains
each entire side law, and is read by the same Borel test at every phase. -/
theorem coordinate_branch_phase_bank {A B : Set V}
    (μ : Measure (CoordinateRecord A X)) [IsFiniteMeasure μ]
    (ν : Measure (CoordinateRecord B X)) [IsFiniteMeasure ν]
    (h : μ.map (restrictRecord (inter_subset_left : A∩B⊆A)) =
      ν.map (restrictRecord (inter_subset_right : A∩B⊆B)))
    (hA : ∀ᵐ u ∂μ.map (restrictRecord (inter_subset_left : A∩B⊆A)),
      NullSingletonClass (conditionalStandard (observationLaw μ (restrictRecord (inter_subset_left : A∩B⊆A))) u))
    (hB : ∀ᵐ u ∂ν.map (restrictRecord (inter_subset_right : A∩B⊆B)),
      NullSingletonClass (conditionalStandard (observationLaw ν (restrictRecord (inter_subset_right : A∩B⊆B))) u)) :
    ∃ Θ : CoordinateRecord (A∪B) X→Stream, ∃ γ : Stream→Measure (CoordinateRecord (A∪B) X),
      Measurable Θ ∧ Measurable γ ∧ ∀ t,
        (γ t).map (restrictRecord subset_union_left)=μ ∧ (γ t).map (restrictRecord subset_union_right)=ν ∧
        ∀ᵐ z ∂γ t, Θ z=t := by
  let a := restrictRecord (X := X) (subset_union_left : A⊆A∪B)
  let b := restrictRecord (X := X) (subset_union_right : B⊆A∪B)
  let G := mergeCoordinateRecords (X := X) (A := A) (B := B)
  have ma : Measurable a := measurable_restrictRecord _
  have mb : Measurable b := measurable_restrictRecord _
  have mG : Measurable G := mergeCoordinateRecords_measurable
  obtain ⟨read,bank,mr,mbank,hbank⟩ := two_diffuse_branch_phase_bank μ ν
    (restrictRecord inter_subset_left) (restrictRecord inter_subset_right)
    (measurable_restrictRecord _) (measurable_restrictRecord _) h hA hB
  refine ⟨fun z => read (a z,b z),fun t => (bank t).map G,
    mr.comp (ma.prodMk mb),(Measure.measurable_map G mG).comp mbank,?_⟩
  intro t
  have h1 : a ∘ G =ᵐ[bank t] Prod.fst := Eventually.of_forall mergeCoordinateRecords_left
  have h2 : b ∘ G =ᵐ[bank t] Prod.snd :=
    (hbank t).2.2.mono (fun z hz => mergeCoordinateRecords_right z hz.1)
  refine ⟨?_,?_,?_⟩
  · change ((bank t).map G).map a=μ
    rw [Measure.map_map ma mG,Measure.map_congr h1]
    exact (hbank t).1
  · change ((bank t).map G).map b=ν
    rw [Measure.map_map mb mG,Measure.map_congr h2]
    exact (hbank t).2.1
  · exact (ae_map_iff mG.aemeasurable
      (measurableSet_eq_fun (mr.comp (ma.prodMk mb)) measurable_const)).2 (by
        filter_upwards [h1,h2,(hbank t).2.2] with z h1z h2z hz
        change read (a (G z),b (G z))=t
        rw [show a (G z)=z.1 from h1z,show b (G z)=z.2 from h2z]
        exact hz.2)

#print axioms coordinate_branch_phase_bank

/-- A parent-history attachment has the complete old marginal and the
actual separator-plus-child marginal. -/
theorem parent_screened_attachment_marginals
    {S H Y : Type*} [MeasurableSpace S] [MeasurableSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure H) [IsFiniteMeasure P] (sep : H→S) (ms : Measurable sep)
    (ρ : Measure (S×Y)) [IsFiniteMeasure ρ] (h : P.map sep=ρ.fst) :
    let Q := P ⊗ₘ (stdCondKernel ρ).comap sep ms
    Q.fst=P ∧ Q.map (fun z => (sep z.1,z.2))=ρ := by
  let K := (stdCondKernel ρ).comap sep ms
  let Q := P ⊗ₘ K
  let f (z : H×Y) := (sep z.1,z.2)
  have mf : Measurable f := (ms.comp measurable_fst).prodMk measurable_snd
  refine ⟨Measure.fst_compProd P K,?_⟩
  change Q.map f=ρ
  ext D hD
  rw [Measure.map_apply mf hD,Measure.compProd_apply (mf hD),conditionalStandard_compProd ρ,
    Measure.compProd_apply hD,← h]
  have mm := Kernel.measurable_kernel_prodMk_left (κ := stdCondKernel ρ) hD
  rw [lintegral_map mm ms]
  apply lintegral_congr
  intro x
  rfl

/-- Attaching the boundary clique to a fixed actual middle law exposes
its exact screened boundary projection on the physical union. -/
theorem coordinate_boundary_attach {A B : Set V}
    (P : Measure (CoordinateRecord A X)) [IsFiniteMeasure P]
    (ρ : Measure (CoordinateRecord B X)) [IsFiniteMeasure ρ]
    (h : P.map (restrictRecord (inter_subset_left : A∩B⊆A)) =
      ρ.map (restrictRecord (inter_subset_right : A∩B⊆B))) :
    let s := restrictRecord (X := X) (inter_subset_left : A∩B⊆A)
    let t := restrictRecord (X := X) (inter_subset_right : A∩B⊆B)
    let r := restrictRecord (X := X) (sdiff_subset : B\A⊆B)
    let D := ρ.map (fun z => (t z,r z))
    ∃ P' : Measure (CoordinateRecord (A∪B) X), IsFiniteMeasure P' ∧
      P'.map (restrictRecord subset_union_left)=P ∧
      P'.map (restrictRecord subset_union_right)=ρ ∧
      P'.map (fun z => (restrictRecord subset_union_left z,
        restrictRecord ((sdiff_subset : B\A⊆B).trans subset_union_right) z)) =
        P ⊗ₘ (stdCondKernel D).comap s (measurable_restrictRecord _) := by
  let O := A∩B
  let R := B\A
  let s := restrictRecord (X := X) (inter_subset_left : O⊆A)
  let t := restrictRecord (X := X) (inter_subset_right : O⊆B)
  let r := restrictRecord (X := X) (sdiff_subset : R⊆B)
  have h₁ : B⊆O∪R := by
    intro v hv
    by_cases ha : v∈A
    · exact Or.inl ⟨ha,hv⟩
    · exact Or.inr ⟨hv,ha⟩
  have h₂ : A∪B⊆A∪R := by
    intro v hv
    obtain ha | hb := hv
    · exact Or.inl ha
    · by_cases ha : v∈A
      · exact Or.inl ha
      · exact Or.inr ⟨hb,ha⟩
  let e := splitCoordinateRecord (X := X) (subset_union_left : A⊆A∪B)
    ((sdiff_subset : R⊆B).trans subset_union_right) h₂ (Set.disjoint_left.mpr (fun _ ha hr => hr.2 ha))
  let f := splitCoordinateRecord (X := X) (inter_subset_right : O⊆B)
    (sdiff_subset : R⊆B) h₁ (Set.disjoint_left.mpr (fun _ ho hr => hr.2 ho.1))
  let ρ' := ρ.map f
  have hp : P.map s=ρ'.fst := by
    change P.map s = (ρ.map f).map Prod.fst
    rw [Measure.map_map measurable_fst f.measurable]
    exact h
  let Q := P ⊗ₘ (stdCondKernel ρ').comap s (measurable_restrictRecord _)
  let P' := Q.map e.symm
  let u := restrictRecord (X := X) (subset_union_right : B⊆A∪B)
  have hu : f ∘ u ∘ e.symm = fun z => (s z.1,z.2) := by
    funext z
    have he : e (e.symm z)=z := e.apply_symm_apply z
    change (s (e (e.symm z)).1,(e (e.symm z)).2)=(s z.1,z.2)
    rw [he]
  have hQ := parent_screened_attachment_marginals P s (measurable_restrictRecord _) ρ' hp
  have hh : P'.map e=Q := MeasurableEquiv.map_map_symm e
  refine ⟨P',inferInstance,?_,?_,hh⟩
  · change P'.map (Prod.fst ∘ e)=P
    rw [← Measure.map_map measurable_fst e.measurable,hh]
    exact hQ.1
  · have hr : (P'.map u).map f=ρ.map f := by
      rw [Measure.map_map f.measurable (measurable_restrictRecord _)]
      change (Q.map e.symm).map (f ∘ u)=ρ'
      rw [Measure.map_map (f.measurable.comp (measurable_restrictRecord _)) e.symm.measurable]
      rw [show ((f ∘ u) ∘ e.symm)=f ∘ u ∘ e.symm from rfl,hu]
      exact hQ.2
    exact (MeasurableEquiv.map_measurableEquiv_injective f) hr

#print axioms coordinate_boundary_attach

/-- The finite-head completion uses only the parent data before the
requested head. No artificial infinite continuation is an input. -/
theorem finite_parent_first_physical_completion_upto
    (C : ℕ→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] (N : ℕ)
    (p : (n : ℕ) → n<N → ℕ)
    (hp : ∀ n h, p n h≤n)
    (hov : ∀ n h, finiteCliqueHead C n ∩ C (n+1) ⊆ C (p n h))
    (hSep : ∀ n h, (μ (p n h)).map (restrictRecord (hov n h)) =
      (μ (n+1)).map (restrictRecord (inter_subset_right : finiteCliqueHead C n ∩ C (n+1) ⊆ C (n+1)))) :
    ∃ ν : Measure (CoordinateRecord (finiteCliqueHead C N) X), IsFiniteMeasure ν ∧
      ∀ i (hi : i≤N), ν.map (restrictRecord (clique_subset_finiteHead C hi))=μ i := by
  have H (n : ℕ) (hn : n≤N) :
      ∃ ν : Measure (CoordinateRecord (finiteCliqueHead C n) X), IsFiniteMeasure ν ∧
        ∀ i (hi : i≤n), ν.map (restrictRecord (clique_subset_finiteHead C hi))=μ i := by
    induction n with
    | zero =>
      refine ⟨μ 0,(show IsFiniteMeasure (μ 0) from inferInstance),fun i hi => ?_⟩
      have e : i=0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact Measure.map_id
    | succ n ih =>
      have hN : n<N := Nat.lt_of_succ_le hn
      obtain ⟨ν,hFin,hν⟩ := ih (Nat.le_of_lt hN)
      have h : ν.map (restrictRecord (inter_subset_left : finiteCliqueHead C n ∩ C (n+1) ⊆ finiteCliqueHead C n)) =
          (μ (n+1)).map (restrictRecord inter_subset_right) := by
        rw [← hSep n hN,← hν (p n hN) (hp n hN),Measure.map_map (measurable_restrictRecord _)
          (measurable_restrictRecord _),restrictRecord_compose]
      obtain ⟨ω,hW,hl,hr⟩ := coordinate_two_clique_glue ν (μ (n+1)) h
      refine ⟨ω,hW,fun i hi => ?_⟩
      obtain eq | lt := eq_or_lt_of_le hi
      · subst i
        exact hr
      · rw [← hν i (Nat.le_of_lt_succ lt),← hl,
          Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
        rfl
  exact H N le_rfl

/-- A screened initial middle/boundary law remains exactly the same
screened law after completing additional physical coordinates. -/
theorem boundary_screen_survives_completion {A B U : Set V} (hU : A∪B⊆U)
    (P : Measure (CoordinateRecord A X)) [IsFiniteMeasure P]
    (ρ : Measure (CoordinateRecord B X)) [IsFiniteMeasure ρ]
    (hSep : P.map (restrictRecord (inter_subset_left : A∩B⊆A)) =
      ρ.map (restrictRecord (inter_subset_right : A∩B⊆B)))
    (k : ∀ ν : Measure (CoordinateRecord (A∪B) X), IsFiniteMeasure ν →
      ν.map (restrictRecord (subset_union_left : A⊆A∪B))=P →
      ν.map (restrictRecord (subset_union_right : B⊆A∪B))=ρ →
      ∃ Q : Measure (CoordinateRecord U X), IsFiniteMeasure Q ∧ Q.map (restrictRecord hU)=ν) :
    let s := restrictRecord (X := X) (inter_subset_left : A∩B⊆A)
    let t := restrictRecord (X := X) (inter_subset_right : A∩B⊆B)
    let r := restrictRecord (X := X) (sdiff_subset : B\A⊆B)
    let D := ρ.map (fun z => (t z,r z))
    ∃ Q : Measure (CoordinateRecord U X), IsFiniteMeasure Q ∧
      Q.map (restrictRecord ((subset_union_left : A⊆A∪B).trans hU))=P ∧
      Q.map (restrictRecord ((subset_union_right : B⊆A∪B).trans hU))=ρ ∧
      Q.map (fun z => (restrictRecord ((subset_union_left : A⊆A∪B).trans hU) z,
        restrictRecord ((sdiff_subset : B\A⊆B).trans (subset_union_right.trans hU)) z)) =
        P ⊗ₘ (stdCondKernel D).comap s (measurable_restrictRecord _) := by
  obtain ⟨P',hF,hP,hρ,hscr⟩ := coordinate_boundary_attach P ρ hSep
  obtain ⟨Q,hQ,hmap⟩ := k P' hF hP hρ
  refine ⟨Q,hQ,?_,?_,?_⟩
  · rw [← hP,← hmap,Measure.map_map (measurable_restrictRecord _)
      (measurable_restrictRecord _),restrictRecord_compose]
  · rw [← hρ,← hmap,Measure.map_map (measurable_restrictRecord _)
      (measurable_restrictRecord _),restrictRecord_compose]
  · have r₀ : Measurable (fun z : CoordinateRecord (A∪B) X =>
        (restrictRecord (subset_union_left : A⊆A∪B) z,
         restrictRecord ((sdiff_subset : B\A⊆B).trans subset_union_right) z)) :=
      (measurable_restrictRecord _).prodMk (measurable_restrictRecord _)
    rw [← hscr,← hmap,Measure.map_map r₀ (measurable_restrictRecord _)]
    rfl

#print axioms finite_parent_first_physical_completion_upto
#print axioms boundary_screen_survives_completion

end CoordinateGlue

section FullPhysicalBranchScreen

open scoped MeasureTheory ProbabilityTheory

variable {S B Y : Type*} [MeasurableSpace S]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

theorem conditionalStandard_map_private_readout
    (μ : Measure (S×B)) [IsFiniteMeasure μ] (f : B→Y) (mf : Measurable f) :
    let L := μ.map (Prod.map id f)
    ∀ᵐ s ∂μ.fst, conditionalStandard L s=(conditionalStandard μ s).map f := by
  let F : S×B → S×Y := Prod.map id f
  let L := μ.map F
  have mF : Measurable F := measurable_id.prodMap mf
  have hF : L.fst=μ.fst := by
    change (μ.map F).map Prod.fst=μ.map Prod.fst
    rw [Measure.map_map measurable_fst mF]
    rfl
  change ∀ᵐ s ∂μ.fst, conditionalStandard L s=(conditionalStandard μ s).map f
  rw [← hF]
  have : ∀ s, IsFiniteMeasure ((conditionalStandard μ s).map f) := fun _ => inferInstance
  have mg : Measurable (fun s => (conditionalStandard μ s).map f) :=
    (Measure.measurable_map f mf).comp (measurable_conditionalStandard μ)
  apply conditionalStandard_eq_of_rect L mg
  intro A C hA hC
  rw [Measure.map_apply mF (hA.prod hC)]
  change (∫⁻ s in A,(conditionalStandard μ s).map f C ∂L.fst)=_
  simp_rw [Measure.map_apply mf hC]
  rw [hF,conditionalStandard_rect μ hA (mf hC)]
  rfl

theorem compProd_conditionalStandard_actual
    (m : Measure S) [IsFiniteMeasure m] (κ : Kernel S Y) [IsMarkovKernel κ] :
    ∀ᵐ s ∂m, conditionalStandard (m ⊗ₘ κ) s=κ s := by
  have hw : ∀ᵐ s ∂(m ⊗ₘ κ).fst, conditionalStandard (m ⊗ₘ κ) s=κ s := by
    apply conditionalStandard_eq_of_rect (m ⊗ₘ κ) κ.measurable
    intro A C hA hC
    rw [Measure.fst_compProd,Measure.compProd_apply_prod hA hC]
  rwa [Measure.fst_compProd] at hw
 
/-- Under actual screened boundary projection, diffuseness of the
boundary record forces diffuseness of the entire physical branch. -/
theorem full_branch_diffuse_from_screened_boundary
    (μ : Measure (S×B)) [IsFiniteMeasure μ] (f : B→Y) (mf : Measurable f)
    (κ : Kernel S Y) [IsMarkovKernel κ]
    (hMap : μ.map (Prod.map id f)=μ.fst ⊗ₘ κ)
    (hDiffuse : ∀ᵐ s ∂μ.fst, NullSingletonClass (κ s)) :
    ∀ᵐ s ∂μ.fst, NullSingletonClass (conditionalStandard μ s) := by
  have h := conditionalStandard_map_private_readout μ f mf
  change (∀ᵐ s ∂μ.fst, conditionalStandard (μ.map (Prod.map id f)) s=(conditionalStandard μ s).map f) at h
  rw [hMap] at h
  filter_upwards [h,compProd_conditionalStandard_actual μ.fst κ,hDiffuse] with s h₁ h₂ h₃
  have : NullSingletonClass ((conditionalStandard μ s).map f) := by rw [← h₁,h₂]; exact h₃
  exact full_record_diffuse_of_diffuse_boundary _ _ mf

#print axioms full_branch_diffuse_from_screened_boundary

/-- Screening can be verified by an actual two-readout law; the branch
need not be presented as an independently generated product. -/
theorem observed_branch_diffuse_from_local_separator
    {D : Type*} [MeasurableSpace D]
    (μ : Measure B) [IsFiniteMeasure μ] (mid : B→S) (mMid : Measurable mid)
    (bd : B→Y) (mBd : Measurable bd) (sep : S→D) (mSep : Measurable sep)
    (ρ σ : Measure (D×Y)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hLe : σ≤ρ) (hZero : ∀ᵐ z ∂σ, conditionalStandard ρ z.1 {z.2}=0)
    (hSep : (μ.map mid).map sep=σ.fst)
    (hScreen : μ.map (fun z => (mid z,bd z)) =
      (μ.map mid) ⊗ₘ (stdCondKernel σ).comap sep mSep) :
    ∀ᵐ z ∂μ.map mid, NullSingletonClass (conditionalStandard (observationLaw μ mid) z) := by
  let M := observationLaw μ mid
  let κ := (stdCondKernel σ).comap sep mSep
  have hM : M.fst=μ.map mid := observationLaw_fst μ mMid
  have hProj : M.map (Prod.map id bd)=M.fst ⊗ₘ κ := by
    rw [hM,← hScreen]
    change (μ.map (fun z => (mid z,z))).map (Prod.map id bd)=_
    have mm : Measurable (fun z => (mid z,z)) := mMid.prodMk measurable_id
    rw [Measure.map_map (measurable_id.prodMap mBd) mm]
    rfl
  have hAtom := nonatom_sublaw_is_conditionally_diffuse ρ σ hLe hZero
  have hAt : ∀ᵐ s ∂M.fst, NullSingletonClass (κ s) := by
    rw [← hSep] at hAtom
    rw [hM]
    exact ae_of_ae_map mSep.aemeasurable hAtom
  rw [← hM]
  exact full_branch_diffuse_from_screened_boundary M bd mBd κ hProj hAt

#print axioms observed_branch_diffuse_from_local_separator

/-- No special internal branching arrangement is required: the actual
projection onto the original conditioned child flag forces the whole
physical branch conditional law to be diffuse. -/
theorem full_branch_diffuse_from_original_child_flag
    (μ : Measure (S×B)) [IsFiniteMeasure μ] (f : B→Y) (mf : Measurable f)
    (ρ : Measure (S×Y)) [IsFiniteMeasure ρ]
    (hLe : μ.map (Prod.map id f)≤ρ)
    (hZero : ∀ᵐ z ∂μ.map (Prod.map id f), conditionalStandard ρ z.1 {z.2}=0) :
    ∀ᵐ s ∂μ.fst, NullSingletonClass (conditionalStandard μ s) := by
  let L := μ.map (Prod.map id f)
  have hF : L.fst=μ.fst := by
    change (μ.map (Prod.map id f)).map Prod.fst=μ.map Prod.fst
    rw [Measure.map_map measurable_fst (measurable_id.prodMap mf)]
    rfl
  have hd := nonatom_sublaw_is_conditionally_diffuse ρ L hLe hZero
  rw [hF] at hd
  filter_upwards [hd,conditionalStandard_map_private_readout μ f mf] with a ha hh
  change conditionalStandard L a=(conditionalStandard μ a).map f at hh
  have : NullSingletonClass ((conditionalStandard μ a).map f) := hh ▸ ha
  exact full_record_diffuse_of_diffuse_boundary _ _ mf

theorem observed_full_branch_diffuse_from_screened_readouts
    (μ : Measure B) [IsFiniteMeasure μ] (mid : B→S) (mMid : Measurable mid)
    (bd : B→Y) (mBd : Measurable bd) (κ : Kernel S Y) [IsMarkovKernel κ]
    (hScreen : μ.map (fun z => (mid z,bd z))=(μ.map mid) ⊗ₘ κ)
    (hD : ∀ᵐ s ∂μ.map mid, NullSingletonClass (κ s)) :
    ∀ᵐ z ∂μ.map mid, NullSingletonClass (conditionalStandard (observationLaw μ mid) z) := by
  let M := observationLaw μ mid
  have hM : M.fst=μ.map mid := observationLaw_fst μ mMid
  have hProj : M.map (Prod.map id bd)=M.fst ⊗ₘ κ := by
    rw [hM,← hScreen]
    change (μ.map (fun z => (mid z,z))).map (Prod.map id bd)=_
    have mm : Measurable (fun z => (mid z,z)) := mMid.prodMk measurable_id
    rw [Measure.map_map (measurable_id.prodMap mBd) mm]
    rfl
  rw [← hM] at hD ⊢
  exact full_branch_diffuse_from_screened_boundary M bd mBd κ hProj hD

#print axioms full_branch_diffuse_from_original_child_flag
#print axioms observed_full_branch_diffuse_from_screened_readouts

end FullPhysicalBranchScreen

section PhysicalScreenedSide

open scoped MeasureTheory ProbabilityTheory

variable {V : Type*} [Countable V] {X : V→Type*} [∀ v, MeasurableSpace (X v)]
    [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

/-- A full side can be screened without imposing Markov conditions
inside the already completed branch: the boundary projection of that
completion is sufficient. The side law preserves both whole records. -/
theorem physical_screened_side_from_local_flag
    {M U C : Set V} (hCU : C⊆U) (hOC : M∩U⊆C)
    (P : Measure (CoordinateRecord M X)) [IsFiniteMeasure P]
    (L : Measure (CoordinateRecord U X)) [IsFiniteMeasure L]
    (R : Measure (CoordinateRecord C X)) [IsFiniteMeasure R]
    (hsep : P.map (restrictRecord (inter_subset_left : M∩U⊆M)) =
      L.map (restrictRecord (inter_subset_right : M∩U⊆U)))
    (hDom : L.map (restrictRecord hCU)≤R)
    (hZero : let t := restrictRecord (X := X) hOC
      let r := restrictRecord (X := X) (sdiff_subset : C\(M∩U)⊆C)
      let R' := R.map (fun x => (t x,r x))
      ∀ᵐ z ∂(L.map (restrictRecord hCU)).map (fun x => (t x,r x)),
        conditionalStandard R' z.1 {z.2}=0) :
    ∃ Q : Measure (CoordinateRecord (M∪U) X), IsFiniteMeasure Q ∧
      Q.map (restrictRecord subset_union_left)=P ∧ Q.map (restrictRecord subset_union_right)=L ∧
      ∀ᵐ z ∂P, NullSingletonClass (conditionalStandard
        (observationLaw Q (restrictRecord (subset_union_left : M⊆M∪U))) z) := by
  let O := M∩U
  let A := U\M
  let B := C\O
  let s := restrictRecord (X := X) (inter_subset_left : O⊆M)
  let t := restrictRecord (X := X) (inter_subset_right : O⊆U)
  let r := restrictRecord (X := X) (sdiff_subset : A⊆U)
  let f₀ (z : CoordinateRecord U X) := (t z,r z)
  let D := L.map f₀
  let t' := restrictRecord (X := X) hOC
  let r' := restrictRecord (X := X) (sdiff_subset : B⊆C)
  let f₁ (z : CoordinateRecord C X) := (t' z,r' z)
  let R' := R.map f₁
  have hBA : B⊆A := fun _ hx => ⟨hCU hx.1,fun h => hx.2 ⟨h,hCU hx.1⟩⟩
  let f := restrictRecord (X := X) hBA
  have mf : Measurable f := measurable_restrictRecord _
  have mf₀ : Measurable f₀ := (measurable_restrictRecord _).prodMk (measurable_restrictRecord _)
  have mf₁ : Measurable f₁ := (measurable_restrictRecord _).prodMk (measurable_restrictRecord _)
  have hF : D.map (Prod.map id f)=(L.map (restrictRecord hCU)).map f₁ := by
    change (L.map f₀).map (Prod.map id f)=(L.map (restrictRecord hCU)).map f₁
    rw [Measure.map_map (measurable_id.prodMap mf) mf₀,Measure.map_map mf₁ (measurable_restrictRecord hCU)]
    rfl
  have hD : D.map (Prod.map id f)≤R' := by
    rw [hF]
    exact Measure.map_mono hDom mf₁
  have hz : ∀ᵐ z ∂D.map (Prod.map id f), conditionalStandard R' z.1 {z.2}=0 := by
    rw [hF]
    exact hZero
  have hd := full_branch_diffuse_from_original_child_flag D f mf R' hD hz
  have hs : P.map s=D.fst := by
    change P.map s=(L.map f₀).map Prod.fst
    rw [Measure.map_map measurable_fst mf₀]
    exact hsep
  have hk : ∀ᵐ z ∂P, NullSingletonClass (((stdCondKernel D).comap s (measurable_restrictRecord _)) z) := by
    rw [← hs] at hd
    exact ae_of_ae_map (measurable_restrictRecord _).aemeasurable hd
  obtain ⟨Q,hQ,hP,hL,hScreen⟩ := coordinate_boundary_attach P L hsep
  refine ⟨Q,hQ,hP,hL,?_⟩
  let mid := restrictRecord (X := X) (subset_union_left : M⊆M∪U)
  let bd := restrictRecord (X := X) ((sdiff_subset : A⊆U).trans (subset_union_right : U⊆M∪U))
  have mS : Measurable s := measurable_restrictRecord (inter_subset_left : O⊆M)
  let κ : Kernel (CoordinateRecord M X) (CoordinateRecord A X) := (stdCondKernel D).comap s mS
  have hM : Q.map mid=P := hP
  have hS : Q.map (fun z => (mid z,bd z))=(Q.map mid) ⊗ₘ κ := by
    rw [hM]
    exact hScreen
  rw [← hM] at hk ⊢
  exact observed_full_branch_diffuse_from_screened_readouts Q mid (measurable_restrictRecord _) bd
    (measurable_restrictRecord _) κ hS hk

#print axioms physical_screened_side_from_local_flag

end PhysicalScreenedSide

section SharedMiddlePhase

open scoped MeasureTheory ProbabilityTheory

variable {V : Type*} [Countable V] {X : V→Type*} [∀ v, MeasurableSpace (X v)]
    [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

/-- Phase pack two coordinate subproducts relative to a shared marked
middle. The only condition on the mark is that matching marks imply
literal agreement of repeated coordinates. -/
theorem marked_coordinate_branch_phases {A B : Set V} {D : Type*}
    [MeasurableSpace D] [MeasurableEq D]
    (L : Measure (CoordinateRecord A X)) [IsFiniteMeasure L]
    (R : Measure (CoordinateRecord B X)) [IsFiniteMeasure R]
    (m₁ : CoordinateRecord A X→D) (m₂ : CoordinateRecord B X→D)
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (hSame : L.map m₁=R.map m₂)
    (hdL : ∀ᵐ u ∂L.map m₁, NullSingletonClass (conditionalStandard (observationLaw L m₁) u))
    (hdR : ∀ᵐ u ∂R.map m₂, NullSingletonClass (conditionalStandard (observationLaw R m₂) u))
    (hAgree : ∀ x y, m₁ x=m₂ y →
      restrictRecord (inter_subset_left : A∩B⊆A) x=restrictRecord (inter_subset_right : A∩B⊆B) y) :
    ∃ Θ : CoordinateRecord (A∪B) X→Stream, ∃ γ : Stream→Measure (CoordinateRecord (A∪B) X),
      Measurable Θ ∧ Measurable γ ∧ ∀ t,
        (γ t).map (restrictRecord subset_union_left)=L ∧ (γ t).map (restrictRecord subset_union_right)=R ∧
        ∀ᵐ z ∂γ t, Θ z=t := by
  let a := restrictRecord (X := X) (subset_union_left : A⊆A∪B)
  let b := restrictRecord (X := X) (subset_union_right : B⊆A∪B)
  let G := mergeCoordinateRecords (X := X) (A := A) (B := B)
  have ma : Measurable a := measurable_restrictRecord _
  have mb : Measurable b := measurable_restrictRecord _
  have mG : Measurable G := mergeCoordinateRecords_measurable
  obtain ⟨read,bank,mr,mbank,hbank⟩ := two_diffuse_branch_phase_bank L R m₁ m₂ hm₁ hm₂ hSame hdL hdR
  refine ⟨fun z => read (a z,b z),fun t => (bank t).map G,
    mr.comp (ma.prodMk mb),(Measure.measurable_map G mG).comp mbank,?_⟩
  intro t
  have h1 : a ∘ G =ᵐ[bank t] Prod.fst := Eventually.of_forall mergeCoordinateRecords_left
  have h2 : b ∘ G =ᵐ[bank t] Prod.snd :=
    (hbank t).2.2.mono (fun z hz => mergeCoordinateRecords_right z (hAgree z.1 z.2 hz.1))
  refine ⟨?_,?_,?_⟩
  · change ((bank t).map G).map a=L
    rw [Measure.map_map ma mG,Measure.map_congr h1]
    exact (hbank t).1
  · change ((bank t).map G).map b=R
    rw [Measure.map_map mb mG,Measure.map_congr h2]
    exact (hbank t).2.1
  · exact (ae_map_iff mG.aemeasurable
      (measurableSet_eq_fun (mr.comp (ma.prodMk mb)) measurable_const)).2 (by
        filter_upwards [h1,h2,(hbank t).2.2] with z h1z h2z hz
        change read (a (G z),b (G z))=t
        rw [show a (G z)=z.1 from h1z,show b (G z)=z.2 from h2z]
        exact hz.2)

#print axioms marked_coordinate_branch_phases

/-- Erase only the inclusion proof in a physical coordinate cover;
the actual global record is unchanged. -/
def fullCoordinateRecord {C : Set V} (h : ∀ v, v∈C) :
    CoordinateRecord C X ≃ᵐ (∀ v,X v) where
  toFun x v := x ⟨v,h v⟩
  invFun x v := x v.1
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.2 (fun v => measurable_pi_apply (⟨v,h v⟩ : C))
  measurable_invFun := measurable_pi_iff.2 (fun v => measurable_pi_apply v.1)

/-- Recombine two screened physical sides across their fixed middle;
respect each assigned clique law and read the phase on the original
coordinate product. -/
theorem global_phase_of_screened_sides
    {J : Type*} (C : J→Set V) (w : ∀ v, Measure (CoordinateRecord (C v) X))
    {M A B : Set V} (hMA : M⊆A) (hMB : M⊆B) (hO : A∩B⊆M)
    (cover : ∀ v, v∈A∪B)
    (L : Measure (CoordinateRecord A X)) [IsFiniteMeasure L]
    (R : Measure (CoordinateRecord B X)) [IsFiniteMeasure R]
    (h : L.map (restrictRecord hMA)=R.map (restrictRecord hMB))
    (hA : ∀ᵐ u ∂L.map (restrictRecord hMA),
      NullSingletonClass (conditionalStandard (observationLaw L (restrictRecord hMA)) u))
    (hB : ∀ᵐ u ∂R.map (restrictRecord hMB),
      NullSingletonClass (conditionalStandard (observationLaw R (restrictRecord hMB)) u))
    (side : ∀ v, (∃ h : C v⊆A, L.map (restrictRecord h)=w v) ∨
      (∃ h : C v⊆B, R.map (restrictRecord h)=w v)) :
    ∃ Θ : (∀ v,X v)→Stream, ∃ γ : Stream→Measure (∀ v,X v),
      Measurable Θ ∧ Measurable γ ∧ ∀ t,
        (∀ v, (γ t).map (fun (z : ∀ i,X i) (i : C v) => z i.1)=w v) ∧
        (γ t) univ=L univ ∧ (∀ᵐ x ∂γ t, Θ x=t) := by
  let s := restrictRecord (X := X) hMA
  let t := restrictRecord (X := X) hMB
  have mS : Measurable s := measurable_restrictRecord _
  have mT : Measurable t := measurable_restrictRecord _
  have hAgree (x : CoordinateRecord A X) (y : CoordinateRecord B X) (e : s x=t y) :
      restrictRecord (inter_subset_left : A∩B⊆A) x=restrictRecord (inter_subset_right : A∩B⊆B) y :=
    congrArg (restrictRecord (X := X) hO) e
  obtain ⟨read,bank,mr,mb,hb⟩ := marked_coordinate_branch_phases L R s t mS mT h hA hB hAgree
  let e := fullCoordinateRecord (X := X) cover
  refine ⟨read ∘ e.symm,fun t => (bank t).map e,mr.comp e.symm.measurable,
    (Measure.measurable_map e e.measurable).comp mb,?_⟩
  intro t
  refine ⟨?_,?_,?_⟩
  · intro v
    have m : Measurable (fun (z : ∀ i,X i) (i : C v) => z i.1) :=
      measurable_pi_iff.2 (fun i => measurable_pi_apply i.1)
    rw [Measure.map_map m e.measurable]
    obtain ⟨hL,hw⟩ | ⟨hR,hw⟩ := side v
    · change (bank t).map (restrictRecord (X := X) (hL.trans subset_union_left))=w v
      have eL := restrictRecord_compose (X := X) (subset_union_left : A⊆A∪B) hL
      rw [← eL,← Measure.map_map (measurable_restrictRecord hL) (measurable_restrictRecord _),
        (hb t).1,hw]
    · change (bank t).map (restrictRecord (X := X) (hR.trans subset_union_right))=w v
      have eR := restrictRecord_compose (X := X) (subset_union_right : B⊆A∪B) hR
      rw [← eR,← Measure.map_map (measurable_restrictRecord hR) (measurable_restrictRecord _),
        (hb t).2.1,hw]
  · have hh := congrArg (fun m : Measure (CoordinateRecord A X) => m univ) (hb t).1
    rw [Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ,show L univ =
      ((bank t).map (restrictRecord (subset_union_left : A⊆A∪B))) univ from hh.symm,
      Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ,preimage_univ]
  · apply (ae_map_iff e.measurable.aemeasurable
      (measurableSet_eq_fun (mr.comp e.symm.measurable) measurable_const)).2
    filter_upwards [(hb t).2.2] with z hz
    change read (e.symm (e z))=t
    rwa [e.symm_apply_apply]

#print axioms global_phase_of_screened_sides

def boundaryChildRead {S C : Set V} (h : S⊆C) (x : CoordinateRecord C X) :
    CoordinateRecord S X × CoordinateRecord (C\S) X :=
  (restrictRecord h x,restrictRecord (sdiff_subset : C\S⊆C) x)

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem measurable_boundaryChildRead {S C : Set V} (h : S⊆C) :
    Measurable (boundaryChildRead (X := X) h) :=
  (measurable_restrictRecord h).prodMk (measurable_restrictRecord _)

def original_nonatom_child_slice {S C : Set V} (h : S⊆C)
    (ρ σ : Measure (CoordinateRecord C X)) [IsFiniteMeasure ρ] :
    Prop :=
  ∀ᵐ z ∂σ.map (boundaryChildRead h),
    conditionalStandard (ρ.map (boundaryChildRead h)) z.1 {z.2}=0

/-- Exact phase lower bound from two complete branch budgets and a
compatible middle law. Intra-branch laws are not assumed Markov. -/
theorem two_original_nonatom_branches_global_bank
    {J : Type*} (C : J→Set V) (w : ∀ i, Measure (CoordinateRecord (C i) X))
    {M U W : Set V} (hI : (M∪U)∩(M∪W)⊆M)
    (cover : ∀ v, v∈(M∪U)∪(M∪W))
    (P : Measure (CoordinateRecord M X)) [IsFiniteMeasure P]
    (L : Measure (CoordinateRecord U X)) [IsFiniteMeasure L]
    (R : Measure (CoordinateRecord W X)) [IsFiniteMeasure R]
    (hML : P.map (restrictRecord (inter_subset_left : M∩U⊆M))=
      L.map (restrictRecord (inter_subset_right : M∩U⊆U)))
    (hMR : P.map (restrictRecord (inter_subset_left : M∩W⊆M))=
      R.map (restrictRecord (inter_subset_right : M∩W⊆W)))
    (j k : J) (hJU : C j⊆U) (hKW : C k⊆W) (hOJ : M∩U⊆C j) (hOK : M∩W⊆C k)
    (origJ : Measure (CoordinateRecord (C j) X)) [IsFiniteMeasure origJ]
    (origK : Measure (CoordinateRecord (C k) X)) [IsFiniteMeasure origK]
    (hDomJ : L.map (restrictRecord hJU)≤origJ) (hDomK : R.map (restrictRecord hKW)≤origK)
    (hZeroJ : original_nonatom_child_slice hOJ origJ (L.map (restrictRecord hJU)))
    (hZeroK : original_nonatom_child_slice hOK origK (R.map (restrictRecord hKW)))
    (side : ∀ i, (∃ h : C i⊆M, P.map (restrictRecord h)=w i) ∨
      (∃ h : C i⊆U, L.map (restrictRecord h)=w i) ∨
      (∃ h : C i⊆W, R.map (restrictRecord h)=w i)) :
    ∃ Θ : (∀ v,X v)→Stream, ∃ γ : Stream→Measure (∀ v,X v),
      Measurable Θ ∧ Measurable γ ∧ ∀ t,
        (∀ i, (γ t).map (fun (z : ∀ v,X v) (p : C i) => z p.1)=w i) ∧
        (γ t) univ=P univ ∧ (∀ᵐ x ∂γ t, Θ x=t) := by
  obtain ⟨L',hLF,hLP,hLL,hDL⟩ := physical_screened_side_from_local_flag hJU hOJ
    P L origJ hML hDomJ hZeroJ
  obtain ⟨R',hRF,hRP,hRR,hDR⟩ := physical_screened_side_from_local_flag hKW hOK
    P R origK hMR hDomK hZeroK
  have hdL : ∀ᵐ z ∂L'.map (restrictRecord (subset_union_left : M⊆M∪U)),
    NullSingletonClass (conditionalStandard
      (observationLaw L' (restrictRecord (subset_union_left : M⊆M∪U))) z) := hLP.symm ▸ hDL
  have hdR : ∀ᵐ z ∂R'.map (restrictRecord (subset_union_left : M⊆M∪W)),
    NullSingletonClass (conditionalStandard
      (observationLaw R' (restrictRecord (subset_union_left : M⊆M∪W))) z) := hRP.symm ▸ hDR
  have hSides (i : J) :
      (∃ h : C i⊆M∪U, L'.map (restrictRecord h)=w i) ∨
      (∃ h : C i⊆M∪W, R'.map (restrictRecord h)=w i) := by
    obtain ⟨h,hw⟩ | ⟨h,hw⟩ | ⟨h,hw⟩ := side i
    · refine Or.inl ⟨h.trans subset_union_left,?_⟩
      have e := restrictRecord_compose (X := X) (subset_union_left : M⊆M∪U) h
      rw [← e,← Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),hLP,hw]
    · refine Or.inl ⟨h.trans subset_union_right,?_⟩
      have e := restrictRecord_compose (X := X) (subset_union_right : U⊆M∪U) h
      rw [← e,← Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),hLL,hw]
    · refine Or.inr ⟨h.trans subset_union_right,?_⟩
      have e := restrictRecord_compose (X := X) (subset_union_right : W⊆M∪W) h
      rw [← e,← Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),hRR,hw]
  obtain ⟨Θ,γ,hm,hγ,h⟩ := global_phase_of_screened_sides C w
    (subset_union_left : M⊆M∪U) (subset_union_left : M⊆M∪W) hI cover
    L' R' (hLP.trans hRP.symm) hdL hdR hSides
  refine ⟨Θ,γ,hm,hγ,fun t => ⟨(h t).1,(h t).2.1.trans ?_,(h t).2.2⟩⟩
  rw [← hLP,Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ,preimage_univ]

#print axioms two_original_nonatom_branches_global_bank

end SharedMiddlePhase

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry

open MeasureTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Classical

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

omit [Countable V] in
theorem mem_finiteCliqueHead (C : ℕ→Set V) (n : ℕ) (z : V) :
    z∈finiteCliqueHead C n ↔ ∃ i≤n,z∈C i := by
  induction n with
  | zero => simp [finiteCliqueHead]
  | succ n ih =>
    change (z∈finiteCliqueHead C n ∨ z∈C (n+1)) ↔ _
    rw [ih]
    constructor
    · rintro (⟨i,hi,hiz⟩ | hz)
      · exact ⟨i,Nat.le_trans hi (Nat.le_succ _),hiz⟩
      · exact ⟨n+1,le_rfl,hz⟩
    · rintro ⟨i,hi,hiz⟩
      obtain eq | lt := eq_or_lt_of_le hi
      · exact Or.inr (eq ▸ hiz)
      · exact Or.inl ⟨i,Nat.le_of_lt_succ lt,hiz⟩

/-- Literal finite SimpleGraph junction-tree realization, for all
consistent finite measures, on the actual union of the coordinates.
No ordering or local glue is an input. -/
theorem finite_tree_clique_law_completion
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (hSep : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))) :
    ∃ π : Measure (CoordinateRecord (⋃ i,C i) X), IsFiniteMeasure π ∧
      ∀ i, π.map (restrictRecord (subset_iUnion C i))=μ i := by
  classical
  obtain ⟨root⟩ := hG.connected.nonempty
  obtain ⟨hN,e,_,hOrder⟩ := finite_tree_parent_first_order hG C hRI root
  let N := Fintype.card I
  let F := N-1
  let idx (n : ℕ) := if h : n<N then e ⟨n,h⟩ else root
  let K (n : ℕ) := C (idx n)
  let M (n : ℕ) : Measure (CoordinateRecord (K n) X) := μ (idx n)
  have : ∀ n, IsFiniteMeasure (M n) := fun n => inferInstanceAs (IsFiniteMeasure (μ (idx n)))
  have Hi (n : ℕ) (hn : n<F) : ∃ i : Fin N, i.val<n+1 ∧ G.Adj (e i) (idx (n+1)) ∧
      finiteCliqueHead K n ∩ K (n+1) ⊆ C (e i) := by
    have hj : n+1<N := by omega
    let j : Fin N := ⟨n+1,hj⟩
    have hnz : j≠⟨0,hN⟩ := by intro eq; have := congrArg Fin.val eq; change n+1=0 at this; omega
    obtain ⟨i,hi,ha,hov⟩ := hOrder j hnz
    refine ⟨i,hi,?_,?_⟩
    · simpa only [idx,dite_eq_left hj] using ha
    · intro x hx
      obtain ⟨k,hk,hxk⟩ := (mem_finiteCliqueHead K n x).1 hx.1
      have hkn : k<N := by omega
      have hkJ : (⟨k,hkn⟩ : Fin N)<j := hk.trans_lt (Nat.lt_succ_self n)
      apply hov
      exact ⟨mem_iUnion.2 ⟨⟨k,hkn⟩,mem_iUnion.2 ⟨hkJ,by simpa only [K,idx,dite_eq_left hkn] using hxk⟩⟩,
        by simpa only [K,idx,dite_eq_left hj] using hx.2⟩
  choose par hpar hAdj ho using Hi
  let p (n : ℕ) (hn : n<F) := (par n hn).val
  have hp (n : ℕ) (hn : n<F) : p n hn≤n := by
    change (par n hn).val≤n
    exact Nat.le_of_lt_succ (hpar n hn)
  have hP (n : ℕ) (hn : n<F) : idx (p n hn)=e (par n hn) := by
    simp only [idx,dite_eq_left (par n hn).isLt,p]
    rfl
  have hA (n : ℕ) (hn : n<F) : G.Adj (idx (p n hn)) (idx (n+1)) := by
    rw [hP n hn]
    exact hAdj n hn
  have hO (n : ℕ) (hn : n<F) : finiteCliqueHead K n ∩ K (n+1) ⊆ K (p n hn) := by
    change _ ⊆ C (idx (p n hn))
    rw [hP n hn]
    exact ho n hn
  have hS (n : ℕ) (hn : n<F) : (M (p n hn)).map (restrictRecord (hO n hn)) =
      (M (n+1)).map (restrictRecord (inter_subset_right : finiteCliqueHead K n∩K (n+1)⊆K (n+1))) := by
    let D := finiteCliqueHead K n∩K (n+1)
    have hInc : D⊆K (p n hn)∩K (n+1) := fun _ h => ⟨hO n hn h,h.2⟩
    have hh := hSep (idx (p n hn)) (idx (n+1)) (hA n hn)
    change (M (p n hn)).map (restrictRecord (inter_subset_left :
      K (p n hn)∩K (n+1)⊆K (p n hn))) =
      (M (n+1)).map (restrictRecord (inter_subset_right : K (p n hn)∩K (n+1)⊆K (n+1))) at hh
    have he := congrArg (fun ρ : Measure (CoordinateRecord (K (p n hn)∩K (n+1)) X) =>
      ρ.map (restrictRecord hInc)) hh
    simp only [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),
      restrictRecord_compose] at he
    exact he
  obtain ⟨ν,hν,hM⟩ := finite_parent_first_physical_completion_upto K M F p hp hO hS
  have hU : (⋃ i,C i)⊆finiteCliqueHead K F := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    let f := e.symm i
    apply (mem_finiteCliqueHead K F z).2
    refine ⟨f.val,?_,?_⟩
    · have hh := f.isLt
      omega
    · change z∈C (idx f.val)
      have eF : idx f.val=i := by simp [idx,f,show (e.symm i).val<N from (e.symm i).isLt]
      rwa [eF]
  let π := ν.map (restrictRecord hU)
  refine ⟨π,inferInstance,fun i => ?_⟩
  let f := e.symm i
  have hf : f.val≤F := by have hh := f.isLt; omega
  have eF : idx f.val=i := by simp [idx,f,show (e.symm i).val<N from (e.symm i).isLt]
  have hK : K f.val=C i := congrArg C eF
  have hπ : π.map (restrictRecord (subset_iUnion C (idx f.val)))=M f.val := by
    change (ν.map (restrictRecord hU)).map (restrictRecord (subset_iUnion C (idx f.val)))=_
    rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
    exact hM f.val hf
  change π.map (restrictRecord (subset_iUnion C (idx f.val)))=μ (idx f.val) at hπ
  rwa [eF] at hπ

#print axioms finite_tree_clique_law_completion

omit [Fintype I] [Countable V] in
/-- Running-intersection is inherited by any connected induced
subtree, including every cut side and every nonempty middle. -/
theorem tree_runningIntersection_induced_subtree
    {G : SimpleGraph I} (hG : G.IsAcyclic) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    {U : Set I} (hc : (G.induce U).Preconnected) :
    ∀ d : V, ((G.induce U).induce {v : U | d∈C v.val}).Preconnected := by
  intro d x y
  obtain ⟨p,hp,_⟩ := ((hc x.val y.val).map (SimpleGraph.Embedding.induce (G := G) U).toHom).exists_path_of_dist
  have hU := induced_connected_tree_path_stays hG hc x.val.property y.val.property p hp
  have hC := induced_connected_tree_path_stays hG (hRI d) x.property y.property p hp
  let B : Set I := U ∩ {v | d∈C v}
  let q := p.induce B (fun z hz => ⟨hU z hz,hC z hz⟩)
  let f : G.induce B →g (G.induce U).induce {v : U | d∈C v.val} :=
    { toFun := fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
      map_rel' := id }
  exact q.reachable.map f

theorem finite_tree_connected_subtree_clique_completion
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (hSep : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    {U : Set I} (hU : (G.induce U).Connected) :
    ∃ π : Measure (CoordinateRecord (coordinatesOfCliques C U) X), IsFiniteMeasure π ∧
      ∀ i (hi : i∈U), π.map (restrictRecord (show C i⊆coordinatesOfCliques C U from
        fun _ hx => mem_coordinatesOfCliques.2 ⟨i,hi,hx⟩))=μ i := by
  classical
  let _ := Fintype.ofFinite U
  let K (i : U) := C i.val
  let A := coordinatesOfCliques C U
  have hA : (⋃ i : U,K i)=A := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_coordinatesOfCliques.2 ⟨i.val,i.property,hi⟩
    · intro h
      obtain ⟨i,hi,hx⟩ := mem_coordinatesOfCliques.mp h
      exact mem_iUnion.2 ⟨⟨i,hi⟩,hx⟩
  have ht : (G.induce U).IsTree := ⟨hU,hG.isAcyclic.induce U⟩
  obtain ⟨π,hπ,hLaw⟩ := finite_tree_clique_law_completion ht K
    (tree_runningIntersection_induced_subtree hG.isAcyclic C hRI hU.preconnected)
    (fun i : U => μ i.val) (fun i j h => hSep i.val j.val h)
  let P := π.map (restrictRecord (X := X) (hA.symm.subset))
  refine ⟨P,inferInstance,fun i hi => ?_⟩
  change (π.map (restrictRecord hA.symm.subset)).map (restrictRecord _)=_
  rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
  exact hLaw ⟨i,hi⟩

#print axioms tree_runningIntersection_induced_subtree
#print axioms finite_tree_connected_subtree_clique_completion

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Classical

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

omit [Fintype I] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem coordinatesOfCliques_union (C : I→Set V) (S T : Set I) :
    coordinatesOfCliques C (S∪T)=coordinatesOfCliques C S∪coordinatesOfCliques C T := by
  ext v
  simp only [mem_coordinatesOfCliques,mem_union]
  aesop

omit [Fintype I] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem record_map_via_clique {M K O : Set V} (hKM : K⊆M) (hOK : O⊆K)
    {P : Measure (CoordinateRecord M X)} {w : Measure (CoordinateRecord K X)}
    (h : P.map (restrictRecord hKM)=w) :
    P.map (restrictRecord (hOK.trans hKM))=w.map (restrictRecord hOK) := by
  rw [← h,Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]

omit [Fintype I] in
theorem original_nonatom_child_slice_eq {A B C : Set V} (e : A=B)
    (hA : A⊆C) (hB : B⊆C) (ρ σ : Measure (CoordinateRecord C X)) [IsFiniteMeasure ρ] :
    original_nonatom_child_slice hB ρ σ → original_nonatom_child_slice hA ρ σ := by
  cases e
  exact id

/-- One conflicting directed-pair slice of the physical junction tree
has an exact phase decoder and arbitrary phase while preserving all
its local budgets. The coincident edge is treated as a middle consisting
of the separator alone, not as an empty conditional space. -/
theorem actual_tree_conflicting_slice_phase
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (covers : ∀ d : V, ∃ i, d∈C i)
    (μ σ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (σ i)]
    (hDom : ∀ i, σ i≤μ i)
    (hSep : ∀ i j, G.Adj i j →
      (σ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (σ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    {u v a b : I} (hu : G.Adj u v) (ha : G.Adj a b)
    (hdis : Disjoint (junctionCutSide G u v) (junctionCutSide G a b))
    (hZeroL : original_nonatom_child_slice (inter_subset_right : C u∩C v⊆C v) (μ v) (σ v))
    (hZeroR : original_nonatom_child_slice (inter_subset_right : C a∩C b⊆C b) (μ b) (σ b)) :
    ∃ Θ : (∀ v,X v)→Stream, ∃ γ : Stream→Measure (∀ v,X v),
      Measurable Θ ∧ Measurable γ ∧ ∀ t,
        (∀ i, (γ t).map (fun (z : ∀ v,X v) (p : C i) => z p.1)=σ i) ∧
        (γ t) univ=(σ v) univ ∧ (∀ᵐ z ∂γ t, Θ z=t) := by
  classical
  let L := junctionCutSide G u v
  let R := junctionCutSide G a b
  let U := coordinatesOfCliques C L
  let W := coordinatesOfCliques C R
  have inc {D : Set I} {i : I} (h : i∈D) : C i⊆coordinatesOfCliques C D :=
    fun _ hx => mem_coordinatesOfCliques.2 ⟨i,h,hx⟩
  have hv : v∈L := junctionCutSide_contains_final u v
  have hb : b∈R := junctionCutSide_contains_final a b
  obtain ⟨PL,hPL,hwL⟩ := finite_tree_connected_subtree_clique_completion hG C hRI σ hSep
    (junctionCutSide_connected (G := G) u v)
  obtain ⟨PR,hPR,hwR⟩ := finite_tree_connected_subtree_clique_completion hG C hRI σ hSep
    (junctionCutSide_connected (G := G) a b)
  have hwLv : PL.map (restrictRecord (inc hv))=σ v := hwL v hv
  have hwRb : PR.map (restrictRecord (inc hb))=σ b := hwR b hb
  suffices hMid :
      ∃ (M : Set V) (P : Measure (CoordinateRecord M X)),
        IsFiniteMeasure P ∧
        ((M∪U)∩(M∪W)⊆M) ∧ (∀ x, x∈(M∪U)∪(M∪W)) ∧
        M∩U=C u∩C v ∧ M∩W=C a∩C b ∧
        P.map (restrictRecord (inter_subset_left : M∩U⊆M)) =
          PL.map (restrictRecord (inter_subset_right : M∩U⊆U)) ∧
        P.map (restrictRecord (inter_subset_left : M∩W⊆M)) =
          PR.map (restrictRecord (inter_subset_right : M∩W⊆W)) ∧
        (∀ i, i∈L ∨ i∈R ∨ ∃ h : C i⊆M, P.map (restrictRecord h)=σ i) by
    obtain ⟨M,P,hP,hI,hCov,hOL,hOR,hML,hMR,hSide⟩ := hMid
    have hCJ : M∩U⊆C v := hOL.subset.trans inter_subset_right
    have hCK : M∩W⊆C b := hOR.subset.trans inter_subset_right
    have hZeroJ : original_nonatom_child_slice hCJ (μ v) (PL.map (restrictRecord (inc hv))) := by
      rw [hwLv]
      exact original_nonatom_child_slice_eq hOL hCJ inter_subset_right (μ v) (σ v) hZeroL
    have hZeroK : original_nonatom_child_slice hCK (μ b) (PR.map (restrictRecord (inc hb))) := by
      rw [hwRb]
      exact original_nonatom_child_slice_eq hOR hCK inter_subset_right (μ b) (σ b) hZeroR
    obtain ⟨Θ,γ,hm,hγ,hs⟩ := two_original_nonatom_branches_global_bank C σ hI hCov
      P PL PR hML hMR v b (inc hv) (inc hb) hCJ hCK (μ v) (μ b)
      (hwLv.symm ▸ hDom v) (hwRb.symm ▸ hDom b) hZeroJ hZeroK (by
        intro i
        obtain h | h | h := hSide i
        · exact Or.inr (Or.inl ⟨inc h,hwL i h⟩)
        · exact Or.inr (Or.inr ⟨inc h,hwR i h⟩)
        · exact Or.inl h)
    have hp : P univ=(σ v) univ := calc
      P univ=PL univ := by
        have h := congrArg (fun ρ : Measure (CoordinateRecord (M∩U) X) => ρ univ) hML
        simpa only [Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ,preimage_univ] using h
      _=(σ v) univ := by
        have h := congrArg (fun ρ : Measure (CoordinateRecord (C v) X) => ρ univ) hwLv
        simpa only [Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ,preimage_univ] using h
    exact ⟨Θ,γ,hm,hγ,fun t => ⟨(hs t).1,(hs t).2.1.trans hp,(hs t).2.2⟩⟩
  by_cases hEdge : s(u,v)=s(a,b)
  · obtain ⟨e₁,e₂⟩ := disjoint_cut_same_edge_opposite hdis hEdge
    have hRC : R=Lᶜ := by
      change junctionCutSide G a b=(junctionCutSide G u v)ᶜ
      rw [← e₁,← e₂,junctionCutSide_complement hG hu]
    have hWU : U∩W=C u∩C v := by
      change coordinatesOfCliques C L ∩ coordinatesOfCliques C R=_
      rw [hRC]
      exact junctionCutSide_coordinate_overlap hG C hRI hu
    let M := C u∩C v
    have hMU : M⊆U := hWU.symm.subset.trans inter_subset_left
    have hMW : M⊆W := hWU.symm.subset.trans inter_subset_right
    have hMU' : M∩U=M := inter_eq_left.2 hMU
    have hMW' : M∩W=M := inter_eq_left.2 hMW
    let P := (σ v).map (restrictRecord (inter_subset_right : M⊆C v))
    have huR : u∈R := by
      rw [hRC]
      exact junctionCutSide_excludes_initial hG hu
    have hwu : PR.map (restrictRecord (inc huR))=σ u := hwR u huR
    have hPR' : PR.map (restrictRecord hMW)=P := by
      rw [record_map_via_clique (inc huR) (inter_subset_left : M⊆C u) hwu]
      exact hSep u v hu
    have hPL' : PL.map (restrictRecord hMU)=P :=
      record_map_via_clique (inc hv) (inter_subset_right : M⊆C v) hwLv
    refine ⟨M,P,inferInstance,?_,?_,hMU',?_,?_,?_,?_⟩
    · rw [union_eq_right.2 hMU,union_eq_right.2 hMW,hWU]
    · intro x
      obtain ⟨i,hi⟩ := covers x
      by_cases h : i∈L
      · exact Or.inl (Or.inr (inc h hi))
      · have h' : i∈R := hRC.symm ▸ h
        exact Or.inr (Or.inr (inc h' hi))
    · exact hMW'.trans (by change C u∩C v=C a∩C b; rw [e₁,e₂,inter_comm])
    · calc
        P.map (restrictRecord (inter_subset_left : M∩U⊆M)) =
            (PL.map (restrictRecord hMU)).map (restrictRecord (inter_subset_left : M∩U⊆M)) :=
          congrArg (fun ρ : Measure (CoordinateRecord M X) =>
            ρ.map (restrictRecord (inter_subset_left : M∩U⊆M))) hPL'.symm
        _=PL.map (restrictRecord (inter_subset_right : M∩U⊆U)) := by
          rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
    · calc
        P.map (restrictRecord (inter_subset_left : M∩W⊆M)) =
            (PR.map (restrictRecord hMW)).map (restrictRecord (inter_subset_left : M∩W⊆M)) :=
          congrArg (fun ρ : Measure (CoordinateRecord M X) =>
            ρ.map (restrictRecord (inter_subset_left : M∩W⊆M))) hPR'.symm
        _=PR.map (restrictRecord (inter_subset_right : M∩W⊆W)) := by
          rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
    · intro i
      by_cases h : i∈L
      · exact Or.inl h
      · exact Or.inr (Or.inl (hRC.symm ▸ h))
  · let D := (L∪R)ᶜ
    let M := coordinatesOfCliques C D
    obtain ⟨huD,haD,hc,_,_,_,_,ho⟩ := disjoint_cut_middle_certificate hG C hRI hu ha hdis hEdge
    obtain ⟨P,hP,hPcl⟩ := finite_tree_connected_subtree_clique_completion hG C hRI σ hSep hc
    have hOL : M∩U=C u∩C v := by
      have hop := junctionCutSide_coordinate_overlap hG C hRI hu
      apply subset_antisymm
      · intro x hx
        rw [← hop]
        refine ⟨hx.2,?_⟩
        obtain ⟨i,hi,hix⟩ := mem_coordinatesOfCliques.mp hx.1
        exact inc (show i∈Lᶜ from fun h => hi (Or.inl h)) hix
      · exact fun _ hx => ⟨inc huD hx.1,inc hv hx.2⟩
    have hOR : M∩W=C a∩C b := by
      have hop := junctionCutSide_coordinate_overlap hG C hRI ha
      apply subset_antisymm
      · intro x hx
        rw [← hop]
        refine ⟨hx.2,?_⟩
        obtain ⟨i,hi,hix⟩ := mem_coordinatesOfCliques.mp hx.1
        exact inc (show i∈Rᶜ from fun h => hi (Or.inr h)) hix
      · exact fun _ hx => ⟨inc haD hx.1,inc hb hx.2⟩
    refine ⟨M,P,hP,?_,?_,hOL,hOR,?_,?_,?_⟩
    · rw [← coordinatesOfCliques_union,← coordinatesOfCliques_union]
      exact ho.subset
    · intro x
      obtain ⟨i,hi⟩ := covers x
      by_cases hL : i∈L
      · exact Or.inl (Or.inr (inc hL hi))
      by_cases hR : i∈R
      · exact Or.inr (Or.inr (inc hR hi))
      exact Or.inl (Or.inl (inc (show i∈D from fun h => h.elim hL hR) hi))
    · have hh := congrArg (fun ρ : Measure (CoordinateRecord (C u∩C v) X) =>
        ρ.map (restrictRecord (X := X) hOL.subset)) (hSep u v hu)
      simpa only [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),
        restrictRecord_compose,← record_map_via_clique (inc huD) _ (hPcl u huD),
        ← record_map_via_clique (inc hv) _ hwLv] using hh
    · have hh := congrArg (fun ρ : Measure (CoordinateRecord (C a∩C b) X) =>
        ρ.map (restrictRecord (X := X) hOR.subset)) (hSep a b ha)
      simpa only [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),
        restrictRecord_compose,← record_map_via_clique (inc haD) _ (hPcl a haD),
        ← record_map_via_clique (inc hb) _ hwRb] using hh
    · intro i
      by_cases hL : i∈L
      · exact Or.inl hL
      by_cases hR : i∈R
      · exact Or.inr (Or.inl hR)
      have hD : i∈D := fun h => h.elim hL hR
      exact Or.inr (Or.inr ⟨inc hD,hPcl i hD⟩)

#print axioms actual_tree_conflicting_slice_phase

end InvariantsUniversality.Transport.JunctionGeometry

open MeasureTheory Set Filter ProbabilityTheory Function
open scoped MeasureTheory ProbabilityTheory ENNReal Classical

namespace InvariantsUniversality.Transport.JunctionGeometry

variable {S A B : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]

noncomputable def stateAttach (K : Kernel S A) (write : S×A→S) (x : S) : Measure S :=
  (K x).map (fun a => write (x,a))

theorem measurable_stateAttach (K : Kernel S A) [IsSFiniteKernel K] (write : S×A→S) (mw : Measurable write) :
    Measurable (stateAttach K write) := by
  apply Measure.measurable_of_measurable_coe
  intro U hU
  have hm := Kernel.measurable_kernel_prodMk_left (κ := K) (mw hU)
  convert hm using 1
  funext s
  exact Measure.map_apply (mw.comp measurable_prodMk_left) hU

/-- Simultaneous filling on disjoint registers commutes for every
physical state law; each conditional read may remain entirely
nonconstant on the original state. -/
theorem commuting_state_attachments
    (μ : Measure S) (K : Kernel S A) (L : Kernel S B)
    [IsSFiniteKernel K] [IsSFiniteKernel L]
    (f : S×A→S) (g : S×B→S) (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ x a, L (f (x,a))=L x) (hg : ∀ x b, K (g (x,b))=K x)
    (hComm : ∀ x a b, g (f (x,a),b)=f (g (x,b),a)) :
    (μ.bind (stateAttach K f)).bind (stateAttach L g) =
      (μ.bind (stateAttach L g)).bind (stateAttach K f) := by
  let F := stateAttach K f
  let H := stateAttach L g
  have mF : Measurable F := measurable_stateAttach K f mf
  have mH : Measurable H := measurable_stateAttach L g mg
  change (μ.bind F).bind H=(μ.bind H).bind F
  rw [Measure.bind_bind mF.aemeasurable mH.aemeasurable,
    Measure.bind_bind mH.aemeasurable mF.aemeasurable]
  congr 1
  funext x
  ext U hU
  have mFU : Measurable (fun z => F z U) := (Measure.measurable_coe hU).comp mF
  have mHU : Measurable (fun z => H z U) := (Measure.measurable_coe hU).comp mH
  have mfx : Measurable (fun a => f (x,a)) := mf.comp measurable_prodMk_left
  have mgx : Measurable (fun b => g (x,b)) := mg.comp measurable_prodMk_left
  rw [Measure.bind_apply hU mH.aemeasurable,Measure.bind_apply hU mF.aemeasurable]
  change (∫⁻ z, H z U ∂(K x).map (fun a => f (x,a))) =
    ∫⁻ z,F z U ∂(L x).map (fun b => g (x,b))
  rw [lintegral_map mHU mfx,lintegral_map mFU mgx]
  have hleft (a : A) : H (f (x,a)) U =
      ∫⁻ b, U.indicator (fun _ => (1:ℝ≥0∞)) (g (f (x,a),b)) ∂L x := by
    change ((L (f (x,a))).map (fun b => g (f (x,a),b))) U=_
    have hm : Measurable (fun b => g (f (x,a),b)) := mg.comp measurable_prodMk_left
    rw [hf,Measure.map_apply hm hU,← lintegral_indicator_one (hm hU)]
    apply lintegral_congr
    intro b
    by_cases hb : g (f (x,a),b)∈U <;> simp [hb]
  have hright (b : B) : F (g (x,b)) U =
      ∫⁻ a, U.indicator (fun _ => (1:ℝ≥0∞)) (g (f (x,a),b)) ∂K x := by
    change ((K (g (x,b))).map (fun a => f (g (x,b),a))) U=_
    have hm : Measurable (fun a => f (g (x,b),a)) := mf.comp measurable_prodMk_left
    rw [hg,Measure.map_apply hm hU,← lintegral_indicator_one (hm hU)]
    apply lintegral_congr
    intro a
    rw [hComm x a b]
    by_cases ha : f (g (x,b),a)∈U <;> simp [ha]
  simp_rw [hleft,hright]
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  exact (measurable_const.indicator hU).comp
    (mg.comp (((mf.comp measurable_prodMk_left).comp measurable_fst).prodMk measurable_snd))

#print axioms commuting_state_attachments

section ReadWriteCoordinates

variable {V : Type*} {X : V→Type*} [∀ v, MeasurableSpace (X v)]
abbrev StateRead (U : Set V) (X : V→Type*) := ∀ v : U,X v.1

noncomputable def stateOverwrite (U : Set V)
    (z : (∀ v,X v)×StateRead U X) : (∀ v,X v) :=
  fun v => if h : v∈U then z.2 ⟨v,h⟩ else z.1 v

theorem stateOverwrite_measurable (U : Set V) :
    Measurable (stateOverwrite (X := X) U) := by
  apply measurable_pi_iff.2
  intro v
  by_cases hv : v∈U
  · have h : Measurable (fun z : (∀ v,X v)×StateRead U X => z.2 ⟨v,hv⟩) :=
      (measurable_pi_apply (⟨v,hv⟩ : U)).comp measurable_snd
    simpa only [stateOverwrite,dite_eq_left hv] using h
  · have h : Measurable (fun z : (∀ v,X v)×StateRead U X => z.1 v) :=
      (measurable_pi_apply v).comp measurable_fst
    simpa only [stateOverwrite,dite_eq_right hv] using h

def stateRead (W : Set V) (x : ∀ v,X v) : StateRead W X := fun v => x v.val

theorem stateRead_measurable (W : Set V) : Measurable (stateRead (X := X) W) :=
  measurable_pi_iff.2 (fun v => measurable_pi_apply v.val)

omit [∀ v, MeasurableSpace (X v)] in
theorem stateRead_preserved_by_disjoint_write {U W : Set V}
    (h : Disjoint W U) (x : ∀ v,X v) (a : StateRead U X) :
    stateRead W (stateOverwrite U (x,a))=stateRead W x := by
  funext v
  have hv : v.val∉U := fun hu => Set.disjoint_left.mp h v.property hu
  simp [stateRead,stateOverwrite,hv]

omit [∀ v, MeasurableSpace (X v)] in
theorem stateOverwrite_disjoint_commute {U W : Set V} (h : Disjoint U W)
    (x : ∀ v,X v) (a : StateRead U X) (b : StateRead W X) :
    stateOverwrite W (stateOverwrite U (x,a),b) =
      stateOverwrite U (stateOverwrite W (x,b),a) := by
  funext v
  by_cases hu : v∈U
  · have hw : v∉W := fun hw => Set.disjoint_left.mp h hu hw
    simp [stateOverwrite,hu,hw]
  · by_cases hw : v∈W <;> simp [stateOverwrite,hu,hw]

/-- Read-dependent writes on genuine untouched coordinates commute if
both reads and writes obey the exact cross-disjointness conditions. -/
theorem coordinate_conditional_attachments_commute
    (P : Measure (∀ v,X v)) {A B U W : Set V}
    (K : Kernel (StateRead A X) (StateRead U X))
    (L : Kernel (StateRead B X) (StateRead W X))
    [IsSFiniteKernel K] [IsSFiniteKernel L]
    (hw : Disjoint U W) (hK : Disjoint A W) (hL : Disjoint B U) :
    let F := stateAttach (K.comap (stateRead A) (stateRead_measurable _)) (stateOverwrite U)
    let H := stateAttach (L.comap (stateRead B) (stateRead_measurable _)) (stateOverwrite W)
    (P.bind F).bind H=(P.bind H).bind F := by
  apply commuting_state_attachments P _ _ _ _ (stateOverwrite_measurable _) (stateOverwrite_measurable _)
  · intro x a
    change L (stateRead B (stateOverwrite U (x,a)))=L (stateRead B x)
    rw [stateRead_preserved_by_disjoint_write hL]
  · intro x b
    change K (stateRead A (stateOverwrite W (x,b)))=K (stateRead A x)
    rw [stateRead_preserved_by_disjoint_write hK]
  · exact stateOverwrite_disjoint_commute hw

#print axioms coordinate_conditional_attachments_commute

end ReadWriteCoordinates

section ExactTwoSideProgram

variable {I : Type*}

@[expose] noncomputable def runStateProgram (K : I→S→Measure S) (l : List I) (μ : Measure S) : Measure S :=
  l.foldl (fun P i => P.bind (K i)) μ

theorem runStateProgram_cons (K : I→S→Measure S) (i : I) (l : List I) (μ : Measure S) :
    runStateProgram K (i::l) μ=runStateProgram K l (μ.bind (K i)) := rfl

theorem runStateProgram_slide_one
    (K : I→S→Measure S) (i : I) (l : List I)
    (h : ∀ j∈l, ∀ μ : Measure S, (μ.bind (K i)).bind (K j)=(μ.bind (K j)).bind (K i)) :
    ∀ μ, runStateProgram K l (μ.bind (K i))=(runStateProgram K l μ).bind (K i) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons j l IH =>
    intro μ
    rw [runStateProgram_cons,runStateProgram_cons,h j (List.mem_cons_self ..),
      IH (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- Only the two internal orders matter; any interleaving of independent
conditional coordinates gives the exact same physical law. -/
theorem runStateProgram_split_two_sides
    (K : I→S→Measure S) (g : I→Bool) (l : List I)
    (h : ∀ i j, g i=false → g j=true → ∀ μ : Measure S,
      (μ.bind (K i)).bind (K j)=(μ.bind (K j)).bind (K i)) :
    ∀ μ, runStateProgram K l μ =
      runStateProgram K (l.filter (fun j => !g j)) (runStateProgram K (l.filter g) μ) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons i l IH =>
    intro μ
    cases e : g i
    · rw [runStateProgram_cons,IH]
      simp only [List.filter_cons,e,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,runStateProgram_cons]
      have hc : ∀ j∈l.filter g, ∀ μ : Measure S,
          (μ.bind (K i)).bind (K j)=(μ.bind (K j)).bind (K i) :=
        fun j hj => h i j e (List.mem_filter.1 hj).2
      rw [runStateProgram_slide_one K i _ hc]
    · rw [runStateProgram_cons,IH]
      simp only [List.filter_cons,e,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,runStateProgram_cons]

#print axioms runStateProgram_split_two_sides

end ExactTwoSideProgram

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory Classical ENNReal

section PushKernel
variable {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]

/-- An actual physical read-dependent write is the pushforward of
the joint independent-separator step, not an abstract law update. -/
theorem stateAttach_map_compProd
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (f : A→D) (mf : Measurable f) (w : D×B→D) (mw : Measurable w)
    (ℓ : Kernel D B) [IsSFiniteKernel ℓ] (h : ∀ a, κ a=ℓ (f a)) :
    (μ.map f).bind (stateAttach ℓ w)=
      (μ ⊗ₘ κ).map (fun z : A×B => w (f z.1,z.2)) := by
  ext U hU
  have ms := measurable_stateAttach ℓ w mw
  have mW : Measurable (fun z : A×B => w (f z.1,z.2)) :=
    mw.comp ((mf.comp measurable_fst).prodMk measurable_snd)
  have hms : Measurable (fun z => stateAttach ℓ w z U) := (Measure.measurable_coe hU).comp ms
  rw [Measure.bind_apply hU ms.aemeasurable,Measure.map_apply mW hU,
    Measure.compProd_apply (mW hU),lintegral_map hms mf]
  apply lintegral_congr
  intro a
  change (ℓ (f a)).map (fun b => w (f a,b)) U=
    κ a (Prod.mk a ⁻¹' ((fun z : A×B => w (f z.1,z.2)) ⁻¹' U))
  have hW : Measurable (fun b => w (f a,b)) := mw.comp measurable_prodMk_left
  rw [h a,Measure.map_apply hW hU]
  rfl
end PushKernel

section ExactPhysicalRoot
variable {V : Type*} [Countable V] {X : V→Type*} [∀ v, MeasurableSpace (X v)]
    [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

noncomputable def actualRootState {A : Set V}
    (default : ∀ v,X v) (μ : Measure (CoordinateRecord A X)) : Measure (∀ v,X v) :=
  μ.map (fun a => stateOverwrite A (default,a))

noncomputable def actualSeparatorStateStep {B S : Set V} (h : S⊆B)
    (μ : Measure (CoordinateRecord B X)) :
    (∀ v,X v)→Measure (∀ v,X v) :=
  let κ := stdCondKernel (μ.map (boundaryChildRead h))
  stateAttach (κ.comap (stateRead S) (stateRead_measurable S)) (stateOverwrite (B\S))

/-- Read a given physical separator and write its true private child
complement. For an edge this is exactly the printed conditional. -/
noncomputable def actualDirectedStateStep {A B : Set V}
    (_parent : A⊆A) (μ : Measure (CoordinateRecord B X)) :
    (∀ v,X v)→Measure (∀ v,X v) :=
  actualSeparatorStateStep (inter_subset_right : A∩B⊆B) μ

theorem actualSeparatorStateStep_measurable {B S : Set V} (h : S⊆B)
    (μ : Measure (CoordinateRecord B X)) :
    Measurable (actualSeparatorStateStep h μ) :=
  measurable_stateAttach _ _ (stateOverwrite_measurable _)

theorem actualSeparatorStateStep_eq {B S T : Set V} (e : S=T)
    (hS : S⊆B) (hT : T⊆B) (μ : Measure (CoordinateRecord B X)) :
    actualSeparatorStateStep hS μ=actualSeparatorStateStep hT μ := by
  subst T
  rfl

/-- On either side of the common raw edge, the first pair of vertex
updates produce one and the same physical state measure. -/
theorem actual_initial_edge_root_swap {A B : Set V} (default : ∀ v,X v)
    (μ : Measure (CoordinateRecord A X)) (ν : Measure (CoordinateRecord B X))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ.map (restrictRecord (inter_subset_left : A∩B⊆A)) =
         ν.map (restrictRecord (inter_subset_right : A∩B⊆B))) :
    (actualRootState default μ).bind (actualSeparatorStateStep (inter_subset_right : A∩B⊆B) ν) =
      (actualRootState default ν).bind (actualSeparatorStateStep (inter_subset_right : B∩A⊆A) μ) := by
  let S := A∩B
  let L := A\S
  let R := B\S
  let ha : S⊆A := inter_subset_left
  let hb : S⊆B := inter_subset_right
  let ea := splitCoordinateRecord (X := X) ha (sdiff_subset : L⊆A)
    (show A⊆S∪L from fun d hd => if hs : d∈S then Or.inl hs else Or.inr ⟨hd,hs⟩)
    (disjoint_sdiff_right)
  let eb := splitCoordinateRecord (X := X) hb (sdiff_subset : R⊆B)
    (show B⊆S∪R from fun d hd => if hs : d∈S then Or.inl hs else Or.inr ⟨hd,hs⟩)
    (disjoint_sdiff_right)
  let P := μ.map ea
  let Q := ν.map eb
  have hPQ : P.fst=Q.fst := by
    change (μ.map ea).map Prod.fst=(ν.map eb).map Prod.fst
    rw [Measure.map_map measurable_fst ea.measurable,Measure.map_map measurable_fst eb.measurable]
    exact h
  let κ := stdCondKernel P
  let ℓ := stdCondKernel Q
  let J := P.fst ⊗ₘ (κ ×ₖ ℓ)
  let a (z : CoordinateRecord S X × (CoordinateRecord L X × CoordinateRecord R X)) :=
    ((z.1,z.2.1),z.2.2)
  let b (z : CoordinateRecord S X × (CoordinateRecord L X × CoordinateRecord R X)) :=
    ((z.1,z.2.2),z.2.1)
  have ma : Measurable a :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have mb : Measurable b :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  have ha' : J.map a=P ⊗ₘ (ℓ.comap Prod.fst measurable_fst) :=
    (separator_two_clique_canonical_glue P Q hPQ).2.2.1
  have hb' : J.map b=Q ⊗ₘ (κ.comap Prod.fst measurable_fst) :=
    (separator_two_clique_canonical_glue P Q hPQ).2.2.2
  let f (p : CoordinateRecord S X × CoordinateRecord L X) :=
    stateOverwrite A (default,ea.symm p)
  let g (p : CoordinateRecord S X × CoordinateRecord R X) :=
    stateOverwrite B (default,eb.symm p)
  have mf : Measurable f :=
    (stateOverwrite_measurable A).comp (measurable_const.prodMk ea.symm.measurable)
  have mg : Measurable g :=
    (stateOverwrite_measurable B).comp (measurable_const.prodMk eb.symm.measurable)
  have hF (p : CoordinateRecord S X × CoordinateRecord L X) : stateRead S (f p)=p.1 := by
    funext d
    have hd : d.val∈A := ha d.property
    have eq := congrArg (fun y : CoordinateRecord S X × CoordinateRecord L X => y.1 d) (ea.apply_symm_apply p)
    change (ea.symm p) ⟨d.val,ha d.property⟩=p.1 d at eq
    simpa only [f,stateRead,stateOverwrite,dite_eq_left hd] using eq
  have hG (p : CoordinateRecord S X × CoordinateRecord R X) : stateRead S (g p)=p.1 := by
    funext d
    have hd : d.val∈B := hb d.property
    have eq := congrArg (fun y : CoordinateRecord S X × CoordinateRecord R X => y.1 d) (eb.apply_symm_apply p)
    change (eb.symm p) ⟨d.val,hb d.property⟩=p.1 d at eq
    simpa only [g,stateRead,stateOverwrite,dite_eq_left hd] using eq
  have hPA : P.map f=actualRootState default μ := by
    rw [show P=μ.map ea from rfl,Measure.map_map mf ea.measurable]
    congr 1
    funext z
    simp [f]
  have hQB : Q.map g=actualRootState default ν := by
    rw [show Q=ν.map eb from rfl,Measure.map_map mg eb.measurable]
    congr 1
    funext z
    simp [g]
  rw [← hPA,← hQB,← actualSeparatorStateStep_eq (inter_comm A B) ha
    (inter_subset_right : B∩A⊆A) μ]
  change (P.map f).bind (stateAttach (ℓ.comap (stateRead S) (stateRead_measurable S)) (stateOverwrite R)) =
    (Q.map g).bind (stateAttach (κ.comap (stateRead S) (stateRead_measurable S)) (stateOverwrite L))
  have mU : Measurable (fun z : (CoordinateRecord S X×CoordinateRecord L X)×CoordinateRecord R X =>
      stateOverwrite R (f z.1,z.2)) :=
    (stateOverwrite_measurable R).comp ((mf.comp measurable_fst).prodMk measurable_snd)
  have mV : Measurable (fun z : (CoordinateRecord S X×CoordinateRecord R X)×CoordinateRecord L X =>
      stateOverwrite L (g z.1,z.2)) :=
    (stateOverwrite_measurable L).comp ((mg.comp measurable_fst).prodMk measurable_snd)
  rw [stateAttach_map_compProd P (ℓ.comap Prod.fst measurable_fst) f mf _ (stateOverwrite_measurable R) _
    (fun p => by change ℓ p.1=ℓ (stateRead S (f p)); rw [hF]),
    stateAttach_map_compProd Q (κ.comap Prod.fst measurable_fst) g mg _ (stateOverwrite_measurable L) _
    (fun p => by change κ p.1=κ (stateRead S (g p)); rw [hG]),
    ← ha',← hb',Measure.map_map mU ma,Measure.map_map mV mb]
  congr 1
  funext z d
  change stateOverwrite R (f (z.1,z.2.1),z.2.2) d=
    stateOverwrite L (g (z.1,z.2.2),z.2.1) d
  by_cases hs : d∈S
  · have hL : d∉L := fun hh => hh.2 hs
    have hR : d∉R := fun hh => hh.2 hs
    have hEq := congrFun (hF (z.1,z.2.1)) ⟨d,hs⟩
    have hEq' := congrFun (hG (z.1,z.2.2)) ⟨d,hs⟩
    change f (z.1,z.2.1) d=z.1 ⟨d,hs⟩ at hEq
    change g (z.1,z.2.2) d=z.1 ⟨d,hs⟩ at hEq'
    simp only [stateOverwrite,dite_eq_right hR,dite_eq_right hL,hEq,hEq']
  · by_cases hA : d∈A
    · have hL : d∈L := ⟨hA,hs⟩
      have hR : d∉R := fun hh => hs ⟨hA,hh.1⟩
      have eq := congrArg (fun y : CoordinateRecord S X × CoordinateRecord L X =>
        y.2 ⟨d,hL⟩) (ea.apply_symm_apply (z.1,z.2.1))
      change (ea.symm (z.1,z.2.1)) ⟨d,sdiff_subset hL⟩=z.2.1 ⟨d,hL⟩ at eq
      simpa only [f,stateOverwrite,dite_eq_right hR,dite_eq_left hL,dite_eq_left hA] using eq
    · by_cases hB : d∈B
      · have hR : d∈R := ⟨hB,hs⟩
        have hL : d∉L := fun hh => hA hh.1
        have eq := congrArg (fun y : CoordinateRecord S X × CoordinateRecord R X =>
          y.2 ⟨d,hR⟩) (eb.apply_symm_apply (z.1,z.2.2))
        change (eb.symm (z.1,z.2.2)) ⟨d,sdiff_subset hR⟩=z.2.2 ⟨d,hR⟩ at eq
        simpa only [g,stateOverwrite,dite_eq_left hR,dite_eq_right hL,dite_eq_left hB] using eq.symm
      · have hL : d∉L := fun hh => hA hh.1
        have hR : d∉R := fun hh => hB hh.1
        simp only [f,g,stateOverwrite,dite_eq_right hR,dite_eq_right hL,dite_eq_right hA,dite_eq_right hB]

#print axioms actual_initial_edge_root_swap

end ExactPhysicalRoot
end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory Classical ENNReal

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

omit [Fintype I] in
theorem actual_state_steps_commute {A B C D : Set V}
    (μ : Measure (CoordinateRecord B X)) (ν : Measure (CoordinateRecord D X))
    (hB : Disjoint (B\A) D) (hD : Disjoint (D\C) B) (P : Measure (∀ v,X v)) :
    (P.bind (actualSeparatorStateStep (inter_subset_right : A∩B⊆B) μ)).bind
      (actualSeparatorStateStep (inter_subset_right : C∩D⊆D) ν) =
    (P.bind (actualSeparatorStateStep (inter_subset_right : C∩D⊆D) ν)).bind
      (actualSeparatorStateStep (inter_subset_right : A∩B⊆B) μ) := by
  have hBA : B\(A∩B)=B\A := by ext z; simp
  have hDC : D\(C∩D)=D\C := by ext z; simp
  have hhB : Disjoint (B\(A∩B)) D := hBA.symm ▸ hB
  have hhD : Disjoint (D\(C∩D)) B := hDC.symm ▸ hD
  apply coordinate_conditional_attachments_commute
  · exact hhB.mono_right sdiff_subset
  · exact hhD.symm.mono_left inter_subset_right
  · exact hhB.symm.mono_left inter_subset_right

omit [Fintype I] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem runStateProgram_append (K : (I×I)→(∀ v,X v)→Measure (∀ v,X v))
    (l m : List (I×I)) (P : Measure (∀ v,X v)) :
    runStateProgram K (l++m) P=runStateProgram K m (runStateProgram K l P) := by
  unfold runStateProgram
  rw [List.foldl_append]


omit [Fintype I] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem runStateProgram_split_of_commute_on
    (K : (I×I)→(∀ v,X v)→Measure (∀ v,X v)) (g : I×I→Bool) (l : List (I×I))
    (h : ∀ i∈l, ∀ j∈l, g i=false → g j=true → ∀ P : Measure (∀ v,X v),
      (P.bind (K i)).bind (K j)=(P.bind (K j)).bind (K i)) :
    ∀ μ, runStateProgram K l μ =
      runStateProgram K (l.filter (fun j => !g j)) (runStateProgram K (l.filter g) μ) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons i l IH =>
    intro μ
    have h' : ∀ a∈l, ∀ b∈l, g a=false → g b=true → ∀ P : Measure (∀ v,X v),
        (P.bind (K a)).bind (K b)=(P.bind (K b)).bind (K a) :=
      fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    cases e : g i
    · rw [runStateProgram_cons,IH h']
      simp only [List.filter_cons,e,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,runStateProgram_cons]
      have hc : ∀ j∈l.filter g, ∀ P : Measure (∀ v,X v),
          (P.bind (K i)).bind (K j)=(P.bind (K j)).bind (K i) :=
        fun j hj => h i (List.mem_cons_self ..) j (List.mem_cons_of_mem _ (List.mem_filter.1 hj).1)
          e (List.mem_filter.1 hj).2
      rw [runStateProgram_slide_one K i _ hc]
    · rw [runStateProgram_cons,IH h']
      simp only [List.filter_cons,e,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,runStateProgram_cons]

noncomputable def rootedJunctionPhysicalLaw
    (G : SimpleGraph I) (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    (default : ∀ v,X v) (r : I) : Measure (∀ v,X v) :=
  let K (e : I×I) := actualSeparatorStateStep (inter_subset_right : C e.1∩C e.2⊆C e.2) (μ e.2)
  runStateProgram K (rootEdgeList G r) (actualRootState default (μ r))

set_option maxHeartbeats 90000 in
set_option maxRecDepth 600 in
theorem canonical_root_change_across_edge (hG : G.IsTree)
    (C : I→Set V) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (default : ∀ v,X v) {r t : I} (hrt : G.Adj r t)
    (hSep : (μ r).map (restrictRecord (inter_subset_left : C r∩C t⊆C r)) =
      (μ t).map (restrictRecord (inter_subset_right : C r∩C t⊆C t))) :
    rootedJunctionPhysicalLaw G C μ default r=rootedJunctionPhysicalLaw G C μ default t := by
  classical
  let K (e : I×I) := actualSeparatorStateStep (inter_subset_right : C e.1∩C e.2⊆C e.2) (μ e.2)
  let R := junctionCutSide G r t
  let L := junctionCutSide G t r
  have hL : L=Rᶜ := (junctionCutSide_complement hG hrt).symm
  have hR : R=Lᶜ := (junctionCutSide_complement hG hrt.symm).symm
  have hSides {a b : I} (hab : G.Adj a b) (hne : s(a,b)≠s(r,t)) :
      a∈R ↔ b∈R := noncentral_edges_stay_in_one_cut_side hG hrt hab hne
  have hWriteR {e : I×I} (he : G.Adj e.1 e.2)
      (hne : s(e.1,e.2)≠s(r,t)) (hs : e.2∈R) (ho : G.dist r e.1<G.dist r e.2) :
      Disjoint (C e.2\C e.1) (coordinatesOfCliques C L) := by
    rw [hL]
    exact internal_away_write_disjoint_opposite_half hG C hRI hrt he ((hSides he hne).2 hs) hs ho
  have hWriteL {e : I×I} (he : G.Adj e.1 e.2)
      (hne : s(e.1,e.2)≠s(r,t)) (hs : e.2∈L) (ho : G.dist t e.1<G.dist t e.2) :
      Disjoint (C e.2\C e.1) (coordinatesOfCliques C R) := by
    rw [hR]
    have ha : e.1∈L := by
      have hs' : e.2∉R := by change e.2∈Rᶜ; rwa [← hL]
      have hs'' : e.1∉R := fun h => hs' ((hSides he hne).1 h)
      exact hL.symm ▸ hs''
    exact internal_away_write_disjoint_opposite_half hG C hRI hrt.symm he ha hs ho
  have inc {A : Set I} {v : I} (h : v∈A) : C v⊆coordinatesOfCliques C A :=
    fun _ hx => mem_coordinatesOfCliques.2 ⟨v,h,hx⟩
  have comm {e f : I×I}
      (h₁ : Disjoint (C e.2\C e.1) (C f.2))
      (h₂ : Disjoint (C f.2\C f.1) (C e.2)) (P : Measure (∀ v,X v)) :
      (P.bind (K e)).bind (K f)=(P.bind (K f)).bind (K e) :=
    actual_state_steps_commute (μ e.2) (μ f.2) h₁ h₂ P
  let g (e : I×I) := decide (e.2∈R)
  let accept (s : Bool) (e : I×I) := decide (s(e.1,e.2)≠s(r,t) ∧ g e=s)
  have hrR : r∉R := junctionCutSide_excludes_initial hG hrt
  have htR : t∈R := junctionCutSide_contains_final r t
  have hrL : r∈L := junctionCutSide_contains_final t r
  have htL : t∉L := junctionCutSide_excludes_initial hG hrt.symm
  have hCentralSwap := actual_initial_edge_root_swap default (μ r) (μ t) hSep
  have eSwap : s(t,r)=s(r,t) := Sym2.eq_swap
  have hFilter (s : Bool) :
      (rootEdgeList G r).filter (accept s)=(rootEdgeList G t).filter (accept s) :=
    actual_adjacent_root_internal_list_eq hG hrt s
  obtain ⟨ar,br,er,hPr,hIr⟩ := actual_root_central_edge_split hG hrt
  obtain ⟨at',bt,et,hPt,hIt⟩ := actual_root_central_edge_split hG hrt.symm
  have hCentralMoveR : ∀ j∈ar, ∀ P : Measure (∀ v,X v),
      (P.bind (K (r,t))).bind (K j)=(P.bind (K j)).bind (K (r,t)) := by
    intro j hj P
    have hNE := hIr j (List.mem_append_left _ hj)
    have ha := (hPr j hj).1
    have hJR : j.2∉R := (hPr j hj).2.2
    have hJL : j.2∈L := hL.symm ▸ hJR
    have hd : G.dist r j.1<G.dist r j.2 := (mem_rootEdgeList.1 (by rw [er]; exact List.mem_append_left _ hj)).2
    have hLwrite := hWriteL ha hNE hJL ((adjacent_root_internal_orientations_eq hG hrt ha hNE).1 hd)
    have hRwrite : Disjoint (C t\C r) (coordinatesOfCliques C L) := by
      rw [hL]; exact private_child_coordinate_not_on_opposite_edge_side hG C hRI hrt
    exact comm (hRwrite.mono_right (inc hJL)) (hLwrite.mono_right (inc htR)) P
  have hCentralMoveT : ∀ j∈at', ∀ P : Measure (∀ v,X v),
      (P.bind (K (t,r))).bind (K j)=(P.bind (K j)).bind (K (t,r)) := by
    intro j hj P
    have hNE : s(j.1,j.2)≠s(r,t) := by
      rw [← eSwap]; exact hIt j (List.mem_append_left _ hj)
    have ha := (hPt j hj).1
    have hJL : j.2∉L := (hPt j hj).2.2
    have hJR : j.2∈R := hR.symm ▸ hJL
    have hd : G.dist t j.1<G.dist t j.2 := (mem_rootEdgeList.1 (by rw [et]; exact List.mem_append_left _ hj)).2
    have hRwrite := hWriteR ha hNE hJR ((adjacent_root_internal_orientations_eq hG hrt ha hNE).2 hd)
    have hLwrite : Disjoint (C r\C t) (coordinatesOfCliques C R) := by
      rw [hR]; exact private_child_coordinate_not_on_opposite_edge_side hG C hRI hrt.symm
    exact comm (hLwrite.mono_right (inc hJR)) (hRwrite.mono_right (inc hrL)) P
  have hLocal (l : List (I×I))
      (hE : ∀ e∈l, G.Adj e.1 e.2 ∧ s(e.1,e.2)≠s(r,t) ∧ G.dist r e.1<G.dist r e.2) :
      ∀ i j, g i=false → g j=true → i∈l → j∈l → ∀ P : Measure (∀ v,X v),
        (P.bind (K i)).bind (K j)=(P.bind (K j)).bind (K i) := by
    intro i j gi gj hi hj P
    have his : i.2∈L := hL.symm ▸ of_decide_eq_false gi
    have hjs : j.2∈R := of_decide_eq_true gj
    obtain ⟨hiA,hiN,hiD⟩ := hE i hi
    obtain ⟨hjA,hjN,hjD⟩ := hE j hj
    have h₁ := hWriteL hiA hiN his ((adjacent_root_internal_orientations_eq hG hrt hiA hiN).1 hiD)
    have h₂ := hWriteR hjA hjN hjs hjD
    exact comm (h₁.mono_right (inc hjs)) (h₂.mono_right (inc his)) P
  have split (l : List (I×I)) (hE : ∀ e∈l, G.Adj e.1 e.2 ∧ s(e.1,e.2)≠s(r,t) ∧
      G.dist r e.1<G.dist r e.2) (P : Measure (∀ v,X v)) :
      runStateProgram K l P=
        runStateProgram K (l.filter (accept false)) (runStateProgram K (l.filter (accept true)) P) := by
    have eqfalse : l.filter (fun e => !g e)=l.filter (accept false) := by
      apply List.filter_congr
      intro e he
      change (!g e) = decide (s(e.1,e.2)≠s(r,t) ∧ g e=false)
      cases g e
      · have hYes : s(e.1,e.2)≠s(r,t) ∧ (false : Bool)=false := ⟨(hE e he).2.1,rfl⟩
        exact (decide_eq_true hYes).symm
      · have hNo : ¬ (s(e.1,e.2)≠s(r,t) ∧ (true : Bool)=false) := fun h => Bool.noConfusion h.2
        exact (decide_eq_false hNo).symm
    have eqtrue : l.filter g=l.filter (accept true) := by
      apply List.filter_congr
      intro e he
      change g e=decide (s(e.1,e.2)≠s(r,t) ∧ g e=true)
      cases g e
      · have hNo : ¬ (s(e.1,e.2)≠s(r,t) ∧ (false : Bool)=true) := fun h => Bool.noConfusion h.2
        exact (decide_eq_false hNo).symm
      · have hYes : s(e.1,e.2)≠s(r,t) ∧ (true : Bool)=true := ⟨(hE e he).2.1,rfl⟩
        exact (decide_eq_true hYes).symm
    exact (runStateProgram_split_of_commute_on K g l
      (fun i hi j hj gi gj => hLocal l hE i j gi gj hi hj) P).trans (by rw [eqfalse,eqtrue])
  have hEr : ∀ e∈ar++br, G.Adj e.1 e.2 ∧ s(e.1,e.2)≠s(r,t) ∧
      G.dist r e.1<G.dist r e.2 := by
    intro e he
    have hm : e∈rootEdgeList G r := by
      rw [er]
      exact (List.mem_append.1 he).elim (List.mem_append_left _) (fun h =>
        List.mem_append_right _ (List.mem_cons_of_mem _ h))
    exact ⟨(mem_rootEdgeList.1 hm).1,hIr e he,(mem_rootEdgeList.1 hm).2⟩
  have hEt : ∀ e∈at'++bt, G.Adj e.1 e.2 ∧ s(e.1,e.2)≠s(r,t) ∧
      G.dist r e.1<G.dist r e.2 := by
    intro e he
    have hm : e∈rootEdgeList G t := by
      rw [et]
      exact (List.mem_append.1 he).elim (List.mem_append_left _) (fun h =>
        List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have hA := mem_rootEdgeList.1 hm
    have hn : s(e.1,e.2)≠s(r,t) := by rw [← eSwap]; exact hIt e he
    exact ⟨hA.1,hn,(adjacent_root_internal_orientations_eq hG hrt hA.1 hn).2 hA.2⟩
  have filtR (s : Bool) : (ar++br).filter (accept s)=(rootEdgeList G r).filter (accept s) := by
    rw [er,List.filter_append,List.filter_append,List.filter_cons]
    simp [accept]
  have filtT (s : Bool) : (at'++bt).filter (accept s)=(rootEdgeList G t).filter (accept s) := by
    rw [et,List.filter_append,List.filter_append,List.filter_cons]
    simp [accept]
  change runStateProgram K (rootEdgeList G r) (actualRootState default (μ r)) =
    runStateProgram K (rootEdgeList G t) (actualRootState default (μ t))
  have splitR : runStateProgram K (rootEdgeList G r) (actualRootState default (μ r))=
      runStateProgram K (ar++br) ((actualRootState default (μ r)).bind (K (r,t))) := by
    rw [er,runStateProgram_append,runStateProgram_cons,runStateProgram_append,
      runStateProgram_slide_one K (r,t) ar hCentralMoveR]
  have splitT : runStateProgram K (rootEdgeList G t) (actualRootState default (μ t))=
      runStateProgram K (at'++bt) ((actualRootState default (μ t)).bind (K (t,r))) := by
    rw [et,runStateProgram_append,runStateProgram_cons,runStateProgram_append,
      runStateProgram_slide_one K (t,r) at' hCentralMoveT]
  change (actualRootState default (μ r)).bind (K (r,t)) =
    (actualRootState default (μ t)).bind (K (t,r)) at hCentralSwap
  let P := (actualRootState default (μ t)).bind (K (t,r))
  calc
    _ = runStateProgram K (ar++br) P := splitR.trans (congrArg (runStateProgram K (ar++br)) hCentralSwap)
    _ = runStateProgram K ((ar++br).filter (accept false))
        (runStateProgram K ((ar++br).filter (accept true)) P) := split _ hEr _
    _ = runStateProgram K ((rootEdgeList G t).filter (accept false))
        (runStateProgram K ((rootEdgeList G t).filter (accept true)) P) := by
      rw [filtR false,filtR true,hFilter false,hFilter true]
    _ = runStateProgram K ((at'++bt).filter (accept false))
        (runStateProgram K ((at'++bt).filter (accept true)) P) := by
      rw [filtT false,filtT true]
    _ = runStateProgram K (at'++bt) P := (split _ hEt _).symm
    _ = _ := splitT.symm

/-- On the original raw coordinate product, the emitted canonical
law does not depend on the chosen root. -/
theorem actual_canonical_root_independent (hG : G.IsTree)
    (C : I→Set V) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (default : ∀ v,X v)
    (hSep : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    (r t : I) : rootedJunctionPhysicalLaw G C μ default r=rootedJunctionPhysicalLaw G C μ default t := by
  obtain ⟨p⟩ := hG.connected r t
  induction p with
  | nil => rfl
  | cons h _ ih => exact (canonical_root_change_across_edge hG C hRI μ default h (hSep _ _ h)).trans ih

#print axioms canonical_root_change_across_edge
#print axioms actual_canonical_root_independent

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.Quotas
open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω]
section AtomicTierStep

open ProbabilityTheory
open scoped MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace Ω] in
theorem atomMass_measurable [MeasurableEq Y]
    (κ : Kernel X Y) [IsSFiniteKernel κ] :
    Measurable (fun u : X×Y => κ u.1 {u.2}) := by
  let L : Kernel (X×Y) Y := κ.comap Prod.fst measurable_fst
  let D : Set ((X×Y)×Y) := {w | w.1.2 = w.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst.snd measurable_snd
  have hq := Kernel.measurable_kernel_prodMk_left (κ:=L) hD
  have he : (fun u : X×Y => L u (Prod.mk u ⁻¹' D)) =
      (fun u : X×Y => κ u.1 {u.2}) := by
    funext u
    rw [show L u=κ u.1 from rfl]
    congr 1
    ext y
    exact eq_comm
  rwa [he] at hq

omit [MeasurableSpace Ω] in
theorem probability_le_of_ae_large_atoms (μ ν : Measure Y) [IsProbabilityMeasure μ]
    (η : ℝ≥0∞) (hη : η ≠ 0) (hF : η ≠ ∞)
    (h : ∀ᵐ y ∂μ, η ≤ ν {y}) : μ ≤ η⁻¹ • ν := by
  apply Measure.le_iff.mpr
  intro A _hA
  rw [Measure.smul_apply,smul_eq_mul]
  by_cases hz : μ A=0
  · rw [hz]
    exact bot_le
  have hw : ∃ x ∈ A, η≤ν {x} := by
    by_contra! hN
    have hh : ∀ᵐ x ∂μ, x∉A := h.mono fun x hx hxA => (hN x hxA).not_ge hx
    have h00 : μ A=0 := by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hh
    exact hz h00
  obtain ⟨y,hy,hW⟩ := hw
  have hh : η ≤ ν A := hW.trans (measure_mono (singleton_subset_iff.mpr hy))
  calc
    μ A ≤ μ univ := measure_mono (subset_univ _)
    _ = 1 := measure_univ
    _ = η⁻¹*η := (ENNReal.inv_mul_cancel hη hF).symm
    _ ≤ _ := mul_le_mul_right hh _

omit [MeasurableSpace Ω] in
theorem atom_tier_compProd_step [MeasurableEq Y]
    (B U : Measure X) [SFinite B] [SFinite U]
    (κ ℓ : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel ℓ]
    (η M : ℝ≥0∞) (hη : η ≠ 0) (hF : η ≠ ∞) (hB : B ≤ M • U)
    (hFloor : ∀ᵐ z ∂B ⊗ₘ κ, η ≤ ℓ z.1 {z.2}) :
    B ⊗ₘ κ ≤ (M*η⁻¹) • (U ⊗ₘ ℓ) := by
  have hF' := (Measure.ae_compProd_iff
    (measurableSet_le measurable_const (atomMass_measurable ℓ))).mp hFloor
  have hDom : ∀ᵐ x ∂B, κ x ≤ η⁻¹ • ℓ x :=
    hF'.mono fun x hx => probability_le_of_ae_large_atoms (κ x) (ℓ x) η hη hF hx
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.compProd_apply hA,Measure.smul_apply,smul_eq_mul,Measure.compProd_apply hA]
  have hL : Measurable (fun x => ℓ x (Prod.mk x ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left hA
  calc
    _ ≤ ∫⁻ x, η⁻¹ * ℓ x (Prod.mk x ⁻¹' A) ∂B :=
      lintegral_mono_ae (hDom.mono fun x hx => Measure.le_iff'.mp hx _)
    _ = η⁻¹ * ∫⁻ x,ℓ x (Prod.mk x ⁻¹' A) ∂B := lintegral_const_mul _ hL
    _ ≤ η⁻¹ * ∫⁻ x,ℓ x (Prod.mk x ⁻¹' A) ∂(M • U) :=
      mul_le_mul_right (lintegral_mono' hB le_rfl) _
    _ = _ := by rw [lintegral_smul_measure,smul_eq_mul]; ac_rfl

omit [MeasurableSpace Ω] in
theorem actual_law_atom_tier_step [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]
    (ρ : Measure (X×Y)) [IsFiniteMeasure ρ] (U : Measure X) [SFinite U]
    (ℓ : Kernel X Y) [IsMarkovKernel ℓ]
    (η M : ℝ≥0∞) (hη : η ≠ 0) (hF : η ≠ ∞) (hB : ρ.fst ≤ M • U)
    (hFloor : ∀ᵐ z ∂ρ, η ≤ ℓ z.1 {z.2}) :
    ρ ≤ (M*η⁻¹) • (U ⊗ₘ ℓ) := by
  rw [← ρ.disintegrate ρ.condKernel] at hFloor ⊢
  exact atom_tier_compProd_step _ _ ρ.condKernel ℓ η M hη hF hB hFloor

#print axioms atomMass_measurable
#print axioms actual_law_atom_tier_step

omit [MeasurableSpace Ω] in
theorem parent_first_atomic_tier
    {H Y : ℕ → Type*} [∀ n, MeasurableSpace (H n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, StandardBorelSpace (Y n)] [∀ n, Nonempty (Y n)] [∀ n, MeasurableEq (Y n)]
    (e : (n : ℕ) → H (n+1) ≃ᵐ (H n × Y n))
    (P ρ : (n : ℕ) → Measure (H n)) [∀ n, IsFiniteMeasure (P n)] [∀ n, IsFiniteMeasure (ρ n)]
    (κ : (n : ℕ) → Kernel (H n) (Y n)) [∀ n, IsMarkovKernel (κ n)]
    (η : ℝ≥0∞) (hη : η ≠ 0) (hF : η ≠ ∞)
    (hRoot : ρ 0 ≤ P 0)
    (hP : ∀ n, (P (n+1)).map (e n) = P n ⊗ₘ κ n)
    (hρ : ∀ n, ((ρ (n+1)).map (e n)).fst = ρ n)
    (hFloor : ∀ n, ∀ᵐ z ∂(ρ (n+1)).map (e n), η ≤ κ n z.1 {z.2}) :
    ∀ n, ρ n ≤ η⁻¹ ^ n • P n := by
  intro n
  induction n with
  | zero => simpa using hRoot
  | succ n ih =>
    have hn := actual_law_atom_tier_step ((ρ (n+1)).map (e n)) (P n) (κ n)
      η (η⁻¹ ^ n) hη hF (by rw [hρ n]; exact ih) (hFloor n)
    rw [← hP n,← pow_succ,← Measure.map_smul (η⁻¹ ^ (n+1)) (e n).measurable.aemeasurable] at hn
    apply Measure.le_iff.2
    intro A hA
    have hAE : MeasurableSet ((e n).symm ⁻¹' A) := (e n).symm.measurable hA
    have hh := Measure.le_iff.mp hn ((e n).symm ⁻¹' A) hAE
    simp only [Measure.map_apply (e n).measurable hAE,← Set.preimage_comp,MeasurableEquiv.symm_comp_self,
      preimage_id] at hh
    exact hh

#print axioms parent_first_atomic_tier

end AtomicTierStep
end InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory Classical ENNReal

variable {V : Type*} [Countable V] {X : V→Type*}
  [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

noncomputable def truncateState (default : ∀ v,X v) (A : Set V) (x : ∀ v,X v) : ∀ v,X v :=
  stateOverwrite A (default,stateRead A x)

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem truncateState_measurable (default : ∀ v,X v) (A : Set V) :
    Measurable (truncateState default A) :=
  (stateOverwrite_measurable A).comp (measurable_const.prodMk (stateRead_measurable A))

omit [Countable V] [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem truncateState_read (default : ∀ v,X v) {A B : Set V} (h : B⊆A) (x : ∀ v,X v) :
    stateRead B (truncateState default A x)=stateRead B x := by
  funext v
  simp [stateRead,truncateState,stateOverwrite,h v.property]

omit [Countable V] [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem truncateState_attach (default : ∀ v,X v) {H B S : Set V} (h : H∩B=S) (x : ∀ v,X v) :
    stateOverwrite (B\S) (truncateState default H x,stateRead (B\S) x)=truncateState default (H∪B) x := by
  funext v
  by_cases hv : v∈H
  · have hu : v∈H∪B := Or.inl hv
    have hn : v∉B\S := fun hz => hz.2 (h ▸ (show v∈H∩B from ⟨hv,hz.1⟩))
    simp [truncateState,stateOverwrite,stateRead,hv,hn,hu]
  by_cases hb : v∈B
  · have hu : v∈H∪B := Or.inr hb
    have hs : v∉S := fun hs => hv (show v∈H∩B from h.symm ▸ hs).1
    have hy : v∈B\S := ⟨hb,hs⟩
    simp [truncateState,stateOverwrite,stateRead,hy,hu]
  · have hn : v∉B\S := fun hz => hb hz.1
    have hu : v∉H∪B := fun hh => hh.elim hv hb
    simp [truncateState,stateOverwrite,hv,hn,hu]

theorem actualSeparatorStateStep_mass {B S : Set V} (h : S⊆B)
    (μ : Measure (CoordinateRecord B X)) [IsFiniteMeasure μ] (P : Measure (∀ v,X v)) :
    (P.bind (actualSeparatorStateStep h μ)) univ=P univ := by
  let κ := stdCondKernel (μ.map (boundaryChildRead h))
  let ℓ := κ.comap (stateRead S) (stateRead_measurable S)
  have hw : Measurable (stateOverwrite (X := X) (B\S)) := stateOverwrite_measurable _
  have hm := actualSeparatorStateStep_measurable h μ
  rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  have eq (x : ∀ v,X v) : actualSeparatorStateStep h μ x univ=1 := by
    change ((ℓ x).map (fun y => stateOverwrite (B\S) (x,y))) univ=1
    have hW : Measurable (fun y => stateOverwrite (B\S) (x,y)) := hw.comp measurable_prodMk_left
    rw [Measure.map_apply hW MeasurableSet.univ,preimage_univ,measure_univ]
  simp_rw [eq,lintegral_const,one_mul]

/-- One exact threshold step on the original physical coordinates.
The previous state is a truncation of the considered sublaw. No
kernel domination or independence of the considered law is assumed. -/
theorem physical_state_atomic_attachment {H B S : Set V}
    (h : H∩B=S) (hS : S⊆B) (default : ∀ v,X v)
    (μ : Measure (CoordinateRecord B X)) [IsFiniteMeasure μ]
    (ρ P : Measure (∀ v,X v)) [IsFiniteMeasure ρ] [IsFiniteMeasure P]
    (η M : ℝ≥0∞) (hη : η≠0) (hn : η≠∞)
    (hDom : ρ.map (truncateState default H)≤M • P)
    (hAtom : ∀ᵐ x ∂ρ, η≤conditionalStandard (μ.map (boundaryChildRead hS))
      (stateRead S x) {stateRead (B\S) x}) :
    ρ.map (truncateState default (H∪B))≤(M*η⁻¹) • P.bind (actualSeparatorStateStep hS μ) := by
  let κ := stdCondKernel (μ.map (boundaryChildRead hS))
  let K := κ.comap (stateRead S) (stateRead_measurable S)
  let f (x : ∀ v,X v) := (truncateState default H x,stateRead (B\S) x)
  have mf : Measurable f := (truncateState_measurable default H).prodMk (stateRead_measurable _)
  let γ := ρ.map f
  have fst : γ.fst=ρ.map (truncateState default H) := by
    change (ρ.map f).map Prod.fst=_
    rw [Measure.map_map measurable_fst mf]
    rfl
  have ha : ∀ᵐ z ∂γ, η≤K z.1 {z.2} := by
    have m : MeasurableSet {z : _×CoordinateRecord (B\S) X | η≤K z.1 {z.2}} :=
      measurableSet_le measurable_const (Quotas.atomMass_measurable K)
    apply (ae_map_iff mf.aemeasurable m).2
    filter_upwards [hAtom] with x hx
    change η≤conditionalStandard (μ.map (boundaryChildRead hS))
      (stateRead S (truncateState default H x)) {stateRead (B\S) x}
    rw [truncateState_read default (h.symm.subset.trans inter_subset_left)]
    exact hx
  have hd := Quotas.actual_law_atom_tier_step γ P K η M hη hn (fst.symm ▸ hDom) ha
  have mW := stateOverwrite_measurable (X := X) (B\S)
  have hh := Measure.map_mono hd mW
  rw [Measure.map_smul _ mW.aemeasurable] at hh
  have hmap : γ.map (stateOverwrite (B\S))=ρ.map (truncateState default (H∪B)) := by
    change (ρ.map f).map (stateOverwrite (B\S))=_
    rw [Measure.map_map mW mf]
    congr 1
    funext x
    exact truncateState_attach default h x
  have hbind : (P ⊗ₘ K).map (stateOverwrite (B\S))=P.bind (actualSeparatorStateStep hS μ) := by
    have e := stateAttach_map_compProd P K id measurable_id _ mW K (fun _ => rfl)
    rw [Measure.map_id] at e
    exact e.symm
  rwa [hmap,hbind] at hh

#print axioms physical_state_atomic_attachment

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory Classical ENNReal

section PhysicalCompProdMaps
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem physical_compProd_push_left (P : Measure A) [SFinite P] (f : A→B) (mf : Measurable f)
    (κ : Kernel B C) [IsSFiniteKernel κ] :
    (P ⊗ₘ (κ.comap f mf)).map (fun z : A×C => (f z.1,z.2))=(P.map f) ⊗ₘ κ := by
  have m : Measurable (fun z : A×C => (f z.1,z.2)) := (mf.comp measurable_fst).prodMk measurable_snd
  ext E mE
  rw [Measure.map_apply m mE,Measure.compProd_apply (m mE),Measure.compProd_apply mE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := κ) mE) mf]
  rfl

end PhysicalCompProdMaps

section ActualKernelMarginals
variable {V : Type*} [Countable V] {X : V→Type*}
  [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

theorem actualSeparatorStateStep_as_joint {B S : Set V} (h : S⊆B)
    (μ : Measure (CoordinateRecord B X)) (P : Measure (∀ v,X v)) [SFinite P] :
    let κ := stdCondKernel (μ.map (boundaryChildRead h))
    let K := κ.comap (stateRead S) (stateRead_measurable S)
    P.bind (actualSeparatorStateStep h μ)=(P ⊗ₘ K).map (stateOverwrite (B\S)) := by
  let K := (stdCondKernel (μ.map (boundaryChildRead h))).comap (stateRead S) (stateRead_measurable S)
  let w := stateOverwrite (X := X) (B\S)
  have mW : Measurable w := stateOverwrite_measurable _
  have e := stateAttach_map_compProd P K id measurable_id w mW K (fun _ => rfl)
  rw [Measure.map_id] at e
  exact e

theorem actualSeparatorStateStep_keeps_read {A B S : Set V} (hS : S⊆B)
    (μ : Measure (CoordinateRecord B X)) (P : Measure (∀ v,X v)) [SFinite P]
    (h : Disjoint A (B\S)) :
    (P.bind (actualSeparatorStateStep hS μ)).map (stateRead A)=P.map (stateRead A) := by
  rw [actualSeparatorStateStep_as_joint,Measure.map_map (stateRead_measurable A) (stateOverwrite_measurable _)]
  have eq : stateRead (X := X) A ∘ stateOverwrite (B\S)=(stateRead A) ∘ Prod.fst := by
    funext z
    exact stateRead_preserved_by_disjoint_write h z.1 z.2
  rw [eq,← Measure.map_map (stateRead_measurable A) measurable_fst]
  apply congrArg (fun Q : Measure (∀ v,X v) => Q.map (stateRead A))
  exact Measure.fst_compProd _ _

/-- The child law is recovered exactly from any state measure whose
separator marginal is the prescribed one. -/
theorem actualSeparatorStateStep_child_law {B S : Set V} (hS : S⊆B)
    (μ : Measure (CoordinateRecord B X)) [IsFiniteMeasure μ]
    (P : Measure (∀ v,X v)) [SFinite P]
    (hSep : P.map (stateRead S)=(μ.map (boundaryChildRead hS)).fst) :
    (P.bind (actualSeparatorStateStep hS μ)).map (stateRead B)=μ := by
  let E := splitCoordinateRecord (X := X) hS (sdiff_subset : B\S⊆B)
    (show B⊆S∪(B\S) from fun d hd => if hs : d∈S then Or.inl hs else Or.inr ⟨hd,hs⟩)
    (disjoint_sdiff_right)
  let κ := stdCondKernel (μ.map (boundaryChildRead hS))
  let K := κ.comap (stateRead S) (stateRead_measurable S)
  let f (z : (∀ v,X v)×CoordinateRecord (B\S) X) := (stateRead S z.1,z.2)
  have mf : Measurable f := ((stateRead_measurable S).comp measurable_fst).prodMk measurable_snd
  have eq : stateRead (X := X) B ∘ stateOverwrite (B\S)=E.symm ∘ f := by
    funext z
    apply E.injective
    change E (stateRead B (stateOverwrite (B\S) z))=E (E.symm (f z))
    rw [E.apply_symm_apply]
    apply Prod.ext
    · funext v
      have hn : v.val∉B\S := fun h => h.2 v.property
      change stateOverwrite (B\S) z v.val=z.1 v.val
      simp [stateOverwrite,hn]
    · funext v
      have he : v.val∈B\S := v.property
      change stateOverwrite (B\S) z v.val=z.2 v
      simp [stateOverwrite,he]
  rw [actualSeparatorStateStep_as_joint,
      Measure.map_map (stateRead_measurable B) (stateOverwrite_measurable _),eq,
      ← Measure.map_map E.symm.measurable mf,
      show (P ⊗ₘ K).map f=(P.map (stateRead S)) ⊗ₘ κ from
        physical_compProd_push_left P (stateRead S) (stateRead_measurable S) κ,
      hSep,show (μ.map (boundaryChildRead hS)).fst ⊗ₘ κ=
        μ.map (boundaryChildRead hS) from (conditionalStandard_compProd _).symm,
      Measure.map_map E.symm.measurable (measurable_boundaryChildRead hS)]
  have hE : E.symm ∘ boundaryChildRead (X := X) hS=id := E.symm_comp_self
  rw [hE,Measure.map_id]

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem actualRootState_root_law {B : Set V} (default : ∀ v,X v)
    (μ : Measure (CoordinateRecord B X)) : (actualRootState default μ).map (stateRead B)=μ := by
  have hW : Measurable (fun z => stateOverwrite B (default,z)) :=
    (stateOverwrite_measurable B).comp (measurable_const.prodMk measurable_id)
  unfold actualRootState
  rw [Measure.map_map (stateRead_measurable B) hW]
  have hA : stateRead B ∘ (fun z => stateOverwrite B (default,z))=id := by
    funext x v
    simp [stateRead,stateOverwrite,v.property]
  rw [hA,Measure.map_id]

#print axioms actualSeparatorStateStep_child_law

end ActualKernelMarginals
end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

noncomputable def rootedProgramPrefixLaw
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) (default : ∀ v,X v)
    (r : I) (pre : List (I×I)) : Measure (∀ v,X v) :=
  let K (e : I×I) := actualSeparatorStateStep (inter_subset_right : C e.1∩C e.2⊆C e.2) (μ e.2)
  runStateProgram K pre (actualRootState default (μ r))

omit [Fintype I] in
theorem rootedProgramPrefixLaw_snoc
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) (default : ∀ v,X v)
    (r : I) (pre : List (I×I)) (e : I×I) :
    rootedProgramPrefixLaw C μ default r (pre++[e])=(rootedProgramPrefixLaw C μ default r pre).bind
      (actualSeparatorStateStep (inter_subset_right : C e.1∩C e.2⊆C e.2) (μ e.2)) := by
  unfold rootedProgramPrefixLaw
  rw [runStateProgram_append,runStateProgram_cons]
  rfl

omit [Fintype I] in
theorem rootedProgramPrefixLaw_mass
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (default : ∀ v,X v) (r : I) (pre : List (I×I)) :
    (rootedProgramPrefixLaw C μ default r pre) univ=(μ r) univ := by
  induction pre using List.reverseRecOn with
  | nil =>
    change ((μ r).map (fun z => stateOverwrite (C r) (default,z))) univ=(μ r) univ
    have m : Measurable (fun z => stateOverwrite (C r) (default,z)) :=
      (stateOverwrite_measurable _).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply m MeasurableSet.univ,preimage_univ]
  | append_singleton pre e ih =>
    rw [rootedProgramPrefixLaw_snoc,actualSeparatorStateStep_mass,ih]

theorem rootedProgramPrefixLaw_keeps_cliques
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (default : ∀ v,X v)
    (hSep : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    (r : I) (pre post : List (I×I)) (h : rootEdgeList G r=pre++post) :
    ∀ i∈visitedCliques r pre, (rootedProgramPrefixLaw C μ default r pre).map (stateRead (C i))=μ i := by
  induction pre using List.reverseRecOn generalizing post with
  | nil =>
    intro i hi
    have e : i=r := by simpa [visitedCliques] using hi
    subst i
    exact actualRootState_root_law default (μ r)
  | append_singleton pre e ih =>
    have h' : rootEdgeList G r=pre++e::post := by simpa only [List.append_assoc,List.singleton_append] using h
    have eAdj : G.Adj e.1 e.2 := (mem_rootEdgeList.1 (by rw [h']; exact List.mem_append_right _ (List.mem_cons_self ..))).1
    obtain ⟨hPar,he⟩ := rootEdgeList_parent_first_overlap hG C hRI h'
    let H := stateHeadCoordinates C r pre
    let S := C e.1∩C e.2
    let P := rootedProgramPrefixLaw C μ default r pre
    let hS : S⊆C e.2 := inter_subset_right
    have : IsFiniteMeasure P := ⟨(rootedProgramPrefixLaw_mass C μ default r pre).trans_lt
      (measure_lt_top (μ r) univ)⟩
    have hP (i : I) (hi : i∈visitedCliques r pre) : P.map (stateRead (C i))=μ i := ih _ h' i hi
    intro i hi
    rw [rootedProgramPrefixLaw_snoc]
    by_cases hh : i=e.2
    · subst i
      apply actualSeparatorStateStep_child_law
      have hL : P.map (stateRead S)=(μ e.1).map (restrictRecord (inter_subset_left : S⊆C e.1)) := by
        rw [← hP _ hPar,Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _)]
        rfl
      rw [hL,hSep _ _ eAdj]
      change (μ e.2).map (restrictRecord hS)=((μ e.2).map (boundaryChildRead hS)).map Prod.fst
      rw [Measure.map_map measurable_fst (measurable_boundaryChildRead hS)]
      rfl
    · have hOld : i∈visitedCliques r pre := by
        obtain hR | ⟨f,hf,hfi⟩ := hi
        · exact Or.inl hR
        obtain hf | hf := List.mem_append.1 hf
        · exact Or.inr ⟨f,hf,hfi⟩
        · have ee := List.mem_singleton.1 hf
          exact (hh (hfi.symm.trans (congrArg Prod.snd ee))).elim
      have hDis : Disjoint (C i) (C e.2\S) := by
        apply Set.disjoint_left.2
        intro d hd hd'
        have x : d∈H∩C e.2 := ⟨mem_coordinatesOfCliques.2 ⟨i,hOld,hd⟩,hd'.1⟩
        have hh : H∩C e.2=S := he
        exact hd'.2 (hh ▸ x)
      rw [actualSeparatorStateStep_keeps_read _ _ _ hDis]
      exact hP i hOld

theorem rootedJunctionPhysicalLaw_clique_marginals
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (default : ∀ v,X v)
    (hSep : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))) (r i : I) :
    (rootedJunctionPhysicalLaw G C μ default r).map (stateRead (C i))=μ i :=
  rootedProgramPrefixLaw_keeps_cliques hG C hRI μ default hSep r (rootEdgeList G r) []
    (List.append_nil _).symm i (by rw [rootEdgeList_all_cliques_visited hG]; exact mem_univ _)

theorem actual_root_atomic_domination
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (default : ∀ v,X v) (r : I)
    (ρ : Measure (∀ v,X v)) [IsFiniteMeasure ρ]
    (η : ℝ≥0∞) (hη : η≠0) (hFin : η≠∞)
    (hRoot : ρ.map (stateRead (C r))≤μ r)
    (hAtoms : ∀ e∈rootEdgeList G r,
      ∀ᵐ x ∂ρ, η≤conditionalStandard
        ((μ e.2).map (boundaryChildRead (inter_subset_right : C e.1∩C e.2⊆C e.2)))
        (stateRead (C e.1∩C e.2) x) {stateRead (C e.2\(C e.1∩C e.2)) x}) :
    ρ≤η⁻¹^(Fintype.card I-1) • rootedJunctionPhysicalLaw G C μ default r := by
  have hI : ∀ pre post : List (I×I), rootEdgeList G r=pre++post →
      ρ.map (truncateState default (stateHeadCoordinates C r pre))≤
        η⁻¹^pre.length • rootedProgramPrefixLaw C μ default r pre := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro post h'
      change _ ≤ η⁻¹^0 • actualRootState default (μ r)
      rw [pow_zero,one_smul,stateHeadCoordinates_nil]
      unfold actualRootState truncateState
      have hW : Measurable (fun z => stateOverwrite (C r) (default,z)) :=
        (stateOverwrite_measurable _).comp (measurable_const.prodMk measurable_id)
      have hM := Measure.map_mono hRoot hW
      rw [Measure.map_map hW (stateRead_measurable _)] at hM
      exact hM
    | append_singleton pre e ih =>
      intro post h
      have h' : rootEdgeList G r=pre++e::post := by simpa only [List.append_assoc,List.singleton_append] using h
      have hm : e∈rootEdgeList G r := by rw [h']; exact List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨_,hO⟩ := rootEdgeList_parent_first_overlap hG C hRI h'
      let P := rootedProgramPrefixLaw C μ default r pre
      have : IsFiniteMeasure P := ⟨(rootedProgramPrefixLaw_mass C μ default r pre).trans_lt
        (measure_lt_top (μ r) univ)⟩
      have hh := physical_state_atomic_attachment hO
        (inter_subset_right : C e.1∩C e.2⊆C e.2) default (μ e.2) ρ P η (η⁻¹^pre.length)
        hη hFin (ih _ h') (hAtoms e hm)
      rw [rootedProgramPrefixLaw_snoc,stateHeadCoordinates_snoc]
      simpa only [List.length_append,List.length_singleton,pow_succ] using hh
  have E : stateHeadCoordinates C r (rootEdgeList G r)=univ := by
    unfold stateHeadCoordinates
    rw [rootEdgeList_all_cliques_visited hG]
    exact eq_univ_iff_forall.2 (fun d => by obtain ⟨i,hi⟩ := cov d; exact mem_coordinatesOfCliques.2 ⟨i,mem_univ _,hi⟩)
  have hT : truncateState default univ=id := by funext x v; simp [truncateState,stateOverwrite,stateRead]
  change ρ≤η⁻¹^(Fintype.card I-1) • rootedProgramPrefixLaw C μ default r (rootEdgeList G r)
  simpa only [E,hT,Measure.map_id,rootEdgeList_length hG] using hI (rootEdgeList G r) [] (List.append_nil _).symm

#print axioms rootedJunctionPhysicalLaw_clique_marginals
#print axioms actual_root_atomic_domination

end InvariantsUniversality.Transport.JunctionGeometry

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace InvariantsUniversality.Transport.JunctionGeometry

variable {I : Type*} [Fintype I] {X : I→Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

def finiteCliqueCouplingBody (μ : ∀ i, ProbabilityMeasure (X i)) :
    Set (ProbabilityMeasure (∀ i, X i)) :=
  {π | ∀ i, π.map (fun x => x i)=μ i}

theorem finiteCliqueCouplingBody_isCompact (μ : ∀ i, ProbabilityMeasure (X i)) :
    IsCompact (finiteCliqueCouplingBody μ) := by
  let T := finiteCliqueCouplingBody μ
  have hClosed : IsClosed T := by
    have hT : T = ⋂ i, {π : ProbabilityMeasure (∀ i,X i) | π.map (fun x => x i)=μ i} := by
      ext π
      simp [T,finiteCliqueCouplingBody]
    rw [hT]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (ProbabilityMeasure.continuous_map (continuous_apply i)) continuous_const
  change IsCompact T
  rw [← hClosed.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  let N : ℝ≥0∞ := Fintype.card I+1
  have hn : N ≠ ∞ := by simp [N]
  have hδ : 0<ε/N := ENNReal.div_pos hε.ne' hn
  have hk (i : I) : ∃ K : Set (X i), IsCompact K ∧ (μ i : Measure (X i)) Kᶜ ≤ ε/N := by
    obtain ⟨K,hK,hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := (μ i : Measure (X i)))) _ hδ
    exact ⟨K,hK,hμ _ (mem_singleton _)⟩
  choose K hK hμ using hk
  refine ⟨univ.pi K,isCompact_univ_pi hK,?_⟩
  rintro _ ⟨π,hπ,rfl⟩
  have e : (univ.pi K)ᶜ = ⋃ i, (fun x : ∀ i, X i => x i) ⁻¹' (K i)ᶜ := by
    ext x
    simp [Classical.not_forall]
  rw [e]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  have hb i : (π : Measure (∀ i,X i)) ((fun x : ∀ i,X i => x i) ⁻¹' (K i)ᶜ) ≤ ε/N := by
    rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl]
    have h := congrArg (fun ζ : ProbabilityMeasure (X i) => (ζ : Measure (X i))) (hπ i)
    change (π : Measure (∀ i,X i)).map (fun x => x i) = (μ i : Measure (X i)) at h
    rw [h]
    exact hμ i
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hN : (Fintype.card I : ℝ≥0∞)≤N := le_self_add
  exact (mul_le_mul' hN le_rfl).trans ENNReal.mul_div_le

#print axioms finiteCliqueCouplingBody_isCompact

/-- A clopen event on the synchronized clique records is read continuously
by actual evaluation, not by a replacement payoff. -/
theorem clopen_probability_readout_continuous
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {A : Set E} (hA : IsClopen A) :
    Continuous (fun π : ProbabilityMeasure E => (π : Measure E).real A) := by
  let g : C(E,ℝ) := ⟨A.indicator (fun _ => 1),hA.continuous_indicator continuous_const⟩
  have hb : ∀ x y : E, dist (g x) (g y) ≤ 1 := by
    intro x y
    change |A.indicator (fun _ => (1:ℝ)) x-A.indicator (fun _ => (1:ℝ)) y| ≤ 1
    by_cases hx : x∈A <;> by_cases hy : y∈A <;> simp [hx,hy]
  let f : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.mkOfBound g 1 hb
  have hf := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  convert hf using 1
  funext π
  change (π : Measure E).real A=∫ x, A.indicator (fun _ => (1:ℝ)) x ∂(π : Measure E)
  rw [integral_indicator hA.2.measurableSet,setIntegral_const]
  simp only [smul_eq_mul,mul_one]

/-- Compact true joint laws after synchronization by countably many
pointwise clopen agreements; all finite flags may be evaluated exactly. -/
theorem finiteCliqueCoupling_clopen_max
    (μ : ∀ i, ProbabilityMeasure (X i)) {J : Type*} (A : J → Set (∀ i,X i))
    (hA : ∀ j, IsClopen (A j)) {B : Set (∀ i,X i)} (hB : IsClopen B)
    (hn : ∃ π ∈ finiteCliqueCouplingBody μ, ∀ j, (π : Measure (∀ i,X i)).real (A j)=1) :
    ∃ π ∈ finiteCliqueCouplingBody μ, (∀ j, (π : Measure (∀ i,X i)).real (A j)=1) ∧
      ∀ η ∈ finiteCliqueCouplingBody μ, (∀ j, (η : Measure (∀ i,X i)).real (A j)=1) →
        (η : Measure (∀ i,X i)) B ≤ (π : Measure (∀ i,X i)) B := by
  let T := finiteCliqueCouplingBody μ ∩ ⋂ j, {π : ProbabilityMeasure (∀ i,X i) |
    (π : Measure (∀ i,X i)).real (A j)=1}
  have ht : IsCompact T := (finiteCliqueCouplingBody_isCompact μ).inter_right
    (isClosed_iInter (fun j => isClosed_eq (clopen_probability_readout_continuous (hA j)) continuous_const))
  have hN : T.Nonempty := by
    obtain ⟨π,hπ,h⟩ := hn
    exact ⟨π,hπ,mem_iInter.2 h⟩
  obtain ⟨π,hπ,hm⟩ := ht.exists_isMaxOn hN (clopen_probability_readout_continuous hB).continuousOn
  refine ⟨π,hπ.1,?_,fun η hη he => ?_⟩
  · intro j
    have h : π∈{ρ : ProbabilityMeasure (∀ i,X i) | (ρ : Measure (∀ i,X i)).real (A j)=1} :=
      Set.mem_iInter.1 hπ.2 j
    exact h
  have h := hm (show η∈T from ⟨hη,mem_iInter.2 he⟩)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h

#print axioms finiteCliqueCoupling_clopen_max

/-- A countable panel of genuinely Borel readings can be made continuous
without changing any event or law on its source. -/
theorem jointlyBorel_polish_refinement
    {A J : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Countable J]
    {B : J→Type*} [∀ j, MeasurableSpace (B j)]
    [∀ j, TopologicalSpace (B j)] [∀ j, SecondCountableTopology (B j)]
    [∀ j, OpensMeasurableSpace (B j)] (r : ∀ j, A→B j)
    (hr : ∀ j, Measurable (r j)) :
    ∃ t : TopologicalSpace A, @PolishSpace A t ∧ @BorelSpace A t ‹MeasurableSpace A› ∧
      ∀ j, @Continuous A (B j) t _ (r j) := by
  let U := upgradeStandardBorel A
  let r' (x : A) (j : J) := r j x
  have hm : Measurable r' := measurable_pi_iff.2 hr
  obtain ⟨t,hlt,hf,ht⟩ := hm.exists_continuous
  refine ⟨t,ht,?_,fun j => (@continuous_apply J B _ j).comp hf⟩
  exact ⟨(eq_borel_upgradeStandardBorel (α := A)).trans (borel_eq_borel_of_le ht U.toPolishSpace hlt).symm⟩

#print axioms jointlyBorel_polish_refinement

section BorelJunctionOptimizer

variable {I J D F : Type*} [Fintype I] [Countable J] [Countable D] [Finite F]
    {X : I→Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]

def finiteCliqueBorelBody (μ : ∀ i, ProbabilityMeasure (X i))
    (consistent : Set (∀ i,X i)) : Set (ProbabilityMeasure (∀ i, X i)) :=
  {π | (∀ i, π.map (fun x => x i)=μ i) ∧ (∀ᵐ x ∂(π : Measure (∀ i,X i)), x∈consistent)}

/-- Maximum finite Boolean flag mass among genuine joint physical
records. Each separator agreement can use countably many original
Borel bits, and the topology changes no σ-field. -/
theorem finiteCliqueBorelBody_attains
    (μ : ∀ i, ProbabilityMeasure (X i))
    (r : ∀ i, J→X i→Bool) (hr : ∀ i j, Measurable (r i j))
    (ι₀ ι₁ : D→I) (j₀ j₁ : D→J)
    (ιf : F→I) (jf : F→J) (S : Set (F→Bool)) :
    let A (d : D) := {x : ∀ i,X i | r (ι₀ d) (j₀ d) (x (ι₀ d)) = r (ι₁ d) (j₁ d) (x (ι₁ d))}
    let B := (fun (x : ∀ i,X i) (f : F) => r (ιf f) (jf f) (x (ιf f))) ⁻¹' S
    let T := finiteCliqueBorelBody μ (⋂ d, A d)
    T.Nonempty → ∃ π ∈ T, ∀ η ∈ T, (η : Measure (∀ i,X i)) B ≤ (π : Measure (∀ i,X i)) B := by
  let A (d : D) := {x : ∀ i,X i | r (ι₀ d) (j₀ d) (x (ι₀ d)) = r (ι₁ d) (j₁ d) (x (ι₁ d))}
  let B := (fun (x : ∀ i,X i) (f : F) => r (ιf f) (jf f) (x (ιf f))) ⁻¹' S
  let T := finiteCliqueBorelBody μ (⋂ d, A d)
  change T.Nonempty → _
  intro hn
  choose t ht hb hc using fun i : I =>
    (jointlyBorel_polish_refinement (fun j : J => r i j) (hr i))
  let _ : ∀ i, TopologicalSpace (X i) := t
  let _ : ∀ i, PolishSpace (X i) := ht
  let _ : ∀ i, BorelSpace (X i) := hb
  have hA (d : D) : IsClopen (A d) := by
    let Fd (x : ∀ i,X i) := (r (ι₀ d) (j₀ d) (x (ι₀ d)),r (ι₁ d) (j₁ d) (x (ι₁ d)))
    have hF : Continuous Fd := ((hc _ _).comp (continuous_apply _)).prodMk
      ((hc _ _).comp (continuous_apply _))
    exact (show IsClopen {p : Bool×Bool | p.1=p.2} from isClopen_discrete _).preimage hF
  have hB : IsClopen B := by
    have hF : Continuous (fun (x : ∀ i,X i) (f : F) => r (ιf f) (jf f) (x (ιf f))) :=
      continuous_pi (fun f => (hc _ _).comp (continuous_apply (ιf f)))
    exact (isClopen_discrete S).preimage hF
  have hh (π : ProbabilityMeasure (∀ i,X i)) :
      π∈T ↔ π∈finiteCliqueCouplingBody μ ∧
          ∀ d, (π : Measure (∀ i,X i)).real (A d)=1 := by
    change ((_ : Prop) ∧ _) ↔ (_ ∧ _)
    refine and_congr_right (fun _ => ?_)
    have e : (∀ᵐ x ∂(π : Measure (∀ i,X i)), x ∈ ⋂ d, A d) ↔
        ∀ d, ∀ᵐ x ∂(π : Measure (∀ i,X i)), x ∈ A d := by
      simp only [mem_iInter,ae_all_iff]
    refine e.trans (forall_congr' (fun d => ?_))
    change A d ∈ ae (π : Measure (∀ i,X i)) ↔ _
    rw [mem_ae_iff_prob_eq_one (hA d).2.measurableSet]
    exact ⟨fun h => by simp [measureReal_def,h],fun h => by
      simpa [measureReal_def,ENNReal.toReal_eq_one_iff] using h⟩
  have hn' : ∃ π ∈ finiteCliqueCouplingBody μ, ∀ d, (π : Measure (∀ i,X i)).real (A d)=1 := by
    obtain ⟨π,hπ⟩ := hn
    exact ⟨π,(hh π).1 hπ⟩
  obtain ⟨π,hπ,hAπ,hm⟩ := finiteCliqueCoupling_clopen_max μ A hA hB hn'
  refine ⟨π,(hh π).2 ⟨hπ,hAπ⟩,fun η hη => ?_⟩
  exact hm η ((hh η).1 hη).1 ((hh η).1 hη).2

#print axioms finiteCliqueBorelBody_attains

end BorelJunctionOptimizer

end InvariantsUniversality.Transport.JunctionGeometry

public section
open MeasureTheory Set
open scoped Classical MeasureTheory

namespace InvariantsUniversality.Transport.JunctionGeometry

variable {I V : Type*} {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    {C : I→Set V} {E : I→I→Prop}

abbrev CliqueRecord (C : I→Set V) (i : I) (X : V→Type*) :=
  ∀ v : C i, X v.1

def separatorConsistent (C : I→Set V) (E : I→I→Prop)
    (r : ∀ i, CliqueRecord C i X) : Prop :=
  ∀ i j, E i j → ∀ v (hi : v∈C i) (hj : v∈C j), r i ⟨v,hi⟩ = r j ⟨v,hj⟩

def cliqueTuple (C : I→Set V) (x : ∀ v, X v) : ∀ i, CliqueRecord C i X :=
  fun _ v => x v.1

theorem cliqueTuple_measurable : Measurable (cliqueTuple (X := X) C) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun v => ?_
  exact measurable_pi_apply v.1

omit [∀ v, MeasurableSpace (X v)] in
theorem cliqueTuple_consistent (x : ∀ v, X v) : separatorConsistent C E (cliqueTuple C x) :=
  fun _ _ _ _ _ _ => rfl

theorem separatorConsistent_measurable [Countable I] [Countable V] [∀ v, MeasurableEq (X v)] :
    MeasurableSet {r : ∀ i, CliqueRecord C i X | separatorConsistent C E r} := by
  have H : {r : ∀ i, CliqueRecord C i X | separatorConsistent C E r} =
      ⋂ (i : I) (j : I) (_ : E i j) (v : V) (hi : v∈C i) (hj : v∈C j),
        {r | r i ⟨v,hi⟩ = r j ⟨v,hj⟩} := by ext r; simp [separatorConsistent]
  rw [H]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => MeasurableSet.iInter
    (fun _ => MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun hi =>
      MeasurableSet.iInter (fun hj => ?_))))))
  exact measurableSet_eq_fun ((measurable_pi_apply (⟨v,hi⟩ : C i)).comp (measurable_pi_apply i))
    ((measurable_pi_apply (⟨v,hj⟩ : C j)).comp (measurable_pi_apply j))

/-- Actual clique-record consistency gives exactly the physical record
when every coordinate is covered and its occurrence subgraph is connected. -/
noncomputable def cliqueRecordsMeasurableEquiv
    (hCover : ∀ v, ∃ i, v ∈ C i)
    (hRI : ∀ v (i j : {k : I // v ∈ C k}),
      Relation.ReflTransGen (fun (a b : {k : I // v ∈ C k}) => E a.1 b.1) i j) :
    (∀ v, X v) ≃ᵐ {r : ∀ i, CliqueRecord C i X // separatorConsistent C E r} := by
  classical
  let o (v : V) : {k : I // v ∈ C k} :=
    ⟨Classical.choose (hCover v),Classical.choose_spec (hCover v)⟩
  let read (r : {r : ∀ i, CliqueRecord C i X // separatorConsistent C E r}) (v : V) : X v :=
    r.val (o v).1 ⟨v,(o v).2⟩
  refine
    { toFun := fun x => ⟨cliqueTuple C x, cliqueTuple_consistent x⟩
      invFun := read
      left_inv := fun _ => rfl
      right_inv := ?_
      measurable_toFun := (cliqueTuple_measurable (C := C)).subtype_mk
      measurable_invFun := ?_ }
  · intro r
    apply Subtype.ext
    funext i v
    change r.val (o v.1).1 ⟨v.1,(o v.1).2⟩ = r.val i v
    have hpath := hRI v.1 (o v.1) ⟨i,v.2⟩
    have p (j : {k : I // v.1∈C k}) :
        Relation.ReflTransGen (fun (a b : {k : I // v.1∈C k}) => E a.1 b.1) (o v.1) j →
        r.val (o v.1).1 ⟨v.1,(o v.1).2⟩ = r.val j.1 ⟨v.1,j.2⟩ := by
      intro h
      induction h with
      | refl => rfl
      | tail _ h ij => exact ij.trans (r.property _ _ h _ _ _)
    exact p ⟨i,v.2⟩ hpath
  · exact measurable_pi_iff.mpr (fun v =>
      (measurable_pi_apply (⟨v,(o v).2⟩ : C (o v).1)).comp ((measurable_pi_apply (o v).1).comp measurable_subtype_coe))

#print axioms separatorConsistent_measurable
#print axioms cliqueRecordsMeasurableEquiv

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry

open MeasureTheory Set Filter
open scoped Classical

variable {I V : Type*} [Fintype I] [Countable V]
  {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
  {C : I→Set V} {E : I→I→Prop}
  {F : I→Type*} [∀ i, Finite (F i)]

/-- For the actual running-intersection coordinates the maximum of any
finite local flag event is attained among fully consistent clique laws. -/
theorem separator_consistent_clique_optimizer
    (μ : ∀ i, ProbabilityMeasure (CliqueRecord C i X)) (flag : ∀ i, F i→CliqueRecord C i X→Bool)
    (hflag : ∀ i f, Measurable (flag i f)) (good : Set ((Σ i,F i)→Bool))
    (hn : (finiteCliqueBorelBody μ {r | separatorConsistent C E r}).Nonempty) :
    let B := (fun (x : ∀ i,CliqueRecord C i X) (f : Σ i,F i) => flag f.1 f.2 (x f.1)) ⁻¹' good
    ∃ π ∈ finiteCliqueBorelBody μ {r | separatorConsistent C E r},
      ∀ η ∈ finiteCliqueBorelBody μ {r | separatorConsistent C E r},
        (η : Measure (∀ i,CliqueRecord C i X)) B ≤ (π : Measure (∀ i,CliqueRecord C i X)) B := by
  let J := (V×ℕ) ⊕ (Σ i,F i)
  let D := Σ i : I, Σ j : I, {p : V×ℕ // E i j ∧ p.1 ∈ C i ∧ p.1 ∈ C j}
  let r (i : I) (j : J) (x : CliqueRecord C i X) : Bool :=
    match j with
    | .inl (v,n) => if hv : v ∈ C i then MeasurableSpace.mapNatBool (X v) (x ⟨v,hv⟩) n else false
    | .inr f => if h : f.1=i then flag i (h ▸ f.2) x else false
  have hr (i : I) (j : J) : Measurable (r i j) := by
    cases j with
    | inl p =>
      obtain ⟨v,n⟩ := p
      by_cases h : v ∈ C i
      · have hm : Measurable (fun x : CliqueRecord C i X => MeasurableSpace.mapNatBool (X v) (x ⟨v,h⟩)) :=
          (MeasurableSpace.measurable_mapNatBool (X v)).comp (measurable_pi_apply (⟨v,h⟩ : C i))
        have ht : Measurable (fun x : CliqueRecord C i X => MeasurableSpace.mapNatBool (X v) (x ⟨v,h⟩) n) :=
          (measurable_pi_apply n).comp hm
        simpa only [r,dite_eq_left h] using ht
      · simpa only [r,dite_eq_right h] using (measurable_const : Measurable (fun _ : CliqueRecord C i X => false))
    | inr p =>
      by_cases h : p.1=i
      · simpa only [r,dite_eq_left h] using hflag i (h ▸ p.2)
      · simpa only [r,dite_eq_right h] using (measurable_const : Measurable (fun _ : CliqueRecord C i X => false))
  let p₀ (d : D) := d.1
  let p₁ (d : D) := d.2.1
  let q (d : D) : J := Sum.inl d.2.2.val
  let Af (d : D) := {x : ∀ i,CliqueRecord C i X | r (p₀ d) (q d) (x (p₀ d))=r (p₁ d) (q d) (x (p₁ d))}
  have hA : (⋂ d, Af d)={x | separatorConsistent C E x} := by
    ext x
    rw [mem_iInter]
    constructor
    · intro h i j he v hi hj
      apply MeasurableSpace.injective_mapNatBool
      funext n
      have h' := h ⟨i,j,⟨(v,n),he,hi,hj⟩⟩
      simpa only [Af,mem_ofPred_eq,p₀,p₁,q,r,dite_eq_left hi,dite_eq_left hj] using h'
    · intro h d
      obtain ⟨i,j,⟨⟨v,n⟩,he,hi,hj⟩⟩ := d
      have h' := congrArg (fun y => MeasurableSpace.mapNatBool (X v) y n) (h i j he v hi hj)
      simpa only [Af,mem_ofPred_eq,p₀,p₁,q,r,dite_eq_left hi,dite_eq_left hj] using h'
  have hB : (fun (x : ∀ i,CliqueRecord C i X) (f : Σ i,F i) => r f.1 (Sum.inr f) (x f.1)) =
      (fun (x : ∀ i,CliqueRecord C i X) (f : Σ i,F i) => flag f.1 f.2 (x f.1)) := by
    funext x f
    simp [r]
  have h := finiteCliqueBorelBody_attains μ r hr p₀ p₁ q q
    Sigma.fst (fun f => Sum.inr f) good
  change (finiteCliqueBorelBody μ (⋂ d, Af d)).Nonempty →
    ∃ π ∈ finiteCliqueBorelBody μ (⋂ d, Af d),
      ∀ η ∈ finiteCliqueBorelBody μ (⋂ d, Af d),
        (η : Measure (∀ i,CliqueRecord C i X))
          ((fun x f => r f.1 (Sum.inr f) (x f.1)) ⁻¹' good) ≤
        (π : Measure (∀ i,CliqueRecord C i X))
          ((fun x f => r f.1 (Sum.inr f) (x f.1)) ⁻¹' good) at h
  rw [hA,hB] at h
  exact h hn

#print axioms separator_consistent_clique_optimizer

/-- The maximizing clique law decodes to an actual law on the original
coordinate product. No artificial product-tuple optimizer remains. -/
theorem physical_clique_optimizer
    (μ : ∀ i, ProbabilityMeasure (CliqueRecord C i X)) (flag : ∀ i, F i→CliqueRecord C i X→Bool)
    (hflag : ∀ i f, Measurable (flag i f)) (good : Set ((Σ i,F i)→Bool))
    (hCover : ∀ v, ∃ i, v∈C i)
    (hRI : ∀ v (i j : {k : I // v ∈ C k}),
      Relation.ReflTransGen (fun (a b : {k : I // v ∈ C k}) => E a.1 b.1) i j) :
    let T := {π : ProbabilityMeasure (∀ v,X v) | ∀ i, π.map (fun x => cliqueTuple C x i)=μ i}
    let B := (fun (x : ∀ v,X v) (f : Σ i,F i) => flag f.1 f.2 (cliqueTuple C x f.1)) ⁻¹' good
    T.Nonempty → ∃ π ∈ T, ∀ η ∈ T, (η : Measure (∀ v,X v)) B ≤ (π : Measure (∀ v,X v)) B := by
  let T := {π : ProbabilityMeasure (∀ v,X v) | ∀ i, π.map (fun x => cliqueTuple C x i)=μ i}
  let U := finiteCliqueBorelBody μ {r | separatorConsistent C E r}
  let B₀ := (fun (x : ∀ i,CliqueRecord C i X) (f : Σ i,F i) => flag f.1 f.2 (x f.1)) ⁻¹' good
  let r := cliqueTuple (X := X) C
  let B := r ⁻¹' B₀
  change T.Nonempty → _
  intro hn
  have mr : Measurable r := cliqueTuple_measurable
  have mf : Measurable (fun (x : ∀ i,CliqueRecord C i X) (f : Σ i,F i) =>
      flag f.1 f.2 (x f.1)) := measurable_pi_iff.2
        (fun f => (hflag f.1 f.2).comp (measurable_pi_apply f.1))
  have mB₀ : MeasurableSet B₀ := (MeasurableSet.of_discrete : MeasurableSet good).preimage mf
  have hpush (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈T) : π.map r∈U := by
    refine ⟨fun i => ?_,?_⟩
    · apply Subtype.ext
      change ((π : Measure (∀ v,X v)).map r).map (fun x => x i) = _
      rw [Measure.map_map (measurable_pi_apply i) mr]
      exact congrArg (fun m : ProbabilityMeasure (CliqueRecord C i X) => (m : Measure (CliqueRecord C i X))) (hπ i)
    · apply (ae_map_iff mr.aemeasurable separatorConsistent_measurable).2
      exact Eventually.of_forall (fun x => cliqueTuple_consistent x)
  have hNu : U.Nonempty := by
    obtain ⟨π,hπ⟩ := hn
    exact ⟨π.map r,hpush π hπ⟩
  obtain ⟨Llaw,hLlaw,hmax⟩ := separator_consistent_clique_optimizer μ flag hflag good hNu
  let e := cliqueRecordsMeasurableEquiv (X := X) (E := E) hCover hRI
  let o (v : V) : {k : I // v∈C k} := ⟨Classical.choose (hCover v),Classical.choose_spec (hCover v)⟩
  let decode (x : ∀ i,CliqueRecord C i X) (v : V) : X v := x (o v).1 ⟨v,(o v).2⟩
  have md : Measurable decode :=
    measurable_pi_iff.2 (fun v => (measurable_pi_apply (⟨v,(o v).2⟩ : C (o v).1)).comp
      (measurable_pi_apply (o v).1))
  let π := Llaw.map decode
  have hre : r ∘ decode =ᵐ[(Llaw : Measure (∀ i,CliqueRecord C i X))] id := by
    filter_upwards [hLlaw.2] with x hx
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  have hback : (π : Measure (∀ v,X v)).map r=(Llaw : Measure (∀ i,CliqueRecord C i X)) := by
    change ((Llaw : Measure (∀ i,CliqueRecord C i X)).map decode).map r=_
    rw [Measure.map_map mr md,Measure.map_congr hre,Measure.map_id]
  have hπ : π∈T := by
    intro i
    apply Subtype.ext
    change (π : Measure (∀ v,X v)).map ((fun x => x i) ∘ r) =_
    rw [← Measure.map_map (measurable_pi_apply i) mr,hback]
    exact congrArg (fun m : ProbabilityMeasure (CliqueRecord C i X) => (m : Measure (CliqueRecord C i X))) (hLlaw.1 i)
  refine ⟨π,hπ,fun η hη => ?_⟩
  have hm := hmax (η.map r) (hpush η hη)
  change ((η : Measure (∀ v,X v)).map r) B₀ ≤ (Llaw : Measure (∀ i,CliqueRecord C i X)) B₀ at hm
  rw [Measure.map_apply mr mB₀,← hback,Measure.map_apply mr mB₀] at hm
  exact hm

#print axioms physical_clique_optimizer

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter
open scoped MeasureTheory ProbabilityTheory ENNReal Classical BigOperators

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)]

noncomputable def junctionAtomOnChild
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] (u v : I) (z : CoordinateRecord (C v) X) : ℝ≥0∞ :=
  let S := C u∩C v
  let h : S⊆C v := inter_subset_right
  let r := boundaryChildRead (X := X) h z
  conditionalStandard ((μ v).map (boundaryChildRead h)) r.1 {r.2}

omit [Fintype I] in
theorem measurable_junctionAtomOnChild
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] (u v : I) :
    Measurable (junctionAtomOnChild C μ u v) := by
  let h : C u∩C v⊆C v := inter_subset_right
  exact (conditional_point_mass_measurable ((μ v).map (boundaryChildRead (X := X) h))).comp
    (measurable_boundaryChildRead h)

abbrev staticCliqueRead (C : I→Set V) (i : I) (z : ∀ v,X v) : CoordinateRecord (C i) X :=
  fun j => z j.1

omit [Fintype I] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem measurable_staticCliqueRead (C : I→Set V) (i : I) :
    Measurable (staticCliqueRead (X := X) C i) :=
  measurable_pi_iff.2 (fun j => measurable_pi_apply j.1)

noncomputable def junctionZeroFlag
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] (v u : I) (z : CoordinateRecord (C v) X) : Bool :=
  decide (junctionAtomOnChild C μ u v z=0)

omit [Fintype I] in
theorem measurable_junctionZeroFlag
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] (v u : I) :
    Measurable (junctionZeroFlag C μ v u) := by
  have h : MeasurableSet {z | junctionAtomOnChild C μ u v z=0} :=
    measurableSet_eq_fun (measurable_junctionAtomOnChild C μ u v) measurable_const
  have eq : junctionZeroFlag C μ v u =
      fun z => if z∈{z | junctionAtomOnChild C μ u v z=0} then true else false := by
    funext z
    simp [junctionZeroFlag]
  rw [eq]
  exact Measurable.ite h measurable_const measurable_const

abbrev JunctionFlagVector (I : Type*) := (Σ _ : I,I)→Bool

noncomputable def junctionFullFlags
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (z : ∀ v,X v) : JunctionFlagVector I :=
  fun f => junctionZeroFlag C μ f.1 f.2 (staticCliqueRead C f.1 z)

omit [Fintype I] in
theorem measurable_junctionFullFlags
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] :
    Measurable (junctionFullFlags C μ) :=
  measurable_pi_iff.2 (fun f =>
    (measurable_junctionZeroFlag C μ f.1 f.2).comp (measurable_staticCliqueRead C f.1))

def junctionBadFlags (G : SimpleGraph I) : Set (JunctionFlagVector I) :=
  {s | ∃ u v a b : I, G.Adj u v ∧ G.Adj a b ∧ s ⟨v,u⟩=true ∧ s ⟨b,a⟩=true ∧
    Disjoint (junctionCutSide G u v) (junctionCutSide G a b)}

noncomputable def junctionBadEvent (G : SimpleGraph I)
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] : Set (∀ v,X v) :=
  junctionFullFlags C μ ⁻¹' junctionBadFlags G

theorem measurableSet_junctionBadEvent (G : SimpleGraph I)
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] : MeasurableSet (junctionBadEvent G C μ) :=
  (MeasurableSet.of_discrete : MeasurableSet (junctionBadFlags G)).preimage
    (measurable_junctionFullFlags C μ)

theorem actual_bad_event_iff_no_allowed_root
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (z : ∀ v,X v) :
    z∈junctionBadEvent G C μ ↔
      ¬∃ root : I, ∀ u v, G.Adj u v → G.dist root u<G.dist root v →
        0 < junctionAtomOnChild C μ u v (staticCliqueRead C v z) := by
  let J := {e : I×I // G.Adj e.1 e.2 ∧ junctionFullFlags C μ z ⟨e.2,e.1⟩=true}
  let _ := Fintype.ofFinite J
  let p (e : J) := e.val.1
  let q (e : J) := e.val.2
  have hBad : z∈junctionBadEvent G C μ ↔
      ∃ i j : J, Disjoint (junctionCutSide G (p i) (q i)) (junctionCutSide G (p j) (q j)) := by
    constructor
    · rintro ⟨u,v,a,b,hu,ha,hv,hb,hd⟩
      exact ⟨⟨(u,v),hu,hv⟩,⟨(a,b),ha,hb⟩,hd⟩
    · rintro ⟨i,j,hd⟩
      exact ⟨p i,q i,p j,q j,i.property.1,j.property.1,i.property.2,j.property.2,hd⟩
  rw [hBad,← finite_tree_no_root_iff_disjoint_requirements (G := G) hG p q (fun e => e.property.1)]
  rw [← not_nonempty_iff_eq_empty]
  apply not_congr
  constructor
  · rintro ⟨root,hroot⟩
    refine ⟨root,fun u v hu hDist => ?_⟩
    by_contra! hh
    have h0 : junctionAtomOnChild C μ u v (staticCliqueRead C v z)=0 := nonpos_iff_eq_zero.1 hh
    have hFlag : junctionFullFlags C μ z ⟨v,u⟩=true := by simp [junctionFullFlags,junctionZeroFlag,h0]
    have hr := mem_iInter.1 hroot (⟨(u,v),hu,hFlag⟩ : J)
    exact (not_lt_of_ge hDist.le) ((root_on_cut_final_side_iff hG root hu).1 hr)
  · rintro ⟨root,hroot⟩
    refine ⟨root,mem_iInter.2 (fun e => ?_)⟩
    apply (root_on_cut_final_side_iff hG root e.property.1).2
    have hd := hG.dist_eq_dist_add_one_of_adj root e.property.1
    by_contra! h
    have hUv : G.dist root e.val.1<G.dist root e.val.2 := by omega
    have hf : junctionAtomOnChild C μ e.val.1 e.val.2 (staticCliqueRead C e.val.2 z)=0 := by
      simpa [junctionFullFlags,junctionZeroFlag] using e.property.2
    exact (hroot _ _ e.property.1 hUv).ne' hf

omit [Fintype I] [Countable V] [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem tree_occurrence_reflTransGen {G : SimpleGraph I} (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected) :
    ∀ d (i j : {k : I // d∈C k}),
      Relation.ReflTransGen (fun (a b : {k : I // d∈C k}) => G.Adj a.1 b.1) i j := by
  intro d i j
  obtain ⟨p⟩ := hRI d i j
  induction p with
  | nil => exact .refl
  | cons h _ ih => exact (Relation.ReflTransGen.single h).trans ih

def actualJunctionFamily
    (C : I→Set V) (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X)) :
    Set (ProbabilityMeasure (∀ v,X v)) :=
  {π | ∀ i, π.map (staticCliqueRead C i)=μ i}

theorem actualJunctionFamily_nonempty
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hSep : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))) :
    (actualJunctionFamily C μ).Nonempty := by
  obtain ⟨ν,hν,hLaw⟩ := finite_tree_clique_law_completion hG C hRI
    (fun i => (μ i : Measure (CoordinateRecord (C i) X))) hSep
  let e := fullCoordinateRecord (X := X) (fun v => mem_iUnion.mpr (cov v))
  have m : ν univ=1 := by
    obtain ⟨i⟩ := hG.connected.nonempty
    have h := congrArg (fun m : Measure (CoordinateRecord (C i) X) => m univ) (hLaw i)
    rw [Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ,preimage_univ] at h
    exact h.trans measure_univ
  have hP : IsProbabilityMeasure (ν.map e) :=
    ⟨by rwa [Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ]⟩
  refine ⟨⟨ν.map e,hP⟩,fun i => ?_⟩
  apply Subtype.ext
  change (ν.map e).map (staticCliqueRead C i)=(μ i : Measure (CoordinateRecord (C i) X))
  rw [Measure.map_map (measurable_staticCliqueRead C i) e.measurable]
  exact hLaw i

theorem actual_finite_junction_bad_event_attains
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hSep : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))) :
    ∃ π ∈ actualJunctionFamily C μ, ∀ ρ ∈ actualJunctionFamily C μ,
      (ρ : Measure (∀ v,X v)) (junctionBadEvent G C (fun i => (μ i : Measure (CoordinateRecord (C i) X)))) ≤
        (π : Measure (∀ v,X v)) (junctionBadEvent G C (fun i => (μ i : Measure (CoordinateRecord (C i) X)))) := by
  exact physical_clique_optimizer (E := G.Adj) μ
    (junctionZeroFlag C (fun i => (μ i : Measure (CoordinateRecord (C i) X)))) (measurable_junctionZeroFlag C (fun i => (μ i : Measure (CoordinateRecord (C i) X))))
    (junctionBadFlags G) cov (tree_occurrence_reflTransGen C hRI)
    (actualJunctionFamily_nonempty hG C hRI cov μ hSep)

#print axioms actual_bad_event_iff_no_allowed_root
#print axioms actual_finite_junction_bad_event_attains

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function
open scoped MeasureTheory ProbabilityTheory ENNReal Classical BigOperators

section FinitePhysicalPhaseAssembly

open scoped BigOperators Function

variable {W I Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype I] {V : Type*} {X : V→Type*} [∀ v, MeasurableSpace (X v)]

/-- Exact physical assembly of separately packed witness slices. The
global phases use the original disjoint flag patterns; no overlapping
slice can supply a second interpretation of a phase. -/
theorem finite_phase_pattern_assembly
    (π : Measure W) [IsFiniteMeasure π] (B : I→Set W) (mB : ∀ i, MeasurableSet (B i))
    (hB : Pairwise (Disjoint on B)) (p : ∀ v, W→X v) (mp : ∀ v, Measurable (p v))
    (θ : I→W→Z) (mθ : ∀ i, Measurable (θ i))
    (η : I→Z→Measure W) (mη : ∀ i, Measurable (η i))
    (hBud : ∀ i t v, (η i t).map (p v)=(π.restrict (B i)).map (p v))
    (hMass : ∀ i t, η i t univ=π (B i))
    (hPhase : ∀ i t, (∀ᵐ x ∂η i t, x∈B i ∧ θ i x=t)) :
    let D := ⋃ i, B i
    let A (t : Z) := ⋃ i, B i ∩ (θ i) ⁻¹' {t}
    let γ (t : Z) := π.restrict Dᶜ + ∑ i, η i t
    (∀ t, MeasurableSet (A t)) ∧ Pairwise (Disjoint on A) ∧ Measurable γ ∧
      ∀ t, (∀ v, (γ t).map (p v)=π.map (p v)) ∧ γ t univ=π univ ∧ π D≤γ t (A t) := by
  classical
  let D := ⋃ i, B i
  let A (t : Z) := ⋃ i, B i ∩ (θ i) ⁻¹' {t}
  let γ (t : Z) := π.restrict Dᶜ + ∑ i, η i t
  have mD : MeasurableSet D := MeasurableSet.iUnion mB
  have mA (t : Z) : MeasurableSet (A t) := MeasurableSet.iUnion
    (fun i => (mB i).inter (mθ i (measurableSet_singleton _)))
  have hDis : Pairwise (Disjoint on A) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj,hy⟩ := mem_iUnion.mp hy
    have hij : i=j := by
      by_contra h
      exact Set.disjoint_left.mp (hB h) hi hj
    subst j
    exact htu ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy))
  have mγ : Measurable γ := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    have e : (fun t => γ t U)=(fun t => π.restrict Dᶜ U + ∑ i, η i t U) := by
      funext t
      simp only [γ,Measure.add_apply,Measure.finsetSum_apply]
    rw [e]
    exact measurable_const.add (Finset.measurable_sum _ (fun i _ => (Measure.measurable_coe hU).comp (mη i)))
  have hSlice : π.restrict D=∑ i, π.restrict (B i) := by
    rw [show D=⋃ i,B i from rfl,Measure.restrict_iUnion hB mB,Measure.sum_fintype]
  refine ⟨mA,hDis,mγ,fun t => ⟨?_,?_,?_⟩⟩
  · intro v
    change (π.restrict Dᶜ + ∑ i,η i t).map (p v) = _
    rw [Measure.map_add _ _ (mp v),Measure.map_finset_sum' (mp v).aemeasurable]
    simp_rw [hBud]
    rw [← Measure.map_finset_sum' (mp v).aemeasurable,← hSlice,← Measure.map_add _ _ (mp v),
      Measure.restrict_compl_add_restrict mD]
  · change (π.restrict Dᶜ + ∑ i,η i t) univ=π univ
    have hEq := congrArg (fun ρ : Measure W => ρ univ) (Measure.restrict_compl_add_restrict (μ := π) mD)
    rw [Measure.add_apply,hSlice,Measure.finsetSum_apply] at hEq
    rw [Measure.add_apply,Measure.finsetSum_apply,← hEq]
    apply congrArg (π.restrict Dᶜ univ+·)
    exact Finset.sum_congr rfl (fun i _ => (hMass i t).trans (Measure.restrict_apply_univ (B i)).symm)
  · have hU (i : I) : η i t (A t)=π (B i) := by
      have hTail : ∀ᵐ x ∂η i t, x∈ A t :=
        (hPhase i t).mono (fun x hx => mem_iUnion.2 ⟨i,hx.1,hx.2⟩)
      have hNull := ae_iff.mp hTail
      have e : (A t)ᶜ = {x | x∉ A t} := rfl
      rw [← hMass i t,← measure_add_measure_compl (mA t),e,hNull,add_zero]
    have hSum : (∑ i,η i t) (A t)=π D := by
      rw [← show π.restrict D univ=π D from Measure.restrict_apply_univ D,hSlice,
        Measure.finsetSum_apply,Measure.finsetSum_apply]
      exact Finset.sum_congr rfl (fun i _ => (hU i).trans (Measure.restrict_apply_univ (B i)).symm)
    rw [← hSum]
    exact Measure.le_iff'.mp (show (∑ i,η i t) ≤ γ t from
      Measure.le_iff'.2 (fun E => by change _ ≤ (π.restrict Dᶜ+∑ i,η i t) E; rw [Measure.add_apply]; exact le_add_self)) (A t)

#print axioms finite_phase_pattern_assembly

end FinitePhysicalPhaseAssembly

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)]

/-- Full finite-tree physical phase replacement. Every original flag
is retained, and the disjoint phase events are actual Borel events. -/
theorem actual_finite_junction_phase_bank
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ) :
    ∃ A : Stream→Set (∀ v,X v), ∃ γ : Stream→Measure (∀ v,X v),
      (∀ t, MeasurableSet (A t)) ∧ Pairwise (Disjoint on A) ∧ Measurable γ ∧
      ∀ t, IsProbabilityMeasure (γ t) ∧
        (∀ i, (γ t).map (staticCliqueRead C i)=(μ i : Measure (CoordinateRecord (C i) X))) ∧
        (π : Measure (∀ v,X v)) (junctionBadEvent G C (fun i => (μ i : Measure (CoordinateRecord (C i) X)))) ≤
          γ t (A t) := by
  classical
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let _ : ∀ i, IsProbabilityMeasure (m i) := fun i => (μ i).prop
  let Λ := {s : JunctionFlagVector I // s∈junctionBadFlags G}
  let _ := Fintype.ofFinite Λ
  let F := junctionFullFlags C m
  have mF : Measurable F := measurable_junctionFullFlags _ _
  let B (s : Λ) := F ⁻¹' {s.val}
  have mB (s : Λ) : MeasurableSet (B s) := mF (measurableSet_singleton _)
  have hB : Pairwise (Disjoint on B) := by
    intro i j h
    exact Set.disjoint_left.2 (fun x hi hj => h (Subtype.ext ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj))))
  have hUnion : (⋃ s,B s)=junctionBadEvent G C m := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      change F x=s.val at hs
      change F x∈junctionBadFlags G
      rw [hs]
      exact s.property
    · intro hx
      exact mem_iUnion.mpr ⟨⟨F x,hx⟩,rfl⟩
  let P (s : Λ) := (π : Measure (∀ v,X v)).restrict (B s)
  let w (s : Λ) (i : I) := (P s).map (staticCliqueRead C i)
  let _ : ∀ (s : Λ) (i : I), IsFiniteMeasure (w s i) := fun _ _ => inferInstance
  have hW (s : Λ) (i : I) : w s i≤m i := by
    have hi := congrArg (fun ρ : ProbabilityMeasure (CoordinateRecord (C i) X) => (ρ : Measure (CoordinateRecord (C i) X))) (hπ i)
    change (π : Measure (∀ v,X v)).map (staticCliqueRead C i)=m i at hi
    rw [← hi]
    exact Measure.map_mono Measure.restrict_le_self (measurable_staticCliqueRead C i)
  have hSep (s : Λ) (i j : I) :
      (w s i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (w s j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)) := by
    dsimp only [w]
    rw [Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead C _),
      Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead C _)]
    rfl
  have hF0 (s : Λ) : ∀ᵐ x ∂P s, F x=s.val :=
    (ae_restrict_iff' (mB s)).2 (Eventually.of_forall (fun _ hx => hx))
  have hZero (s : Λ) (u v : I) (h : s.val ⟨v,u⟩=true) :
      original_nonatom_child_slice (inter_subset_right : C u∩C v⊆C v) (m v) (w s v) := by
    let hS : C u∩C v⊆C v := inter_subset_right
    let R := boundaryChildRead (X := X) hS
    let κ := conditionalStandard ((m v).map R)
    show ∀ᵐ q ∂(w s v).map R, κ q.1 {q.2}=0
    rw [Measure.map_map (measurable_boundaryChildRead hS) (measurable_staticCliqueRead _ _)]
    have hA : ∀ᵐ x ∂P s, junctionAtomOnChild C m u v (staticCliqueRead C v x)=0 := by
      filter_upwards [hF0 s] with x hx
      have xx := congrFun hx (⟨v,u⟩ : Σ _ : I,I)
      rw [h] at xx
      simpa [F,junctionFullFlags,junctionZeroFlag] using xx
    have hm := conditional_point_mass_measurable ((m v).map R)
    apply (ae_map_iff ((measurable_boundaryChildRead hS).comp
      (measurable_staticCliqueRead _ _)).aemeasurable (measurableSet_eq_fun hm measurable_const)).2
    exact hA
  have hBank (s : Λ) :
      ∃ Θ : (∀ v,X v)→Stream, ∃ γ : Stream→Measure (∀ v,X v),
        Measurable Θ ∧ Measurable γ ∧ ∀ t,
          (∀ i, (γ t).map (staticCliqueRead C i)=w s i) ∧
          (γ t) univ=(π : Measure (∀ v,X v)) (B s) ∧
          (∀ᵐ x ∂γ t, x∈B s ∧ Θ x=t) := by
    obtain ⟨u,v,a,b,hu,ha,hv,hb,hd⟩ := s.property
    obtain ⟨Θ,γ,hΘ,hγ,hba⟩ := actual_tree_conflicting_slice_phase hG C hRI cov
      m (w s) (hW s) (fun i j _ => hSep s i j) hu ha hd (hZero s u v hv) (hZero s a b hb)
    refine ⟨Θ,γ,hΘ,hγ,fun t => ⟨(hba t).1,?_,?_⟩⟩
    · rw [(hba t).2.1,show w s v=(P s).map (staticCliqueRead C v) from rfl,
        Measure.map_apply (measurable_staticCliqueRead C v) MeasurableSet.univ,preimage_univ,
        Measure.restrict_apply_univ]
    · have hPattern (f : Σ _ : I,I) : ∀ᵐ x ∂γ t, F x f=s.val f := by
        have hMe : MeasurableSet {y | junctionZeroFlag C m f.1 f.2 y=s.val f} :=
          measurableSet_eq_fun (measurable_junctionZeroFlag C m f.1 f.2) measurable_const
        apply (ae_map_iff (measurable_staticCliqueRead C f.1).aemeasurable hMe).1
        rw [(hba t).1 f.1,show w s f.1=(P s).map (staticCliqueRead C f.1) from rfl]
        exact (ae_map_iff (measurable_staticCliqueRead C f.1).aemeasurable hMe).2
          ((hF0 s).mono (fun x hx => congrFun hx f))
      filter_upwards [ae_all_iff.2 hPattern,(hba t).2.2] with x hx ht
      exact ⟨funext hx,ht⟩
  choose Θ γ mΘ mγ hγ using hBank
  let A (t : Stream) := ⋃ i, B i ∩ (Θ i) ⁻¹' {t}
  let bank (t : Stream) := (π : Measure (∀ v,X v)).restrict (⋃ i,B i)ᶜ + ∑ i,γ i t
  obtain ⟨ma,hd,mb,hb⟩ := finite_phase_pattern_assembly
    (π : Measure (∀ v,X v)) B mB hB (staticCliqueRead C) (measurable_staticCliqueRead C)
    Θ mΘ γ mγ (fun i t => (hγ i t).1) (fun i t => (hγ i t).2.1) (fun i t => (hγ i t).2.2)
  refine ⟨A,bank,ma,hd,mb,fun t => ⟨⟨(hb t).2.1.trans measure_univ⟩,?_,?_⟩⟩
  · intro i
    exact ((hb t).1 i).trans (congrArg (fun ρ : ProbabilityMeasure (CoordinateRecord (C i) X) =>
      (ρ : Measure (CoordinateRecord (C i) X))) (hπ i))
  · rw [← hUnion]
    exact (hb t).2.2

#print axioms actual_finite_junction_phase_bank

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function Transfer
open scoped MeasureTheory ProbabilityTheory ENNReal Classical BigOperators
section SharpPhaseWitness

variable {X : Type*} [MeasurableSpace X]

theorem phase_event_null_for_any_reference (B : Stream → Set X)
    (hB : ∀ p, MeasurableSet (B p)) (hD : Pairwise (Disjoint on B))
    (τ : Measure X) [IsFiniteMeasure τ] :
    ∃ p, τ (B p)=0 := by
  classical
  by_contra! hh
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=τ) hB hD
  have hU : {p : Stream | 0 < τ (B p)} = univ := by
    ext p
    exact iff_of_true (pos_iff_ne_zero.mpr (hh p)) (mem_univ p)
  rw [hU] at hc
  have hn : fair ℕ (univ : Set Stream)=0 := hc.measure_zero _
  rw [measure_univ] at hn
  exact one_ne_zero hn

theorem phase_bank_decreasing_demands (B : Stream → Set X) (hB : ∀ p, MeasurableSet (B p))
    (hD : Pairwise (Disjoint on B)) (γ : Stream → Measure X)
    (b : ℝ≥0∞) (hb : ∀ p, b≤γ p (B p)) :
    ∃ D : ℕ → Set X, (∀ n, MeasurableSet (D n)) ∧ Antitone D ∧
      (⋂ n,D n)=∅ ∧ ∀ n, ∃ p, b≤γ p (D n) := by
  classical
  let tag (n : ℕ) : Stream := fun k => decide (k=n)
  have hTag : Function.Injective tag := by
    intro i j hij
    have h : decide (i=i)=decide (i=j) := congrFun hij i
    exact of_decide_eq_true (h.symm.trans (by simp))
  let D (n : ℕ) : Set X := ⋃ i ≥ n,B (tag i)
  refine ⟨D,fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hB _,?_,?_,?_⟩
  · intro n m hnm x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hiM,hiX⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hnm.trans hiM,hiX⟩⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
    obtain ⟨_,hiX⟩ := mem_iUnion.mp hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hx (i+1))
    obtain ⟨hjL,hjX⟩ := mem_iUnion.mp hj
    exact (Set.disjoint_left.mp (hD (fun h => (Nat.ne_of_lt (Nat.lt_of_succ_le hjL)) (hTag h)))) hiX hjX
  · intro n
    refine ⟨tag n,(hb _).trans (measure_mono ?_)⟩
    intro x hx
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hx⟩⟩

#print axioms phase_event_null_for_any_reference
#print axioms phase_bank_decreasing_demands

end SharpPhaseWitness

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)]

/-- The achieved physical maximum has both exact lower witnesses:
for each finite reference a null event carrying at least \(b\), and
a single Borel sequence decreasing to empty for the charge closure. -/
theorem actual_finite_junction_lower_witnesses
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ) :
    let b := (π : Measure (∀ v,X v)) (junctionBadEvent G C
      (fun i => (μ i : Measure (CoordinateRecord (C i) X))))
    (∀ τ : Measure (∀ v,X v), IsFiniteMeasure τ →
      ∃ γ∈actualJunctionFamily C μ, ∃ A, MeasurableSet A ∧ τ A=0 ∧
        b ≤ (γ : Measure (∀ v,X v)) A) ∧
    ∃ D : ℕ→Set (∀ v,X v), (∀ n, MeasurableSet (D n)) ∧ Antitone D ∧
      (⋂ n,D n)=∅ ∧ ∀ n, ∃ γ∈actualJunctionFamily C μ, b ≤ (γ : Measure (∀ v,X v)) (D n) := by
  obtain ⟨A,bank,ma,hd,_mb,hb⟩ := actual_finite_junction_phase_bank hG C hRI cov μ π hπ
  let b := (π : Measure (∀ v,X v)) (junctionBadEvent G C
    (fun i => (μ i : Measure (CoordinateRecord (C i) X))))
  let γ (t : Stream) := (⟨bank t,(hb t).1⟩ : ProbabilityMeasure (∀ v,X v))
  have hγ (t : Stream) : γ t∈actualJunctionFamily C μ := fun i => Subtype.ext ((hb t).2.1 i)
  refine ⟨fun τ hτ => ?_,?_⟩
  · obtain ⟨t,ht⟩ := phase_event_null_for_any_reference A ma hd τ
    exact ⟨γ t,hγ t,A t,ma t,ht,(hb t).2.2⟩
  · obtain ⟨D,mD,hD,hE,hw⟩ := phase_bank_decreasing_demands A ma hd bank b
      (fun t => (hb t).2.2)
    refine ⟨D,mD,hD,hE,fun n => ?_⟩
    obtain ⟨t,ht⟩ := hw n
    exact ⟨γ t,hγ t,ht⟩

#print axioms actual_finite_junction_lower_witnesses

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function Transfer
open scoped MeasureTheory ProbabilityTheory ENNReal Classical BigOperators

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)]

def JunctionWitness (G : SimpleGraph I) :=
  {e : (I×I)×(I×I) // G.Adj e.1.1 e.1.2 ∧ G.Adj e.2.1 e.2.2 ∧
    Disjoint (junctionCutSide G e.1.1 e.1.2) (junctionCutSide G e.2.1 e.2.2)}

def witnessVerified {G : SimpleGraph I} (e : JunctionWitness G) (s : JunctionFlagVector I) : Prop :=
  s ⟨e.val.1.2,e.val.1.1⟩=true ∧ s ⟨e.val.2.2,e.val.2.1⟩=true

omit [Fintype I] in
theorem mem_junctionBadFlags_iff {G : SimpleGraph I} {s : JunctionFlagVector I} :
    s∈junctionBadFlags G ↔ ∃ e : JunctionWitness G, witnessVerified e s := by
  constructor
  · rintro ⟨u,v,a,b,hu,ha,hv,hb,hd⟩
    exact ⟨⟨((u,v),(a,b)),hu,ha,hd⟩,hv,hb⟩
  · rintro ⟨⟨⟨⟨u,v⟩,⟨a,b⟩⟩,hu,ha,hd⟩,hv,hb⟩
    exact ⟨u,v,a,b,hu,ha,hv,hb,hd⟩

noncomputable def finiteWitnessRead (G : SimpleGraph I) (s : JunctionFlagVector I) :
    Option (JunctionWitness G) :=
  if h : ∃ e : JunctionWitness G, witnessVerified e s then
    some (Classical.choose h) else none

omit [Fintype I] in
theorem finiteWitnessRead_sound {G : SimpleGraph I} {s : JunctionFlagVector I}
    {e : JunctionWitness G} (h : finiteWitnessRead G s=some e) :
    witnessVerified e s := by
  unfold finiteWitnessRead at h
  split at h
  · next he =>
    rw [← Option.some.inj h]
    exact Classical.choose_spec he
  · contradiction

omit [Fintype I] in
theorem finiteWitnessRead_exists_iff {G : SimpleGraph I} {s : JunctionFlagVector I} :
    (∃ e, finiteWitnessRead G s=some e) ↔ s∈junctionBadFlags G := by
  rw [mem_junctionBadFlags_iff]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,finiteWitnessRead_sound h⟩
  · intro h
    exact ⟨Classical.choose h,by simp [finiteWitnessRead,h]⟩

/-- Literal finite-label marginal program. Each witness pair and the
one remainder carry consistent clique budgets. -/
def actualWitnessProgram (G : SimpleGraph I) [Fintype (JunctionWitness G)]
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (σ : Option (JunctionWitness G) → ∀ i, Measure (CoordinateRecord (C i) X)) : Prop :=
  (∀ i, ∑ e, σ e i=μ i) ∧
    (∀ e i j, G.Adj i j →
      (σ e i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (σ e j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))) ∧
    (∀ e : JunctionWitness G,
      (∀ᵐ x ∂σ (some e) e.val.1.2, junctionZeroFlag C μ e.val.1.2 e.val.1.1 x=true) ∧
      (∀ᵐ x ∂σ (some e) e.val.2.2, junctionZeroFlag C μ e.val.2.2 e.val.2.1 x=true))

theorem actual_junction_witness_program_from_law
    (G : SimpleGraph I) [Fintype (JunctionWitness G)]
    (C : I→Set V) (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ) (r : I) :
    ∃ σ, actualWitnessProgram G C (fun i => (μ i : Measure (CoordinateRecord (C i) X))) σ ∧
      (∑ e : JunctionWitness G, σ (some e) r univ)=
        (π : Measure (∀ v,X v)) (junctionBadEvent G C (fun i => (μ i : Measure (CoordinateRecord (C i) X)))) := by
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let _ : ∀ i, IsProbabilityMeasure (m i) := fun i => (μ i).prop
  let f := finiteWitnessRead G ∘ junctionFullFlags C m
  let A (e : Option (JunctionWitness G)) := f ⁻¹' {e}
  have mA (e : Option (JunctionWitness G)) : MeasurableSet (A e) :=
    (MeasurableSet.of_discrete : MeasurableSet (finiteWitnessRead G ⁻¹' {e})).preimage
      (measurable_junctionFullFlags _ _)
  have hDis : Pairwise (Disjoint on A) := fun e₁ e₂ h =>
    Set.disjoint_left.2 (fun x h₁ h₂ =>
      h ((mem_singleton_iff.mp h₁).symm.trans (mem_singleton_iff.mp h₂)))
  have hUniv : (⋃ e,A e)=univ := eq_univ_iff_forall.mpr (fun x => mem_iUnion.2 ⟨f x,rfl⟩)
  let P (e : Option (JunctionWitness G)) := (π : Measure (∀ v,X v)).restrict (A e)
  let σ (e : Option (JunctionWitness G)) (i : I) := (P e).map (staticCliqueRead C i)
  refine ⟨σ,⟨?_,?_,?_⟩,?_⟩
  · intro i
    change ∑ e,(P e).map (staticCliqueRead C i)=m i
    rw [← Measure.map_finset_sum' (measurable_staticCliqueRead C i).aemeasurable,
      ← Measure.sum_fintype,show Measure.sum P=(π : Measure (∀ v,X v)) from by
        rw [show Measure.sum P=(π : Measure (∀ v,X v)).restrict (⋃ e,A e) from
          (Measure.restrict_iUnion hDis mA).symm,hUniv,Measure.restrict_univ]]
    exact congrArg (fun p : ProbabilityMeasure (CoordinateRecord (C i) X) =>
      (p : Measure (CoordinateRecord (C i) X))) (hπ i)
  · intro e i j _
    change ((P e).map (staticCliqueRead C i)).map (restrictRecord _) =
      ((P e).map (staticCliqueRead C j)).map (restrictRecord _)
    rw [Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead _ _),
      Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead _ _)]
    rfl
  · intro e
    have ha : ∀ᵐ x ∂P (some e), witnessVerified e (junctionFullFlags C m x) :=
      (ae_restrict_iff' (mA _)).2 (Eventually.of_forall (fun _ hx => finiteWitnessRead_sound hx))
    refine ⟨?_,?_⟩
    · exact (ae_map_iff (measurable_staticCliqueRead C e.val.1.2).aemeasurable
        (measurableSet_eq_fun (measurable_junctionZeroFlag C m _ _) measurable_const)).2
        (ha.mono (fun _ hx => hx.1))
    · exact (ae_map_iff (measurable_staticCliqueRead C e.val.2.2).aemeasurable
        (measurableSet_eq_fun (measurable_junctionZeroFlag C m _ _) measurable_const)).2
        (ha.mono (fun _ hx => hx.2))
  · have hUnion : (⋃ e : JunctionWitness G,A (some e))=junctionBadEvent G C m := by
      ext x
      rw [mem_iUnion]
      exact finiteWitnessRead_exists_iff
    have hRestr := Measure.restrict_iUnion
      (μ := (π : Measure (∀ v,X v)))
      (s := fun e : JunctionWitness G => A (some e))
      (fun i j h => hDis (fun eq => h (Option.some.inj eq))) (fun e => mA (some e))
    rw [hUnion,Measure.sum_fintype] at hRestr
    have hM := congrArg (fun P : Measure (∀ v,X v) => P univ) hRestr
    rw [Measure.restrict_apply_univ,Measure.finsetSum_apply] at hM
    rw [hM]
    exact Finset.sum_congr rfl (fun e _ => by
      rw [show σ (some e) r=(P (some e)).map (staticCliqueRead C r) from rfl,
        Measure.map_apply (measurable_staticCliqueRead C r) MeasurableSet.univ,preimage_univ])

theorem actual_junction_witness_program_to_law
    {G : SimpleGraph I} [Fintype (JunctionWitness G)] (hG : G.IsTree)
    (C : I→Set V) (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X)) (r : I)
    (σ : Option (JunctionWitness G) → ∀ i, Measure (CoordinateRecord (C i) X))
    (hσ : actualWitnessProgram G C (fun i => (μ i : Measure (CoordinateRecord (C i) X))) σ) :
    ∃ π∈actualJunctionFamily C μ, (∑ e : JunctionWitness G, σ (some e) r univ) ≤
        (π : Measure (∀ v,X v)) (junctionBadEvent G C (fun i => (μ i : Measure (CoordinateRecord (C i) X)))) := by
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let _ : ∀ i, IsProbabilityMeasure (m i) := fun i => (μ i).prop
  let D := junctionBadEvent G C m
  have mD : MeasurableSet D := measurableSet_junctionBadEvent _ _ _
  have hDom (e : Option (JunctionWitness G)) (i : I) : σ e i≤m i := by
    change σ e i≤(μ i : Measure (CoordinateRecord (C i) X))
    rw [show (μ i : Measure (CoordinateRecord (C i) X))=∑ e,σ e i from (hσ.1 i).symm]
    exact Finset.single_le_sum (f := fun e => σ e i) (fun e _ => Measure.zero_le (σ e i)) (Finset.mem_univ e)
  let _ : ∀ e i, IsFiniteMeasure (σ e i) := fun e i => isFiniteMeasure_of_le _ (hDom e i)
  let record (e : Option (JunctionWitness G)) := finite_tree_clique_law_completion hG C hRI (σ e) (hσ.2.1 e)
  have hBank (e : Option (JunctionWitness G)) :
      ∃ P : Measure (∀ v,X v), ∀ i, P.map (staticCliqueRead C i)=σ e i := by
    obtain ⟨P,_,hP⟩ := record e
    let f := fullCoordinateRecord (X := X) (fun d => mem_iUnion.2 (cov d))
    refine ⟨P.map f,fun i => ?_⟩
    rw [Measure.map_map (measurable_staticCliqueRead C i) f.measurable]
    exact hP i
  choose P hP using hBank
  let π := ∑ e,P e
  have hL (i : I) : π.map (staticCliqueRead C i)=m i := by
    rw [show π=∑ e,P e from rfl,Measure.map_finset_sum' (measurable_staticCliqueRead C i).aemeasurable]
    simpa only [hP] using hσ.1 i
  have hPM : IsProbabilityMeasure π := ⟨by
    have h := congrArg (fun q : Measure (CoordinateRecord (C r) X) => q univ) (hL r)
    rw [Measure.map_apply (measurable_staticCliqueRead C r) MeasurableSet.univ,preimage_univ] at h
    exact h.trans measure_univ⟩
  refine ⟨⟨π,hPM⟩,fun i => Subtype.ext (hL i),?_⟩
  have hGood (e : JunctionWitness G) : ∀ᵐ x ∂P (some e), x∈D := by
    have ha := (hσ.2.2 e).1
    have hb := (hσ.2.2 e).2
    rw [← hP] at ha hb
    have hm (i j : I) : MeasurableSet {x | junctionZeroFlag C m i j x=true} :=
      measurableSet_eq_fun (measurable_junctionZeroFlag C m _ _) measurable_const
    have ha' := (ae_map_iff (measurable_staticCliqueRead C _).aemeasurable (hm _ _)).1 ha
    have hb' := (ae_map_iff (measurable_staticCliqueRead C _).aemeasurable (hm _ _)).1 hb
    filter_upwards [ha',hb'] with x hx hy
    exact mem_junctionBadFlags_iff.2 ⟨e,hx,hy⟩
  have hMass (e : JunctionWitness G) : σ (some e) r univ=P (some e) D := by
    have h := congrArg (fun q : Measure (CoordinateRecord (C r) X) => q univ) (hP (some e) r)
    rw [Measure.map_apply (measurable_staticCliqueRead C r) MeasurableSet.univ,preimage_univ] at h
    have hz : P (some e) Dᶜ=0 := ae_iff.mp (hGood e)
    rw [← h,← measure_add_measure_compl mD,hz,add_zero]
  change (∑ e : JunctionWitness G, σ (some e) r univ) ≤ π D
  simp_rw [hMass]
  rw [show π=∑ e,P e from rfl,Measure.finsetSum_apply,Fintype.sum_option]
  exact le_add_self

/-- Both physical and literal finite witness-program objectives attain
one common maximum. The LP variables are local measures, not scalars. -/
theorem actual_finite_junction_bad_value_is_program_value
    {G : SimpleGraph I} [Fintype (JunctionWitness G)] (hG : G.IsTree)
    (C : I→Set V) (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hSep : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))))
    (r : I) :
    ∃ π∈actualJunctionFamily C μ, ∃ σ, actualWitnessProgram G C
        (fun i => (μ i : Measure (CoordinateRecord (C i) X))) σ ∧
      IsGreatest
        ((fun σ : Option (JunctionWitness G) → ∀ i, Measure (CoordinateRecord (C i) X) =>
          ∑ e : JunctionWitness G, σ (some e) r univ) ''
          {σ | actualWitnessProgram G C (fun i => (μ i : Measure (CoordinateRecord (C i) X))) σ})
        ((π : Measure (∀ v,X v)) (junctionBadEvent G C (fun i => (μ i : Measure (CoordinateRecord (C i) X))))) := by
  obtain ⟨π,hπ,hm⟩ := actual_finite_junction_bad_event_attains hG C hRI cov μ hSep
  obtain ⟨σ,hσ,he⟩ := actual_junction_witness_program_from_law G C μ π hπ r
  refine ⟨π,hπ,σ,hσ,⟨⟨σ,hσ,he⟩,?_⟩⟩
  rintro _ ⟨ρ,hρ,rfl⟩
  obtain ⟨π',hπ',h⟩ := actual_junction_witness_program_to_law hG C hRI cov μ r ρ hρ
  exact h.trans (hm π' hπ')

#print axioms actual_finite_junction_bad_value_is_program_value

end InvariantsUniversality.Transport.JunctionGeometry

open MeasureTheory Set Filter
open scoped MeasureTheory Topology ENNReal BigOperators Classical
namespace InvariantsUniversality.Transport.JunctionGeometry
variable {Ω : Type*} [MeasurableSpace Ω]
abbrev Event (Ω : Type*) [MeasurableSpace Ω] := {A : Set Ω // MeasurableSet A}

section ExactConcentration

noncomputable def nullSingularMassSup (T : Set (ProbabilityMeasure Ω)) (τ : Measure Ω) : ℝ≥0∞ :=
  ⨆ π : T, π.val.toMeasure.singularPart τ univ

noncomputable def smallSetConcentrationDefect (T : Set (ProbabilityMeasure Ω)) (τ : Measure Ω) : ℝ≥0∞ :=
  ⨅ ε : {ε : ℝ≥0∞ // 0<ε}, ⨆ π : T, ⨆ A : {A : Event Ω // τ A.val≤ε.val},
    π.val.toMeasure A.val.val

/-- The exact singular part is realized on one genuinely reference-null
Borel set, and bounds every such realized mass. -/
theorem singularMass_physical_null_event (μ τ : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure τ] :
    (∀ A : Event Ω, τ A.val=0 → μ A.val≤μ.singularPart τ univ) ∧
    ∃ A : Event Ω, τ A.val=0 ∧ μ A.val=μ.singularPart τ univ := by
  have hEq (A : Event Ω) (hA : τ A.val=0) : μ A.val=μ.singularPart τ A.val := by
    nth_rw 1 [Measure.haveLebesgueDecomposition_add μ τ]
    rw [Measure.add_apply,withDensity_absolutelyContinuous _ _ hA,add_zero]
  refine ⟨fun A h => (hEq A h).le.trans (measure_mono (subset_univ _)),?_⟩
  obtain ⟨A,hA,hS,hτ⟩ := Measure.mutuallySingular_singularPart μ τ
  refine ⟨⟨Aᶜ,hA.compl⟩,hτ,(hEq ⟨Aᶜ,hA.compl⟩ hτ).trans ?_⟩
  rw [← measure_add_measure_compl hA,hS,zero_add]

theorem singularSup_le_concentration
    (T : Set (ProbabilityMeasure Ω)) (τ : Measure Ω) [IsFiniteMeasure τ] :
    nullSingularMassSup T τ≤smallSetConcentrationDefect T τ := by
  apply le_iInf
  intro ε
  apply iSup_le
  intro π
  obtain ⟨A,hA,hπ⟩ := (singularMass_physical_null_event π.val.toMeasure τ).2
  rw [← hπ]
  exact le_iSup_of_le π (le_iSup_of_le ⟨A,hA.trans_le bot_le⟩ le_rfl)

/-- Exact sharp reference and quantitative tiers. The lower guard means
actual feasible laws on actual reference-null events, not ghost mass. -/
theorem exact_singular_and_concentration_minimax
    (T : Set (ProbabilityMeasure Ω)) (P : ProbabilityMeasure Ω) (b : ℝ≥0∞)
    (hU : ∀ e : ℝ≥0∞, 0<e → ∃ C : ℝ≥0∞, C≠∞ ∧
      ∀ π∈T, ∀ A : Event Ω, π.toMeasure A.val≤C * P.toMeasure A.val+b+e)
    (hL : ∀ τ : Measure Ω, IsFiniteMeasure τ → ∃ A : Event Ω, τ A.val=0 ∧
      ∃ π∈T, b≤π.toMeasure A.val) :
    (∀ τ : Measure Ω, ∀ _ : IsFiniteMeasure τ, (∃ π∈T, b≤π.toMeasure.singularPart τ univ) ∧
      b≤smallSetConcentrationDefect T τ) ∧
    nullSingularMassSup T P.toMeasure=b ∧ smallSetConcentrationDefect T P.toMeasure=b ∧
    (⨅ τ : {τ : Measure Ω // IsFiniteMeasure τ},nullSingularMassSup T τ.val)=b ∧
    (⨅ τ : {τ : Measure Ω // IsFiniteMeasure τ},smallSetConcentrationDefect T τ.val)=b := by
  have hSing (τ : Measure Ω) (hf : IsFiniteMeasure τ) :
      ∃ π∈T, b≤π.toMeasure.singularPart τ univ := by
    obtain ⟨A,hA,π,hπ,hb⟩ := hL τ hf
    exact ⟨π,hπ,hb.trans ((singularMass_physical_null_event π.toMeasure τ).1 A hA)⟩
  have hl (τ : Measure Ω) (hf : IsFiniteMeasure τ) : b≤nullSingularMassSup T τ := by
    obtain ⟨π,hπ,hB⟩ := hSing τ hf
    exact hB.trans (le_iSup (fun q : T => q.val.toMeasure.singularPart τ univ) ⟨π,hπ⟩)
  have hC : smallSetConcentrationDefect T P.toMeasure≤b := by
    apply le_of_forall_gt
    intro K hK
    obtain ⟨k,hk,hkK⟩ := exists_between hK
    apply lt_of_le_of_lt _ hkK
    let e := (k-b)/2
    have he : 0<e := ENNReal.half_pos (tsub_pos_of_lt hk).ne'
    obtain ⟨C,hCf,h⟩ := hU e he
    let d := e/(C+1)
    have hd : 0<d := ENNReal.div_pos he.ne' (ENNReal.add_ne_top.mpr ⟨hCf,ENNReal.one_ne_top⟩)
    unfold smallSetConcentrationDefect
    apply le_trans (iInf_le (fun ε : {ε : ℝ≥0∞ // 0<ε} =>
      ⨆ π : T, ⨆ A : {A : Event Ω // P.toMeasure A.val≤ε.val}, π.val.toMeasure A.val.val) ⟨d,hd⟩)
    apply iSup_le
    intro π
    apply iSup_le
    intro A
    have hD : C * P.toMeasure A.val.val≤e :=
      (mul_le_mul' (show C≤C+1 from le_self_add) A.property).trans ENNReal.mul_div_le
    calc
      _ ≤ C * P.toMeasure A.val.val+b+e := h π.val π.property A.val
      _ ≤ e+b+e := add_le_add_left (add_le_add_left hD b) e
      _ = (e+e)+b := by ac_rfl
      _ = k := by rw [ENNReal.add_halves (k-b),tsub_add_cancel_of_le hk.le]
  have hC' : smallSetConcentrationDefect T P.toMeasure=b :=
    le_antisymm hC ((hl _ inferInstance).trans (singularSup_le_concentration T _))
  have hS' : nullSingularMassSup T P.toMeasure=b :=
    le_antisymm ((singularSup_le_concentration T _).trans hC) (hl _ inferInstance)
  refine ⟨fun τ hτ => ⟨hSing τ hτ,(hl τ hτ).trans (singularSup_le_concentration T τ)⟩,hS',hC',?_,?_⟩
  · apply le_antisymm
    · rw [← hS']
      exact iInf_le (fun τ : {τ : Measure Ω // IsFiniteMeasure τ} => nullSingularMassSup T τ.val)
        ⟨P.toMeasure,inferInstance⟩
    · exact le_iInf (fun τ => hl τ.val τ.property)
  · apply le_antisymm
    · rw [← hC']
      exact iInf_le (fun τ : {τ : Measure Ω // IsFiniteMeasure τ} => smallSetConcentrationDefect T τ.val)
        ⟨P.toMeasure,inferInstance⟩
    · apply le_iInf
      intro τ
      have : IsFiniteMeasure τ.val := τ.property
      exact (hl τ.val τ.property).trans (singularSup_le_concentration T τ.val)

#print axioms exact_singular_and_concentration_minimax

section QuantitativeRootTiers

variable {R E : Type*} [Fintype R] [Fintype E]

def qualitativeRootGood (out : R→Set E) (p : E→Ω→ℝ≥0∞) : Set Ω :=
  {x | ∃ r, ∀ j∈out r, 0<p j x}

def quantitativeRootGood (out : R→Set E) (p : E→Ω→ℝ≥0∞) (δ : ℝ≥0∞) : Set Ω :=
  {x | ∃ r, ∀ j∈out r, δ≤p j x}

def thinDirectedAtom (p : E→Ω→ℝ≥0∞) (δ : ℝ≥0∞) (j : E) : Set Ω :=
  {x | 0<p j x ∧ p j x<δ}

omit [Fintype E] in
theorem thinDirectedAtom_measurable (p : E→Ω→ℝ≥0∞) (mp : ∀ j, Measurable (p j))
    (δ : ℝ≥0∞) (j : E) : MeasurableSet (thinDirectedAtom p δ j) :=
  (measurableSet_lt measurable_const (mp j)).inter (measurableSet_lt (mp j) measurable_const)

theorem quantitativeRootGood_measurable (out : R→Set E) (p : E→Ω→ℝ≥0∞)
    (mp : ∀ j, Measurable (p j)) (δ : ℝ≥0∞) :
    MeasurableSet (quantitativeRootGood out p δ) := by
  have eq : quantitativeRootGood out p δ =
      ⋃ r, ⋂ (j : E) (_ : j∈out r), {x | δ≤p j x} := by
    ext x; simp [quantitativeRootGood]
  rw [eq]
  exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun j => MeasurableSet.iInter
    (fun _ => measurableSet_le measurable_const (mp j))))

omit [Fintype R] in
/-- Sharp finite union estimate for the positive atoms lost to a
quantitative root threshold, measured with the original fixed clique
marginal tests. Unlike a local order estimate, the sum is uniform. -/
theorem quantitativeRootGood_thin_bound
    (out : R→Set E) (p : E→Ω→ℝ≥0∞) (δ : ℝ≥0∞) (μ : Measure Ω) :
    μ (qualitativeRootGood out p \ quantitativeRootGood out p δ) ≤
      ∑ j, μ (thinDirectedAtom p δ j) := by
  have hsub : qualitativeRootGood out p \ quantitativeRootGood out p δ ⊆
      ⋃ j, thinDirectedAtom p δ j := by
    rintro x ⟨⟨r,hp⟩,hnot⟩
    by_contra hz
    apply hnot
    refine ⟨r,fun j hj => le_of_not_gt ?_⟩
    intro hsmall
    exact hz (mem_iUnion.2 ⟨j,hp j hj,hsmall⟩)
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))

omit [Fintype R] in
theorem thinDirectedAtom_sum_tendsto_zero
    (p : E→Ω→ℝ≥0∞) (mp : ∀ j, Measurable (p j)) (μ : E→Measure Ω)
    [∀ j, IsFiniteMeasure (μ j)] (δ : ℕ→ℝ≥0∞) (hδ : Antitone δ)
    (h0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, μ j (thinDirectedAtom p (δ n) j)) atTop (𝓝 0) := by
  have h (j : E) :
      Tendsto (fun n => μ j (thinDirectedAtom p (δ n) j)) atTop (𝓝 0) := by
    have he : (⋂ n, thinDirectedAtom p (δ n) j)=∅ := by
      ext x
      simp only [mem_iInter,mem_empty_iff_false,iff_false]
      intro hx
      exact (hx 0).1.not_ge (ge_of_tendsto h0 (Eventually.of_forall (fun n => (hx n).2.le)))
    rw [← measure_empty (μ := μ j),← he]
    exact tendsto_measure_iInter_atTop (fun n => (thinDirectedAtom_measurable p mp (δ n) j).nullMeasurableSet)
      (fun a b hab _ hx => ⟨hx.1,hx.2.trans_le (hδ hab)⟩) ⟨0,measure_ne_top _ _⟩
  rw [← Finset.sum_const_zero]
  exact tendsto_finsetSum _ (fun j _ => h j)

#print axioms quantitativeRootGood_thin_bound
#print axioms thinDirectedAtom_sum_tendsto_zero

end QuantitativeRootTiers

end ExactConcentration
end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators Topology

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

abbrev JunctionArc (G : SimpleGraph I) := {e : I×I // G.Adj e.1 e.2}

def junctionOutward (G : SimpleGraph I) (r : I) : Set (JunctionArc G) :=
  {e | G.dist r e.val.1<G.dist r e.val.2}

noncomputable def junctionPhysicalArcMass
    (C : I→Set V) (m : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (m i)] (e : JunctionArc G) (x : ∀ v,X v) : ℝ≥0∞ :=
  junctionAtomOnChild C m e.val.1 e.val.2 (staticCliqueRead C e.val.2 x)

noncomputable def actualJunctionThreshold
    (G : SimpleGraph I) (C : I→Set V) (m : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (m i)] (η : ℝ≥0∞) : Set (∀ v,X v) :=
  quantitativeRootGood (junctionOutward G) (junctionPhysicalArcMass C m) η

noncomputable def actualJunctionThin
    (G : SimpleGraph I) (C : I→Set V) (m : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (m i)] (η : ℝ≥0∞) : ℝ≥0∞ :=
  let _ := Fintype.ofFinite (JunctionArc G)
  ∑ e : JunctionArc G, m e.val.2 {z | 0<junctionAtomOnChild C m e.val.1 e.val.2 z ∧
    junctionAtomOnChild C m e.val.1 e.val.2 z<η}

omit [Fintype I] in
theorem junctionArcMass_measurable
    (C : I→Set V) (m : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (m i)] (e : JunctionArc G) :
    Measurable (junctionPhysicalArcMass C m e) :=
  (measurable_junctionAtomOnChild C m e.val.1 e.val.2).comp (measurable_staticCliqueRead C e.val.2)

theorem actualJunctionGood_eq (hG : G.IsTree)
    (C : I→Set V) (m : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (m i)] :
    qualitativeRootGood (junctionOutward G) (junctionPhysicalArcMass C m)=
      (junctionBadEvent G C m)ᶜ := by
  ext x
  change (∃ r, ∀ e∈junctionOutward G r, 0<junctionPhysicalArcMass C m e x) ↔ x∉junctionBadEvent G C m
  rw [actual_bad_event_iff_no_allowed_root hG C m x,not_not]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,fun u v hA hD => hr ⟨(u,v),hA⟩ hD⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,fun e he => hr _ _ e.property he⟩

theorem actualJunctionThin_fixed_marginals
    (C : I→Set V) (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ) (η : ℝ≥0∞) :
    let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
    let _ := Fintype.ofFinite (JunctionArc G)
    (∑ e : JunctionArc G, (π : Measure (∀ v,X v))
      (thinDirectedAtom (junctionPhysicalArcMass C m) η e))=actualJunctionThin G C m η := by
  classical
  dsimp only [actualJunctionThin]
  apply Finset.sum_congr rfl
  intro e _
  have hi := congrArg (fun P : ProbabilityMeasure (CoordinateRecord (C e.val.2) X) =>
    (P : Measure (CoordinateRecord (C e.val.2) X))) (hπ e.val.2)
  change (π : Measure (∀ v,X v)).map (staticCliqueRead C e.val.2)=(μ e.val.2 : Measure _) at hi
  have mAtom := (measurable_junctionAtomOnChild C (fun i => (μ i : Measure (CoordinateRecord (C i) X))) e.val.1 e.val.2)
  have mSet : MeasurableSet {z | 0<junctionAtomOnChild C
      (fun i => (μ i : Measure (CoordinateRecord (C i) X))) e.val.1 e.val.2 z ∧
      junctionAtomOnChild C (fun i => (μ i : Measure (CoordinateRecord (C i) X))) e.val.1 e.val.2 z<η} :=
    (measurableSet_lt measurable_const mAtom).inter (measurableSet_lt mAtom measurable_const)
  rw [← hi,Measure.map_apply (measurable_staticCliqueRead C e.val.2) mSet]
  rfl

theorem actualJunctionThin_tendsto_zero
    (C : I→Set V) (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ)
    (δ : ℕ→ℝ≥0∞) (hδ : Antitone δ) (h0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => actualJunctionThin G C
      (fun i => (μ i : Measure (CoordinateRecord (C i) X))) (δ n)) atTop (𝓝 0) := by
  let _ := Fintype.ofFinite (JunctionArc G)
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  have he (n : ℕ) := actualJunctionThin_fixed_marginals (G := G) C μ π hπ (δ n)
  simp_rw [← he]
  exact thinDirectedAtom_sum_tendsto_zero (junctionPhysicalArcMass C m) (junctionArcMass_measurable C m)
    (fun _ => (π : Measure (∀ v,X v))) δ hδ h0

/-- Exact printed finite quantitative root estimate, relative to the
same canonical physical rooted law for every permitted root. -/
theorem actual_finite_junction_root_tiers
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hSep : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))))
    (default : ∀ v,X v) (r₀ : I)
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ)
    (η : ℝ≥0∞) (hη : 0<η) (hη₁ : η≤1) :
    let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
    let P₀ := rootedJunctionPhysicalLaw G C m default r₀
    let H := actualJunctionThreshold G C m η
    (π : Measure (∀ v,X v)).restrict H≤(↑(Fintype.card I)*η⁻¹^(Fintype.card I-1)) • P₀ ∧
    (π : Measure (∀ v,X v)) ((junctionBadEvent G C m)ᶜ\H)≤actualJunctionThin G C m η := by
  classical
  let _ := Fintype.ofFinite (JunctionArc G)
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let M := η⁻¹^(Fintype.card I-1)
  let P₀ := rootedJunctionPhysicalLaw G C m default r₀
  let D (r : I) := {x : ∀ v,X v | ∀ e∈rootEdgeList G r,
    η≤junctionAtomOnChild C m e.1 e.2 (staticCliqueRead C e.2 x)}
  have mD (r : I) : MeasurableSet (D r) := by
    have eq : D r=⋂ (e : I×I) (_ : e∈rootEdgeList G r),
      {x : ∀ v,X v | η≤junctionAtomOnChild C m e.1 e.2 (staticCliqueRead C e.2 x)} := by
      ext x; simp [D]
    rw [eq]
    exact MeasurableSet.iInter (fun e => MeasurableSet.iInter (fun _ =>
      measurableSet_le measurable_const ((measurable_junctionAtomOnChild C m e.1 e.2).comp
        (measurable_staticCliqueRead C e.2))))
  have hD : actualJunctionThreshold G C m η=⋃ r,D r := by
    ext x
    rw [mem_iUnion]
    change (∃ r, ∀ e∈junctionOutward G r, η≤junctionPhysicalArcMass C m e x) ↔ _
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r,fun e he => hr ⟨e,(mem_rootEdgeList.1 he).1⟩ (mem_rootEdgeList.1 he).2⟩
    · rintro ⟨r,hr⟩
      exact ⟨r,fun e he => hr e.val (mem_rootEdgeList.2 ⟨e.property,he⟩)⟩
  have hUpper (r : I) : (π : Measure (∀ v,X v)).restrict (D r)≤M • P₀ := by
    have hd := actual_root_atomic_domination hG C hRI cov m default r
      ((π : Measure (∀ v,X v)).restrict (D r)) η hη.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hη₁)
    rw [actual_canonical_root_independent hG C hRI m default hSep r r₀] at hd
    apply hd
    · have hρ := congrArg (fun ν : ProbabilityMeasure (CoordinateRecord (C r) X) =>
        (ν : Measure (CoordinateRecord (C r) X))) (hπ r)
      change (π : Measure (∀ v,X v)).map (stateRead (C r))=m r at hρ
      rw [← hρ]
      exact Measure.map_mono Measure.restrict_le_self (stateRead_measurable _)
    · intro e he
      have h : ∀ᵐ x ∂(π : Measure (∀ v,X v)).restrict (D r), x∈D r :=
        (ae_restrict_iff' (mD r)).2 (Eventually.of_forall (fun _ hx => hx))
      exact h.mono (fun x hx => hx e he)
  refine ⟨?_,?_⟩
  · rw [hD]
    apply Measure.le_iff.2
    intro A hA
    rw [Measure.restrict_apply hA,Measure.smul_apply,smul_eq_mul,mul_assoc]
    have eq : A∩(⋃ r,D r)=⋃ r,A∩D r := Set.inter_iUnion A D
    rw [eq]
    calc
      _ ≤ ∑' r, (π : Measure (∀ v,X v)) (A∩D r) := measure_iUnion_le _
      _ = ∑ r, (π : Measure (∀ v,X v)).restrict (D r) A := by rw [tsum_fintype]; simp_rw [Measure.restrict_apply hA]
      _ ≤ ∑ _r : I, M*P₀ A := Finset.sum_le_sum (fun r _ => by
        have H := Measure.le_iff'.1 (hUpper r) A
        rwa [Measure.smul_apply,smul_eq_mul] at H)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · have hh := quantitativeRootGood_thin_bound (junctionOutward G) (junctionPhysicalArcMass C m) η
      (π : Measure (∀ v,X v))
    rw [actualJunctionGood_eq hG C m,actualJunctionThin_fixed_marginals (G := G) C μ π hπ η] at hh
    exact hh

#print axioms actual_finite_junction_root_tiers
#print axioms actualJunctionThin_tendsto_zero

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators Topology

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

noncomputable def actualCanonicalJunctionProbability
    (G : SimpleGraph I) (C : I→Set V) (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (default : ∀ v,X v) (r₀ : I) : ProbabilityMeasure (∀ v,X v) where
  val := rootedJunctionPhysicalLaw G C (fun i => (μ i : Measure (CoordinateRecord (C i) X))) default r₀
  property := ⟨(rootedProgramPrefixLaw_mass C (fun i => (μ i : Measure (CoordinateRecord (C i) X)))
    default r₀ (rootEdgeList G r₀)).trans measure_univ⟩

/-- The sharp finite-tree defects use the single physical canonical
law, take the supremum over the full feasible family, and admit
an actual maximizing Borel-pattern optimizer and empty-tail witnesses. -/
theorem actual_finite_junction_defect
    [Fintype (JunctionWitness G)] (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected) (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hSep : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))))
    (default : ∀ v,X v) (r₀ : I) :
    let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
    let P₀ := actualCanonicalJunctionProbability G C μ default r₀
    let T := actualJunctionFamily C μ
    let B := junctionBadEvent G C m
    let b := ⨆ π : T, (π.val : Measure (∀ v,X v)) B
    P₀∈T ∧
    (∃ π∈T, (π : Measure (∀ v,X v)) B=b) ∧
    IsGreatest ((fun σ : Option (JunctionWitness G) → ∀ i, Measure (CoordinateRecord (C i) X) =>
      ∑ e : JunctionWitness G, σ (some e) r₀ univ) '' {σ | actualWitnessProgram G C m σ}) b ∧
    (∀ π∈T, ∀ η : ℝ≥0∞, 0<η → η≤1 →
      (π : Measure (∀ v,X v)).restrict (actualJunctionThreshold G C m η)≤
        (↑(Fintype.card I)*η⁻¹^(Fintype.card I-1)) • (P₀ : Measure (∀ v,X v)) ∧
      (π : Measure (∀ v,X v)) (Bᶜ\actualJunctionThreshold G C m η)≤actualJunctionThin G C m η) ∧
    (∀ τ : Measure (∀ v,X v), IsFiniteMeasure τ →
      ∃ π∈T, b≤(π : Measure (∀ v,X v)).singularPart τ univ) ∧
    nullSingularMassSup T (P₀ : Measure (∀ v,X v))=b ∧
    smallSetConcentrationDefect T (P₀ : Measure (∀ v,X v))=b ∧
    (⨅ τ : {τ : Measure (∀ v,X v) // IsFiniteMeasure τ},nullSingularMassSup T τ.val)=b ∧
    (⨅ τ : {τ : Measure (∀ v,X v) // IsFiniteMeasure τ},smallSetConcentrationDefect T τ.val)=b ∧
    (∃ D : ℕ→Set (∀ v,X v), (∀ n, MeasurableSet (D n)) ∧ Antitone D ∧
      (⋂ n,D n)=∅ ∧ ∀ n, ∃ π∈T, b≤(π : Measure (∀ v,X v)) (D n)) := by
  classical
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let P₀ := actualCanonicalJunctionProbability G C μ default r₀
  let T := actualJunctionFamily C μ
  let B := junctionBadEvent G C m
  let b := ⨆ π : T, (π.val : Measure (∀ v,X v)) B
  obtain ⟨π₀,hπ₀,hπmax⟩ := actual_finite_junction_bad_event_attains hG C hRI cov μ hSep
  have hb : (π₀ : Measure (∀ v,X v)) B=b :=
    le_antisymm (le_iSup (fun π : T => (π.val : Measure (∀ v,X v)) B) ⟨π₀,hπ₀⟩)
      (iSup_le (fun π => hπmax π.val π.property))
  have hP : P₀∈T := fun i => Subtype.ext (rootedJunctionPhysicalLaw_clique_marginals
    hG C hRI m default hSep r₀ i)
  have hQ : ∀ π∈T, ∀ η : ℝ≥0∞, 0<η → η≤1 →
      (π : Measure (∀ v,X v)).restrict (actualJunctionThreshold G C m η)≤
        (↑(Fintype.card I)*η⁻¹^(Fintype.card I-1)) • (P₀ : Measure (∀ v,X v)) ∧
      (π : Measure (∀ v,X v)) (Bᶜ\actualJunctionThreshold G C m η)≤actualJunctionThin G C m η :=
    fun π hπ η hη he => actual_finite_junction_root_tiers hG C hRI cov μ hSep default r₀ π hπ η hη he
  have hV : IsGreatest ((fun σ : Option (JunctionWitness G) → ∀ i, Measure (CoordinateRecord (C i) X) =>
      ∑ e : JunctionWitness G, σ (some e) r₀ univ) '' {σ | actualWitnessProgram G C m σ}) b := by
    obtain ⟨σ,hσ,he⟩ := actual_junction_witness_program_from_law G C μ π₀ hπ₀ r₀
    refine ⟨⟨σ,hσ,he.trans hb⟩,?_⟩
    rintro _ ⟨ρ,hρ,rfl⟩
    obtain ⟨π,hπ,hh⟩ := actual_junction_witness_program_to_law hG C hRI cov μ r₀ ρ hρ
    exact hh.trans (le_iSup (fun π : T => (π.val : Measure (∀ v,X v)) B) ⟨π,hπ⟩)
  obtain ⟨hNull,hTail⟩ := actual_finite_junction_lower_witnesses hG C hRI cov μ π₀ hπ₀
  change (∀ τ : Measure (∀ v,X v), IsFiniteMeasure τ →
    ∃ γ∈T, ∃ A, MeasurableSet A ∧ τ A=0 ∧ (π₀ : Measure (∀ v,X v)) B≤(γ : Measure (∀ v,X v)) A) at hNull
  change ∃ D : ℕ→Set (∀ v,X v), (∀ n, MeasurableSet (D n)) ∧ Antitone D ∧
    (⋂ n,D n)=∅ ∧ ∀ n, ∃ π∈T, (π₀ : Measure (∀ v,X v)) B≤(π : Measure (∀ v,X v)) (D n) at hTail
  rw [hb] at hNull hTail
  have hL : ∀ τ : Measure (∀ v,X v), IsFiniteMeasure τ → ∃ A : Event (∀ v,X v), τ A.val=0 ∧
      ∃ π∈T, b≤(π : Measure (∀ v,X v)) A.val := by
    intro τ hτ
    obtain ⟨π,hπ,A,mA,hA,hl⟩ := hNull τ hτ
    exact ⟨⟨A,mA⟩,hA,π,hπ,hl⟩
  have hU : ∀ ε : ℝ≥0∞, 0<ε → ∃ K : ℝ≥0∞, K≠∞ ∧
      ∀ π∈T, ∀ A : Event (∀ v,X v), (π : Measure (∀ v,X v)) A.val≤
        K*(P₀ : Measure (∀ v,X v)) A.val+b+ε := by
    intro ε hε
    let q : ℝ≥0∞ := 2⁻¹
    have hq : q<1 := by norm_num [q]
    let δ (n : ℕ) := q^n
    have hδ : Antitone δ := fun a b hab => pow_le_pow_right_of_le_one' hq.le hab
    have hlim := actualJunctionThin_tendsto_zero (G := G) C μ π₀ hπ₀ δ hδ
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    have hε' := (hlim.eventually_lt_const hε).exists
    obtain ⟨n,hn⟩ := hε'
    let K : ℝ≥0∞ := ↑(Fintype.card I)*(δ n)⁻¹^(Fintype.card I-1)
    let H := actualJunctionThreshold G C m (δ n)
    have hPos : 0<δ n := pos_iff_ne_zero.2 (pow_ne_zero _ (by norm_num [q]))
    have hLe : δ n≤1 := by simpa only [δ,pow_zero] using hδ (Nat.zero_le n)
    have hK : K≠∞ := ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top
      (ENNReal.inv_ne_top.2 hPos.ne'))
    refine ⟨K,hK,fun π hπ A => ?_⟩
    obtain ⟨hs,ht⟩ := hQ π hπ (δ n) hPos hLe
    let ρ : Measure (∀ v,X v) := π
    have hd : ρ.restrict H A.val≤K*(P₀ : Measure (∀ v,X v)) A.val := by
      have u := Measure.le_iff'.1 hs A.val
      rwa [Measure.smul_apply,smul_eq_mul] at u
    have hCover : A.val⊆(A.val∩H)∪(B∪(Bᶜ\H)) := by
      intro x hx
      by_cases z : x∈H
      · exact Or.inl ⟨hx,z⟩
      by_cases z' : x∈B
      · exact Or.inr (Or.inl z')
      · exact Or.inr (Or.inr ⟨z',z⟩)
    have hB : ρ B≤b := le_iSup (fun π : T => (π.val : Measure (∀ v,X v)) B) ⟨π,hπ⟩
    calc
      ρ A.val ≤ ρ ((A.val∩H)∪(B∪(Bᶜ\H))) := measure_mono hCover
      _ ≤ ρ (A.val∩H)+ρ (B∪(Bᶜ\H)) := measure_union_le _ _
      _ ≤ (K*(P₀ : Measure (∀ v,X v)) A.val)+(b+ε) :=
        add_le_add (by rwa [← Measure.restrict_apply A.property])
          ((measure_union_le _ _).trans (add_le_add hB (ht.trans hn.le)))
      _ = _ := by rw [add_assoc]
  obtain ⟨hS,hC₀,hZ₀,hC,hZ⟩ := exact_singular_and_concentration_minimax T P₀ b hU hL
  exact ⟨hP,⟨π₀,hπ₀,hb⟩,hV,hQ,fun τ hτ => (hS τ hτ).1,hC₀,hZ₀,hC,hZ,hTail⟩

#print axioms actual_finite_junction_defect

end InvariantsUniversality.Transport.JunctionGeometry


open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Classical Function

namespace InvariantsUniversality.Transport.Quotas

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev Event (Ω : Type*) [MeasurableSpace Ω] := {A : Set Ω // MeasurableSet A}

/-- A uniform small-cap estimate on the whole positive family, not a
pointwise absolute continuity statement. -/
def SmallCap (P : Measure Ω) (Q : Set (Event Ω → ℝ≥0∞)) : Prop :=
  ∀ e : ℝ≥0∞, 0 < e → ∃ d : ℝ≥0∞, 0 < d ∧
    ∀ (q : Event Ω → ℝ≥0∞), q ∈ Q → ∀ A : Event Ω, P A.val ≤ d → q A ≤ e

def FiniteProbabilityCharge (q : Event Ω → ℝ≥0∞) : Prop :=
  q ⟨∅,MeasurableSet.empty⟩ = 0 ∧ q ⟨univ,MeasurableSet.univ⟩ = 1 ∧
  ∀ (A B : Event Ω), Disjoint A.val B.val → q ⟨A.val ∪ B.val,A.property.union B.property⟩ = q A+q B

theorem reify_charge_of_smallCap (P : Measure Ω) [IsFiniteMeasure P]
    (q : Event Ω → ℝ≥0∞) (hq : FiniteProbabilityCharge q)
    (hCap : SmallCap P {q}) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ μ ≪ P ∧ ∀ A : Event Ω, μ A.val = q A := by
  classical
  have hAdd : ∀ ⦃A : ℕ → Set Ω⦄ (hA : ∀ n, MeasurableSet (A n)),
      Pairwise (Disjoint on A) →
      q ⟨⋃ n,A n,MeasurableSet.iUnion hA⟩ = ∑' n,q ⟨A n,hA n⟩ := by
    intro A hA hDis
    let head : ℕ → Set Ω := fun n => ⋃ i < n,A i
    let tail : ℕ → Set Ω := fun n => ⋃ i ≥ n,A i
    have hHead (n : ℕ) : MeasurableSet (head n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA i
    have hTail (n : ℕ) : MeasurableSet (tail n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA i
    have hd (n : ℕ) : Disjoint (head n) (tail n) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨hil,hix⟩ := mem_iUnion.mp hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      obtain ⟨hjl,hjx⟩ := mem_iUnion.mp hj
      exact (Set.disjoint_left.mp (hDis (ne_of_lt (hil.trans_le hjl)))) hix hjx
    have hHA (n : ℕ) : head n ∪ tail n = ⋃ i,A i := by
      ext x
      simp only [head,tail,mem_union,mem_iUnion,exists_prop]
      constructor
      · rintro (⟨i,_,hi⟩ | ⟨i,_,hi⟩) <;> exact ⟨i,hi⟩
      · rintro ⟨i,hi⟩
        rcases lt_or_ge i n with ht | ht
        · exact Or.inl ⟨i,ht,hi⟩
        · exact Or.inr ⟨i,ht,hi⟩
    have hSeq (n : ℕ) : q ⟨head n,hHead n⟩ = ∑ i ∈ Finset.range n,q ⟨A i,hA i⟩ := by
      induction n with
      | zero => simpa [head] using hq.1
      | succ n ih =>
        have hhs : head (n+1) = head n ∪ A n := biUnion_lt_succ A n
        have hs : A n ⊆ tail n := fun x hx => mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hx⟩⟩
        have e : (⟨head (n+1),hHead (n+1)⟩ : Event Ω) =
          ⟨head n ∪ A n,(hHead n).union (hA n)⟩ := Subtype.ext hhs
        rw [e,hq.2.2 ⟨head n,hHead n⟩ ⟨A n,hA n⟩ ((hd n).mono_right hs),ih,Finset.sum_range_succ]
    have hEmpty : (⋂ n, tail n) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
      obtain ⟨_,hix⟩ := mem_iUnion.mp hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hx (i+1))
      obtain ⟨hjl,hjx⟩ := mem_iUnion.mp hj
      exact (Set.disjoint_left.mp (hDis (ne_of_lt (Nat.lt_of_succ_le hjl)))) hix hjx
    have htAnti : Antitone tail := by
      intro n m hnm x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨hil,hix⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hnm.trans hil,hix⟩⟩
    have htP : Tendsto (fun n => P (tail n)) atTop (𝓝 0) := by
      rw [← measure_empty (μ:=P),← hEmpty]
      exact tendsto_measure_iInter_atTop (fun n => (hTail n).nullMeasurableSet) htAnti
        ⟨0,measure_ne_top P _⟩
    have htq : Tendsto (fun n => q ⟨tail n,hTail n⟩) atTop (𝓝 0) := by
      apply ENNReal.tendsto_nhds_zero.2
      intro e he
      obtain ⟨d,hd,hδ⟩ := hCap e he
      filter_upwards [ENNReal.tendsto_nhds_zero.1 htP d hd] with n hn
      exact hδ q (mem_singleton q) _ hn
    have hh : (fun n => (∑ i ∈ Finset.range n,q ⟨A i,hA i⟩) + q ⟨tail n,hTail n⟩) =
        (fun _ : ℕ => q ⟨⋃ i,A i,MeasurableSet.iUnion hA⟩) := by
      funext n
      rw [← hSeq n,← hq.2.2 _ _ (hd n)]
      congr 1
      exact Subtype.ext (hHA n)
    have hp : Tendsto (fun n => ∑ i ∈ Finset.range n,q ⟨A i,hA i⟩) atTop
        (𝓝 (∑' i,q ⟨A i,hA i⟩)) :=
      (ENNReal.hasSum_iff_tendsto_nat _).1 ENNReal.summable.hasSum
    have hL := hp.add htq
    rw [hh,add_zero] at hL
    exact tendsto_nhds_unique tendsto_const_nhds hL
  let μ := Measure.ofMeasurable (fun A hA => q ⟨A,hA⟩) hq.1 hAdd
  have hμ (A : Event Ω) : μ A.val = q A := Measure.ofMeasurable_apply _ _
  refine ⟨μ,⟨(hμ ⟨univ,MeasurableSet.univ⟩).trans hq.2.1⟩,?_ ,hμ⟩
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hPA
  rw [hμ ⟨A,hA⟩]
  apply le_antisymm _ bot_le
  by_contra! hp
  obtain ⟨d,_,hd⟩ := hCap (q ⟨A,hA⟩ / 2) (ENNReal.half_pos hp.ne')
  have hle := hd q (mem_singleton q) ⟨A,hA⟩ (hPA.trans_le bot_le)
  have hfin : q ⟨A,hA⟩ ≠ ∞ := by
    rw [← hμ ⟨A,hA⟩]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (subset_univ A)).trans_eq ((hμ ⟨univ,MeasurableSet.univ⟩).trans hq.2.1))
  exact (not_lt_of_ge hle) (ENNReal.half_lt_self hp.ne' hfin)

#print axioms reify_charge_of_smallCap

/-- Event evaluations, with the compact product topology on the codomain. -/
def eventRead (μ : Measure Ω) : Event Ω → ℝ≥0∞ := fun A => μ A.val

theorem eventRead_finiteProbabilityCharge (μ : Measure Ω) [IsProbabilityMeasure μ] :
    FiniteProbabilityCharge (eventRead μ) := by
  refine ⟨measure_empty,measure_univ,?_⟩
  intro A B hd
  exact measure_union hd B.property

theorem closed_finiteProbabilityCharge :
    IsClosed {q : Event Ω → ℝ≥0∞ | FiniteProbabilityCharge q} := by
  let P := Event Ω → ℝ≥0∞
  have hE (A : Event Ω) : Continuous (fun q : P => q A) := continuous_apply A
  let U : Event Ω := ⟨Set.univ,MeasurableSet.univ⟩
  let Z : Event Ω := ⟨∅,MeasurableSet.empty⟩
  let C (A B : Event Ω) : Event Ω := ⟨A.val ∪ B.val,A.property.union B.property⟩
  let Q := {q : P | q Z=0} ∩ ({q : P | q U=1} ∩
    ⋂ A : Event Ω, ⋂ B : Event Ω, ⋂ _ : Disjoint A.val B.val,
      {q : P | q (C A B) = q A + q B})
  have he : {q : P | FiniteProbabilityCharge q} = Q := by
    ext q
    simp only [Q,mem_inter_iff,mem_ofPred_eq,mem_iInter]
    rfl
  rw [he]
  exact (isClosed_eq (hE Z) continuous_const).inter ((isClosed_eq (hE U) continuous_const).inter
    (isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_eq (hE (C A B)) ((hE A).add (hE B))))

theorem smallCap_closure (P : Measure Ω) (Q : Set (Event Ω → ℝ≥0∞))
    (h : SmallCap P Q) : SmallCap P (closure Q) := by
  intro e he
  obtain ⟨d,hd,hde⟩ := h e he
  refine ⟨d,hd,?_⟩
  intro q hq A hA
  have hc : IsClosed {x : Event Ω → ℝ≥0∞ | x A ≤ e} :=
    isClosed_le (continuous_apply A) continuous_const
  exact (closure_minimal (fun r hr => hde r hr A hA) hc) hq

/-- The setwise compactification of a uniformly absolutely continuous family
has no ghost charges: all its points are physical countably additive laws. -/
theorem setwise_closure_is_compact_physical (P : Measure Ω) [IsFiniteMeasure P]
    (S : Set (ProbabilityMeasure Ω))
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S)) :
    let K := closure (eventRead ∘ ProbabilityMeasure.toMeasure '' S)
    IsCompact K ∧ SmallCap P K ∧
      ∀ q ∈ K, ∃ μ : ProbabilityMeasure Ω, μ.toMeasure ≪ P ∧ eventRead μ.toMeasure=q := by
  let T := eventRead ∘ ProbabilityMeasure.toMeasure '' S
  let K := closure T
  have hClosed : IsClosed {q : Event Ω → ℝ≥0∞ | FiniteProbabilityCharge q} :=
    closed_finiteProbabilityCharge
  have hS : T ⊆ {q : Event Ω → ℝ≥0∞ | FiniteProbabilityCharge q} := by
    rintro _ ⟨μ,_,rfl⟩
    exact eventRead_finiteProbabilityCharge μ.toMeasure
  have hCQ : SmallCap P K := smallCap_closure P T hCap
  refine ⟨isClosed_closure.isCompact,hCQ,?_⟩
  intro q hq
  have hP : FiniteProbabilityCharge q := closure_minimal hS hClosed hq
  have hU : SmallCap P {q} := by
    intro e he
    obtain ⟨d,hd,hD⟩ := hCQ e he
    refine ⟨d,hd,?_⟩
    intro r hr A hA
    cases (mem_singleton_iff.mp hr)
    exact hD q hq A hA
  obtain ⟨μ,hμ,hAc,hEv⟩ := reify_charge_of_smallCap P q hP hU
  exact ⟨⟨μ,hμ⟩,hAc,funext hEv⟩

#print axioms setwise_closure_is_compact_physical

theorem eventwise_continuous_lintegral {T : Type*} [TopologicalSpace T]
    (m : T → ProbabilityMeasure Ω)
    (hEvent : ∀ A : Event Ω, Continuous (fun t => (m t).toMeasure A.val))
    (f : Ω → ℝ≥0∞) (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) :
    Continuous (fun t => ∫⁻ x,f x ∂(m t).toMeasure) := by
  classical
  have hLower (g : Ω → ℝ≥0∞) (hG : ∀ x, g x ≤ 1) :
      LowerSemicontinuous (fun t => ∫⁻ x,g x ∂(m t).toMeasure) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have he : {t : T | (∫⁻ x,g x ∂(m t).toMeasure) ≤ r} =
        ⋂ (s : SimpleFunc Ω ℝ≥0∞), ⋂ (_ : ⇑s ≤ g), {t : T | s.lintegral (m t).toMeasure ≤ r} := by
      ext t
      simp only [mem_ofPred_eq,mem_iInter,MeasureTheory.lintegral,iSup_le_iff]
    change IsClosed {t : T | (∫⁻ x,g x ∂(m t).toMeasure) ≤ r}
    rw [he]
    refine isClosed_iInter fun s => isClosed_iInter fun hs => isClosed_le ?_ continuous_const
    unfold SimpleFunc.lintegral
    refine continuous_finsetSum _ (fun v hv => ?_)
    obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.1 hv
    have hV : s x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ((hs x).trans (hG x))
    exact (ENNReal.continuous_const_mul hV).comp
      (hEvent ⟨s ⁻¹' {s x},s.measurable (measurableSet_singleton _)⟩)
  apply continuous_iff_lower_upperSemicontinuous.mpr
  refine ⟨hLower f h1,?_⟩
  let g := fun x => (1 : ℝ≥0∞)-f x
  have hG : ∀ x, g x ≤ 1 := fun _ => tsub_le_self
  have heq : (fun t => ∫⁻ x,f x ∂(m t).toMeasure) =
      (fun v : ℝ≥0∞ => 1-v) ∘ (fun t => ∫⁻ x,g x ∂(m t).toMeasure) := by
    funext t
    have hg : Measurable g := measurable_const.sub hf
    have hF : ∫⁻ x,g x ∂(m t).toMeasure ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      exact (lintegral_mono hG).trans_eq (by simp)
    have hSum :
      (∫⁻ x,f x ∂(m t).toMeasure) + (∫⁻ x,g x ∂(m t).toMeasure) = 1 := by
      rw [← lintegral_add_right f hg]
      simp only [g,add_tsub_cancel_of_le (h1 _)]
      simp
    change _ = 1-(∫⁻ x,g x ∂(m t).toMeasure)
    rw [← hSum,ENNReal.add_sub_cancel_right hF]
  rw [heq]
  exact (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp_lowerSemicontinuous_antitone
    (hLower g hG) (fun _ _ h => tsub_le_tsub_left h _)

#print axioms eventwise_continuous_lintegral

theorem eventRead_injective : Function.Injective (eventRead (Ω:=Ω)) := by
  intro μ ν h
  ext A hA
  exact congrFun h ⟨A,hA⟩

abbrev UnitScore (Ω : Type*) [MeasurableSpace Ω] :=
  {f : Ω → ℝ≥0∞ // Measurable f ∧ ∀ x, f x ≤ 1}

noncomputable def scoreRead (μ : ProbabilityMeasure Ω) (f : UnitScore Ω) : ℝ≥0∞ :=
  ∫⁻ x,f.val x ∂μ.toMeasure

/-- Exact physically realized quota compactness for arbitrary index sets.
It never identifies the setwise coding topology with a norm topology. -/
theorem arbitrary_quota_compact_readback_of_smallCap (P : Measure Ω) [IsFiniteMeasure P]
    (S : Set (ProbabilityMeasure Ω))
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S)) :
    let K := closure (eventRead ∘ ProbabilityMeasure.toMeasure '' S)
    ∃ read : K → ProbabilityMeasure Ω,
      (∀ z : K, (read z).toMeasure ≪ P ∧ eventRead (read z).toMeasure=z.val) ∧
      (∀ f : UnitScore Ω, Continuous (fun z => scoreRead (read z) f)) ∧
      (∀ (I : Type*) (f : I → UnitScore Ω) (a b : I → ℝ≥0∞),
        (∀ J : Finset I, ∃ μ ∈ S, ∀ i ∈ J, a i ≤ scoreRead μ (f i) ∧ scoreRead μ (f i) ≤ b i) →
        ∃ z : K, ∀ i, a i ≤ scoreRead (read z) (f i) ∧ scoreRead (read z) (f i) ≤ b i) := by
  classical
  let K := closure (eventRead ∘ ProbabilityMeasure.toMeasure '' S)
  obtain ⟨hK,_,hP⟩ := setwise_closure_is_compact_physical P S hCap
  choose read hAc hEv using (fun z : K => hP z.val z.property)
  have hC (f : UnitScore Ω) : Continuous (fun z => scoreRead (read z) f) := by
    apply eventwise_continuous_lintegral read _ f.val f.property.1 f.property.2
    intro A
    have hFun : (fun z : K => (read z).toMeasure A.val) = fun z => z.val A := by
      funext z
      exact congrFun (hEv z) A
    rw [hFun]
    exact (continuous_apply A).comp continuous_subtype_val
  refine ⟨read,fun z => ⟨hAc z,hEv z⟩,hC,?_⟩
  intro I f a b hs
  have hc : IsCompact (Set.univ : Set K) := (isCompact_iff_compactSpace.mp hK).isCompact_univ
  let T (i : I) : Set K := {z | a i ≤ scoreRead (read z) (f i) ∧ scoreRead (read z) (f i) ≤ b i}
  have hT (i : I) : IsClosed (T i) :=
    (isClosed_le continuous_const (hC (f i))).inter (isClosed_le (hC (f i)) continuous_const)
  have hFin (J : Finset I) : (univ ∩ ⋂ i ∈ J, T i).Nonempty := by
    obtain ⟨μ,hM,hS⟩ := hs J
    let z : K := ⟨eventRead μ.toMeasure,subset_closure ⟨μ,hM,rfl⟩⟩
    have he : read z = μ := Subtype.ext (eventRead_injective (hEv z))
    refine ⟨z,mem_univ z,mem_iInter.mpr ?_⟩
    intro i
    refine mem_iInter.mpr fun hi => ?_
    change a i ≤ scoreRead (read z) (f i) ∧ scoreRead (read z) (f i) ≤ b i
    rw [he]
    exact hS i hi
  obtain ⟨z,_,hz⟩ := hc.inter_iInter_nonempty T hT hFin
  exact ⟨z,fun i => mem_iInter.mp hz i⟩

#print axioms arbitrary_quota_compact_readback_of_smallCap

/-- Eventwise domination, tested on the original measurable algebra. -/
def ChargeMinorant (q : Event Ω → ℝ≥0∞) (μ : Measure Ω) : Prop :=
  ∀ A : Event Ω, μ A.val ≤ q A

def PurePositiveCharge (r : Event Ω → ℝ≥0∞) : Prop :=
  ∀ μ : Measure Ω, ChargeMinorant r μ → μ=0

theorem finite_charge_le_one {q : Event Ω → ℝ≥0∞} (h : FiniteProbabilityCharge q)
    (A : Event Ω) : q A ≤ 1 := by
  let C : Event Ω := ⟨A.valᶜ,A.property.compl⟩
  have d : Disjoint A.val C.val := disjoint_compl_right
  have e : (⟨A.val ∪ C.val,A.property.union C.property⟩ : Event Ω) =
      ⟨univ,MeasurableSet.univ⟩ := Subtype.ext (union_compl_self A.val)
  have a := h.2.2 A C d
  rw [e,h.2.1] at a
  exact le_self_add.trans_eq a.symm

theorem countably_additive_part_exists (q : Event Ω → ℝ≥0∞)
    (hq : FiniteProbabilityCharge q) :
    ∃ μ : Measure Ω, ChargeMinorant q μ ∧
      (∀ ν : Measure Ω, ChargeMinorant q ν → ν ≤ μ) ∧
      (∀ A : Event Ω, μ A.val =
        ⨅ (T : ℕ → Event Ω) (_ : A.val ⊆ ⋃ i, (T i).val), ∑' i,q (T i)) ∧
      let r := fun A : Event Ω => q A-μ A.val
      r ⟨∅,MeasurableSet.empty⟩=0 ∧
      (∀ A B : Event Ω, Disjoint A.val B.val →
        r ⟨A.val ∪ B.val,A.property.union B.property⟩=r A+r B) ∧
      (∀ A : Event Ω, q A=μ A.val+r A) ∧ PurePositiveCharge r := by
  classical
  let v (A : Set Ω) := if h : MeasurableSet A then q ⟨A,h⟩ else ∞
  have v0 : v ∅ = 0 := by simp only [v,dite_eq_left MeasurableSet.empty,hq.1]
  let m := OuterMeasure.ofFunction v v0
  have hCar : ‹MeasurableSpace Ω› ≤ m.caratheodory := by
    intro A hA
    apply OuterMeasure.ofFunction_caratheodory
    intro B
    by_cases hB : MeasurableSet B
    · have hI := hB.inter hA
      have hD := hB.diff hA
      rw [show v (B∩A)=q ⟨B∩A,hI⟩ from dite_eq_left hI,
        show v (B \ A)=q ⟨B \ A,hD⟩ from dite_eq_left hD,
        show v B=q ⟨B,hB⟩ from dite_eq_left hB]
      have hdis : Disjoint (B∩A) (B \ A) :=
        disjoint_left.mpr fun _ hi hd => hd.2 hi.2
      have e : (⟨(B∩A)∪(B\A),hI.union hD⟩ : Event Ω) =
          ⟨B,hB⟩ := Subtype.ext (inter_union_sdiff B A)
      exact ((hq.2.2 ⟨B∩A,hI⟩ ⟨B\A,hD⟩ hdis).symm.trans (congrArg q e)).le
    · rw [show v B=∞ from dite_eq_right hB]
      exact le_top
  let μ := m.toMeasure hCar
  have hμ (A : Event Ω) : μ A.val = m A.val := toMeasure_apply m hCar A.property
  have hmin : ChargeMinorant q μ := fun A =>
    (hμ A).trans_le ((OuterMeasure.ofFunction_le A.val).trans_eq (dite_eq_left A.property))
  have hGreat (ν : Measure Ω) (hn : ChargeMinorant q ν) : ν ≤ μ := by
    have hn' : ν.toOuterMeasure ≤ m := by
      apply OuterMeasure.le_ofFunction.2
      intro A
      by_cases hA : MeasurableSet A
      · exact (hn ⟨A,hA⟩).trans_eq (show v A=q ⟨A,hA⟩ from dite_eq_left hA).symm
      · rw [show v A=∞ from dite_eq_right hA]
        exact le_top
    exact Measure.le_iff.mpr fun A hA => (hn' A).trans_eq (hμ ⟨A,hA⟩).symm
  let r := fun A : Event Ω => q A-μ A.val
  have hR (A : Event Ω) : q A=μ A.val+r A := by
    change q A=μ A.val+(q A-μ A.val)
    rw [add_comm,tsub_add_cancel_of_le (hmin A)]
  have hfin (A : Event Ω) : μ A.val ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hmin A).trans (finite_charge_le_one hq A))
  refine ⟨μ,hmin,hGreat,?_,?_⟩
  · intro A
    rw [hμ A,show m A.val=OuterMeasure.ofFunction v v0 A.val from rfl,
      OuterMeasure.ofFunction_eq_iInf_mem v v0 (fun T hT => dite_eq_right hT)]
    apply le_antisymm
    · refine le_iInf fun T => le_iInf fun hT => ?_
      exact iInf₂_le_of_le (fun i => (T i).val) (fun i => (T i).property)
        (iInf_le_of_le hT ((tsum_congr fun i => dite_eq_left (T i).property).le))
    · refine le_iInf fun T => le_iInf fun hMeas => le_iInf fun hT => ?_
      exact iInf₂_le_of_le (fun i => ⟨T i,hMeas i⟩) hT
        ((tsum_congr fun i => (show v (T i)=q ⟨T i,hMeas i⟩
          from dite_eq_left (hMeas i))).symm.le)
  change r ⟨∅,MeasurableSet.empty⟩=0 ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,hR,?_⟩
  · change q ⟨∅,MeasurableSet.empty⟩-μ ∅=0
    rw [measure_empty,tsub_zero,hq.1]
  · intro A B hd
    let C : Event Ω := ⟨A.val ∪ B.val,A.property.union B.property⟩
    change r C=r A+r B
    have hM : μ C.val = μ A.val + μ B.val := measure_union hd B.property
    have he : r C+μ C.val=r A+r B+μ C.val := by
      calc
        r C+μ C.val = q C := (add_comm ..).trans (hR C).symm
        _ = q A+q B := hq.2.2 A B hd
        _ = μ A.val+r A+(μ B.val+r B) := congrArg₂ (·+·) (hR A) (hR B)
        _ = r A+r B+μ C.val := by rw [hM]; ac_rfl
    exact le_antisymm (ENNReal.le_of_add_le_add_right (hfin C) he.le)
      (ENNReal.le_of_add_le_add_right (hfin C) he.ge)
  · intro ν hn
    have hsum : ChargeMinorant q (μ+ν) := by
      intro A
      rw [Measure.add_apply,hR A]
      exact add_le_add_right (hn A) _
    have hle := hGreat (μ+ν) hsum
    ext A hA
    change ν A=0
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_add_le_add_right (hfin ⟨A,hA⟩)
    have hur := Measure.le_iff.mp hle A hA
    simpa only [Measure.add_apply,bot_eq_zero,zero_add,add_comm] using hur

#print axioms countably_additive_part_exists

theorem charge_complement_sum {q : Event Ω → ℝ≥0∞} (h : FiniteProbabilityCharge q)
    (A : Event Ω) :
    q A+q ⟨A.valᶜ,A.property.compl⟩=1 := by
  let C : Event Ω := ⟨A.valᶜ,A.property.compl⟩
  have e : (⟨A.val ∪ C.val,A.property.union C.property⟩ : Event Ω) =
      ⟨univ,MeasurableSet.univ⟩ := Subtype.ext (union_compl_self A.val)
  have hA := h.2.2 A C (show Disjoint A.val C.val from disjoint_compl_right)
  rw [e,h.2.1] at hA
  exact hA.symm

theorem charge_monotone {q : Event Ω → ℝ≥0∞} (h : FiniteProbabilityCharge q)
    (A B : Event Ω) (hAB : A.val ⊆ B.val) : q A ≤ q B := by
  let C : Event Ω := ⟨B.val \ A.val,B.property.diff A.property⟩
  have e : (⟨A.val ∪ C.val,A.property.union C.property⟩ : Event Ω)=B :=
    Subtype.ext (union_sdiff_self.trans (union_eq_right.mpr hAB))
  have hd : Disjoint A.val C.val := disjoint_left.mpr fun _ ha hb => hb.2 ha
  exact le_self_add.trans_eq ((h.2.2 A C hd).symm.trans (congrArg q e))

theorem charge_union_le {q : Event Ω → ℝ≥0∞} (h : FiniteProbabilityCharge q)
    (A B : Event Ω) :
    q ⟨A.val ∪ B.val,A.property.union B.property⟩ ≤ q A+q B := by
  let C : Event Ω := ⟨B.val \ A.val,B.property.diff A.property⟩
  have hd : Disjoint A.val C.val := disjoint_left.mpr fun _ ha hb => hb.2 ha
  have e : (⟨A.val ∪ C.val,A.property.union C.property⟩ : Event Ω) =
      ⟨A.val ∪ B.val,A.property.union B.property⟩ := Subtype.ext union_sdiff_self
  rw [← e,h.2.2 A C hd]
  exact add_le_add_right (charge_monotone h C B sdiff_subset) _

def BoundsEmptyTails (q : Event Ω → ℝ≥0∞) (b : ℝ≥0∞) : Prop :=
  ∀ D : ℕ → Event Ω, Antitone (fun n => (D n).val) →
    (⋂ n,(D n).val)=∅ → (⨅ n,q (D n)) ≤ b

/-- Exact mass of the pure positive part, tested by actual empty Borel tails. -/
theorem pure_part_eq_empty_tail_bound (q : Event Ω → ℝ≥0∞) (hq : FiniteProbabilityCharge q) :
    ∃ μ : Measure Ω, ChargeMinorant q μ ∧
      (∀ ν : Measure Ω, ChargeMinorant q ν → ν ≤ μ) ∧
      IsLeast {b | BoundsEmptyTails q b} (1-μ univ) := by
  classical
  obtain ⟨μ,hμ,hMax,hCover,_⟩ := countably_additive_part_exists q hq
  have hMU : μ univ ≤ 1 := (hμ ⟨univ,MeasurableSet.univ⟩).trans_eq hq.2.1
  refine ⟨μ,hμ,hMax,?_,?_⟩
  · intro D hD hE
    let C (n : ℕ) : Set Ω := (D n).valᶜ
    have hC : Monotone C := fun i j hij => compl_subset_compl.mpr (hD hij)
    have hUnion : (⋃ n,C n)=univ := by
      change (⋃ n, (D n).valᶜ)=univ
      rw [← compl_iInter,hE,compl_empty]
    have ht : Tendsto (fun n => μ (C n)) atTop (𝓝 (μ univ)) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop hC
    let l := ⨅ n,q (D n)
    have hh (n : ℕ) : l+μ (C n) ≤ 1 := by
      calc
        l+μ (C n) ≤ q (D n)+q ⟨C n,(D n).property.compl⟩ :=
          add_le_add (iInf_le _ n) (hμ ⟨C n,(D n).property.compl⟩)
        _ = 1 := charge_complement_sum hq (D n)
    exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top hMU)
      (le_of_tendsto (ht.const_add l) (Eventually.of_forall hh))
  · intro b hb
    have hb' : BoundsEmptyTails q b := hb
    have hc : 1-b ≤ μ univ := by
      rw [hCover ⟨univ,MeasurableSet.univ⟩]
      refine le_iInf fun T => le_iInf fun ht => ?_
      let F (n : ℕ) : Set Ω := ⋃ i < n,(T i).val
      have hF (n : ℕ) : MeasurableSet (F n) :=
        MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (T i).property
      let D (n : ℕ) : Event Ω := ⟨(F n)ᶜ,(hF n).compl⟩
      have hFM : Monotone F := by
        intro i j hij x hx
        obtain ⟨k,hk⟩ := mem_iUnion.mp hx
        obtain ⟨hki,hx⟩ := mem_iUnion.mp hk
        exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hki.trans_le hij,hx⟩⟩
      have hD : Antitone fun n => (D n).val :=
        fun i j hij => compl_subset_compl.mpr (hFM hij)
      have hE : (⋂ n,(D n).val)=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨i,hxi⟩ := mem_iUnion.mp (ht (mem_univ x))
        exact (mem_iInter.mp hx (i+1))
          (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Nat.lt_succ_self i,hxi⟩⟩)
      have hQ (n : ℕ) : q ⟨F n,hF n⟩ ≤ ∑ i ∈ Finset.range n,q (T i) := by
        induction n with
        | zero => simpa [F] using hq.1.le
        | succ n ih =>
          have he : (⟨F (n+1),hF (n+1)⟩ : Event Ω) =
              ⟨F n ∪ (T n).val,(hF n).union (T n).property⟩ :=
            Subtype.ext (biUnion_lt_succ (fun i => (T i).val) n)
          rw [he,Finset.sum_range_succ]
          exact (charge_union_le hq ⟨F n,hF n⟩ (T n)).trans (add_le_add_left ih _)
      let s : ℝ≥0∞ := ∑' i,q (T i)
      have hd (n : ℕ) : 1-s ≤ q (D n) := by
        apply tsub_le_iff_right.mpr
        have hB := charge_complement_sum hq ⟨F n,hF n⟩
        rw [← hB,add_comm (q (D n)) s]
        exact add_le_add_left ((hQ n).trans (ENNReal.sum_le_tsum _)) _
      have hle := (le_iInf hd).trans (hb' D hD hE)
      exact tsub_le_iff_right.mpr (add_comm b s ▸ tsub_le_iff_right.mp hle)
    have hBM := tsub_le_tsub_left hc (1 : ℝ≥0∞)
    by_cases hB : b ≤ 1
    · simpa [ENNReal.sub_sub_cancel ENNReal.one_ne_top hB] using hBM
    · exact tsub_le_self.trans (le_of_not_ge hB)

#print axioms pure_part_eq_empty_tail_bound

/-- A uniform physically repaired family gives the upper pure-mass
bound; one decreasing empty sequence of attainable demands gives the
matching sharp lower bound in the true eventwise charge closure. -/
theorem greatest_pure_mass_of_physical_repair
    (P : Measure Ω) [IsFiniteMeasure P] (T S : Set (ProbabilityMeasure Ω)) (b : ℝ≥0∞)
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S))
    (hRepair : ∀ μ ∈ T, ∃ ν ∈ S, ∀ A : Event Ω, μ.toMeasure A.val ≤ ν.toMeasure A.val+b)
    (D : ℕ → Event Ω) (hD : Antitone (fun n => (D n).val))
    (hE : (⋂ n,(D n).val)=∅)
    (hW : ∀ n, ∃ μ ∈ T, b ≤ μ.toMeasure (D n).val) :
    let K := closure (eventRead ∘ ProbabilityMeasure.toMeasure '' T)
    IsGreatest {v | ∃ q ∈ K, ∃ μ : Measure Ω, ChargeMinorant q μ ∧
      (∀ ν : Measure Ω, ChargeMinorant q ν → ν ≤ μ) ∧ v=1-μ univ} b := by
  classical
  let Q := eventRead ∘ ProbabilityMeasure.toMeasure '' T
  let K := closure Q
  have hChr (q : Event Ω → ℝ≥0∞) (hq : q∈K) : FiniteProbabilityCharge q := by
    apply closure_minimal _ closed_finiteProbabilityCharge hq
    rintro _ ⟨μ,_,rfl⟩
    exact eventRead_finiteProbabilityCharge μ.toMeasure
  have hB (q : Event Ω → ℝ≥0∞) (hq : q∈K) : BoundsEmptyTails q b := by
    intro A hA hU
    apply ENNReal.le_of_forall_pos_le_add
    intro e he _
    obtain ⟨d,hd,hrest⟩ := hCap e (ENNReal.coe_pos.mpr he)
    have ht : Tendsto (fun n => P (A n).val) atTop (𝓝 0) := by
      rw [← measure_empty (μ:=P),← hU]
      exact tendsto_measure_iInter_atTop (fun n => (A n).property.nullMeasurableSet) hA
        ⟨0,measure_ne_top P _⟩
    obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.1 ht d hd).exists
    have hQ : Q ⊆ {f | f (A n) ≤ b+e} := by
      rintro _ ⟨μ,hM,rfl⟩
      obtain ⟨ν,hN,hD⟩ := hRepair μ hM
      have hV := hrest (eventRead ν.toMeasure) ⟨ν,hN,rfl⟩ (A n) hn
      change μ.toMeasure (A n).val ≤ b+e
      exact (hD (A n)).trans ((add_le_add_left hV _).trans_eq (add_comm ..))
    have hClosed : IsClosed {f : Event Ω → ℝ≥0∞ | f (A n) ≤ b+e} :=
      isClosed_le (continuous_apply (A n)) continuous_const
    exact (iInf_le _ n).trans (closure_minimal hQ hClosed hq)
  refine ⟨?_,?_⟩
  · let A (n : ℕ) : Set (Event Ω → ℝ≥0∞) := {q | b ≤ q (D n)}
    have hAc (n : ℕ) : IsClosed (A n) :=
      isClosed_le continuous_const (continuous_apply (D n))
    have hAff (J : Finset ℕ) : (K ∩ ⋂ n ∈ J,A n).Nonempty := by
      let k := J.sup id
      obtain ⟨μ,hμ,he⟩ := hW k
      let q := eventRead μ.toMeasure
      refine ⟨q,subset_closure ⟨μ,hμ,rfl⟩,mem_iInter.mpr fun n => mem_iInter.mpr fun hn => ?_⟩
      exact he.trans (measure_mono (hD (Finset.le_sup (f:=id) hn)))
    obtain ⟨q,hq,hD'⟩ := (isClosed_closure.isCompact : IsCompact K).inter_iInter_nonempty A hAc hAff
    obtain ⟨μ,hμ,hM,hLeast⟩ := pure_part_eq_empty_tail_bound q (hChr q hq)
    have h1 : 1-μ univ ≤ b := hLeast.2 (hB q hq)
    have h2 : b ≤ 1-μ univ := (le_iInf (fun n => mem_iInter.mp hD' n)).trans
      (hLeast.1 D hD hE)
    exact ⟨q,hq,μ,hμ,hM,le_antisymm h2 h1⟩
  · rintro v ⟨q,hq,μ,hμ,hM,rfl⟩
    obtain ⟨ν,hν,hN,hLeast⟩ := pure_part_eq_empty_tail_bound q (hChr q hq)
    have hE : μ=ν := le_antisymm (hN μ hμ) (hM ν hν)
    rw [hE]
    exact hLeast.2 (hB q hq)

#print axioms greatest_pure_mass_of_physical_repair

variable {V : Type*} {X : V → Type*} [∀ v, MeasurableSpace (X v)]

def FixedBudgets (p : (v : V) → Ω → X v) (w : (v : V) → Measure (X v)) :
    Set (ProbabilityMeasure Ω) :=
  {μ | ∀ v, μ.toMeasure.map (p v)=w v}

theorem fixedBudgets_closed_readback
    (p : (v : V) → Ω → X v) (hp : ∀ v, Measurable (p v))
    (w : (v : V) → Measure (X v)) (S : Set (ProbabilityMeasure Ω))
    (hS : S ⊆ FixedBudgets p w) (μ : ProbabilityMeasure Ω)
    (hμ : eventRead μ.toMeasure ∈ closure (eventRead ∘ ProbabilityMeasure.toMeasure '' S)) :
    μ ∈ FixedBudgets p w := by
  intro v
  ext A hA
  let C : Event Ω := ⟨p v ⁻¹' A,hp v hA⟩
  have hClosed : IsClosed {f : Event Ω → ℝ≥0∞ | f C=w v A} :=
    isClosed_eq (continuous_apply C) continuous_const
  have hSub : (eventRead ∘ ProbabilityMeasure.toMeasure '' S) ⊆
      {f : Event Ω → ℝ≥0∞ | f C=w v A} := by
    rintro _ ⟨ρ,hρ,rfl⟩
    change ρ.toMeasure (p v ⁻¹' A)=w v A
    rw [← Measure.map_apply (hp v) hA,hS hρ v]
  rw [Measure.map_apply (hp v) hA]
  exact closure_minimal hSub hClosed hμ

def FragmentRepair (b : ℝ≥0∞) (μ ν : ProbabilityMeasure Ω) : Prop :=
  ∃ l a c : Measure Ω, μ.toMeasure=l+a ∧ ν.toMeasure=l+c ∧ a univ≤b ∧ c univ≤b

theorem FragmentRepair.bounds (b : ℝ≥0∞) (μ ν : ProbabilityMeasure Ω)
    (h : FragmentRepair b μ ν) (f : UnitScore Ω) :
    scoreRead μ f ≤ scoreRead ν f+b ∧ scoreRead ν f ≤ scoreRead μ f+b := by
  obtain ⟨l,a,c,hμ,hν,ha,hc⟩ := h
  have hA : (∫⁻ x,f.val x ∂a) ≤ b := by
    exact (lintegral_mono f.property.2).trans (by simpa using ha)
  have hC : (∫⁻ x,f.val x ∂c) ≤ b := by
    exact (lintegral_mono f.property.2).trans (by simpa using hc)
  unfold scoreRead
  rw [hμ,hν,lintegral_add_measure,lintegral_add_measure]
  constructor
  · rw [add_assoc]
    exact add_le_add_right (hA.trans le_add_self) _
  · rw [add_assoc]
    exact add_le_add_right (hC.trans le_add_self) _

theorem FragmentRepair.event_bound (b : ℝ≥0∞) (μ ν : ProbabilityMeasure Ω)
    (h : FragmentRepair b μ ν) (A : Event Ω) :
    μ.toMeasure A.val ≤ ν.toMeasure A.val+b := by
  obtain ⟨l,a,c,hμ,hν,ha,_⟩ := h
  rw [hμ,hν,Measure.add_apply,Measure.add_apply,add_assoc]
  exact add_le_add_right ((measure_mono (subset_univ A.val)).trans (ha.trans le_add_self)) _

theorem physical_quota_repair_of_common_fragments
    (p : (v : V) → Ω → X v) (hp : ∀ v, Measurable (p v))
    (w : (v : V) → Measure (X v)) (P : Measure Ω) [IsFiniteMeasure P]
    (S : Set (ProbabilityMeasure Ω)) (hS : S ⊆ FixedBudgets p w) (b : ℝ≥0∞)
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S))
    (hRepair : ∀ μ ∈ FixedBudgets p w, ∃ ν ∈ S, FragmentRepair b μ ν)
    (I : Type*) (f : I → UnitScore Ω) (a c : I → ℝ≥0∞)
    (hF : ∀ J : Finset I, ∃ μ ∈ FixedBudgets p w,
      ∀ i ∈ J, a i ≤ scoreRead μ (f i) ∧ scoreRead μ (f i) ≤ c i) :
    ∃ ν : ProbabilityMeasure Ω, ν ∈ FixedBudgets p w ∧ ν.toMeasure ≪ P ∧
      ∀ i, a i-b ≤ scoreRead ν (f i) ∧ scoreRead ν (f i) ≤ c i+b := by
  obtain ⟨read,hR,_,hQ⟩ := arbitrary_quota_compact_readback_of_smallCap P S hCap
  obtain ⟨z,hz⟩ := hQ I f (fun i => a i-b) (fun i => c i+b) (by
    intro J
    obtain ⟨μ,hμ,hM⟩ := hF J
    obtain ⟨ν,hν,hV⟩ := hRepair μ hμ
    refine ⟨ν,hν,?_⟩
    intro i hi
    obtain ⟨hL,hU⟩ := hM i hi
    have hb := hV.bounds b μ ν (f i)
    exact ⟨tsub_le_iff_right.mpr (hL.trans hb.1), hb.2.trans (add_le_add_left hU _)⟩)
  refine ⟨read z,?_ ,(hR z).1,hz⟩
  apply fixedBudgets_closed_readback p hp w S hS
  rw [(hR z).2]
  exact z.property

theorem sharp_quota_slack_from_empty_tails
    (D : ℕ → Event Ω) (hD : Antitone (fun n => (D n).val))
    (hE : (⋂ n,(D n).val)=∅) (b r : ℝ≥0∞)
    (μ : ProbabilityMeasure Ω) (hμ : ∀ n, b-r ≤ μ.toMeasure (D n).val) :
    b ≤ r := by
  have hM : Tendsto (fun n => μ.toMeasure (D n).val) atTop (𝓝 0) := by
    rw [← measure_empty (μ:=μ.toMeasure),← hE]
    exact tendsto_measure_iInter_atTop (fun n => (D n).property.nullMeasurableSet) hD
      ⟨0,measure_ne_top _ _⟩
  have hl : b-r ≤ 0 := ge_of_tendsto hM (Eventually.of_forall hμ)
  exact (tsub_eq_zero_iff_le).1 (le_antisymm hl bot_le)

#print axioms physical_quota_repair_of_common_fragments
#print axioms sharp_quota_slack_from_empty_tails

open InvariantsUniversality.Transport.EntropyEnvelope

theorem entropy_event_linear_cap (P μ : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure μ]
    (hAC : μ ≪ P) (A : Event Ω) (k : ℝ) (hk : 0 < k) :
    μ A.val ≤ ENNReal.ofReal (Real.exp (k+1)) * P A.val +
      probabilityRelativeEntropy μ P / ENNReal.ofReal k := by
  let u := μ.rnDeriv P
  let F (x : Ω) := ENNReal.ofReal ((u x).toReal*Real.log (u x).toReal+1-(u x).toReal)
  let a := ENNReal.ofReal k
  let M := ENNReal.ofReal (Real.exp (k+1))
  have hM : ∀ᵐ x ∂P, u x ≤ M+F x/a := by
    filter_upwards [Measure.rnDeriv_lt_top μ P] with x hx
    have hxu : u x ≠ ∞ := hx.ne
    have hn : 0 ≤ (u x).toReal := ENNReal.toReal_nonneg
    by_cases h : (u x).toReal ≤ Real.exp (k+1)
    · have he : u x ≤ M := by nth_rw 1 [← ENNReal.ofReal_toReal hxu]; exact ENNReal.ofReal_le_ofReal h
      exact he.trans le_self_add
    · have h0 : 0 < (u x).toReal := (Real.exp_pos _).trans (lt_of_not_ge h)
      have hLog : k+1 ≤ Real.log (u x).toReal := by
        rw [← Real.log_exp (k+1)]
        exact Real.log_le_log (Real.exp_pos _) (le_of_lt (lt_of_not_ge h))
      have he : u x ≤ F x/a := by
        apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hk).ne')
          (Or.inl ENNReal.ofReal_ne_top)).2
        nth_rw 1 [← ENNReal.ofReal_toReal hxu]
        rw [← ENNReal.ofReal_mul hn]
        apply ENNReal.ofReal_le_ofReal
        have hi := mul_le_mul_of_nonneg_left hLog hn
        nlinarith
      exact he.trans le_add_self
  have hFm : Measurable F := by
    have hm : Measurable (fun x => (u x).toReal) := (Measure.measurable_rnDeriv μ P).ennreal_toReal
    exact ((hm.mul (Real.measurable_log.comp hm)).add measurable_const |>.sub hm).ennreal_ofReal
  calc
    μ A.val = ∫⁻ x in A.val,u x ∂P := (Measure.setLIntegral_rnDeriv hAC A.val).symm
    _ ≤ ∫⁻ x in A.val,M+F x/a ∂P := lintegral_mono_ae (ae_restrict_of_ae hM)
    _ = M * P A.val+(∫⁻ x in A.val,F x ∂P)/a := by
      rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ]
      simp_rw [div_eq_mul_inv,lintegral_mul_const _ hFm]
    _ ≤ M * P A.val+probabilityRelativeEntropy μ P/a := by
      rw [probabilityRelativeEntropy,ite_eq_left hAC]
      exact add_le_add_right (ENNReal.div_le_div_right
        (lintegral_mono_set (subset_univ A.val) |>.trans_eq (by rw [Measure.restrict_univ])) _) _

#print axioms entropy_event_linear_cap

theorem entropy_sublevel_smallCap (P : Measure Ω) [IsFiniteMeasure P] (L : ℝ≥0∞)
    (hL : L ≠ ∞) :
    SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure ''
      {μ : ProbabilityMeasure Ω | probabilityRelativeEntropy μ.toMeasure P ≤ L}) := by
  intro e he
  by_cases hE : e=∞
  · exact ⟨1,zero_lt_one,fun _ _ _ _ => hE ▸ le_top⟩
  let t := e/2
  have ht : 0 < t := ENNReal.half_pos he.ne'
  have htF : t ≠ ∞ := ENNReal.div_ne_top hE (by norm_num)
  let a := (L+1)/t
  have ha : 0 < a :=
    ENNReal.div_pos_iff.mpr ⟨(lt_of_lt_of_le zero_lt_one le_add_self).ne',htF⟩
  have haF : a ≠ ∞ := ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hL,ENNReal.one_ne_top⟩) ht.ne'
  let k := a.toReal
  have hk : 0 < k := ENNReal.toReal_pos ha.ne' haF
  have hka : ENNReal.ofReal k=a := ENNReal.ofReal_toReal haF
  let M := ENNReal.ofReal (Real.exp (k+1))
  have hM : 0 < M := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hMF : M ≠ ∞ := ENNReal.ofReal_ne_top
  let d := t/M
  refine ⟨d,ENNReal.div_pos_iff.mpr ⟨ht.ne',hMF⟩,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩ A hA
  have hAC := relative_entropy_ne_top_implies_ac μ.toMeasure P (ne_top_of_le_ne_top hL hμ)
  have h1 : M*P A.val ≤ t :=
    (mul_le_mul_right hA M).trans_eq (ENNReal.mul_div_cancel hM.ne' hMF)
  have h2 : probabilityRelativeEntropy μ.toMeasure P/a ≤ t := by
    apply (ENNReal.div_le_iff ha.ne' haF).2
    rw [show t*a = L+1 from ENNReal.mul_div_cancel ht.ne' htF]
    exact hμ.trans le_self_add
  exact (entropy_event_linear_cap P μ.toMeasure hAC A k hk).trans
    ((add_le_add h1 (by rwa [hka])).trans_eq (ENNReal.add_halves e))

#print axioms entropy_sublevel_smallCap

open InvariantsUniversality.Transport.InvariantEntropy

abbrev BoundedPrice (Ω : Type*) [MeasurableSpace Ω] :=
  {f : Ω → ℝ // Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C}

noncomputable def entropyPrice (μ P : Measure Ω) (f : BoundedPrice Ω) : ℝ :=
  (∫ x,f.val x ∂μ)+(∫ x,1-Real.exp (f.val x) ∂P)

theorem entropy_tangent_exp_le (d t : ℝ) (hd : 0 ≤ d) :
    d*t+1-Real.exp t ≤ entropyConvex d := by
  have h := entropyConvex_tangent hd (Real.exp_pos t)
  rw [Real.log_exp] at h
  have hi := entropy_log_term_nonneg (d/Real.exp t) (div_nonneg hd (Real.exp_pos t).le)
  change 0 ≤ entropyConvex (d / Real.exp t) at hi
  have hE : entropyConvex (Real.exp t)=Real.exp t*t+1-Real.exp t := by
    rw [entropyConvex,Real.log_exp]
  rw [hE] at h
  have hr := mul_nonneg (Real.exp_pos t).le hi
  linarith

theorem entropyPrice_eq_integral (μ P : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure P]
    (hAC : μ ≪ P) (f : BoundedPrice Ω) :
    let G := fun x => (μ.rnDeriv P x).toReal*f.val x+(1-Real.exp (f.val x))
    Integrable G P ∧ entropyPrice μ P f = ∫ x,G x ∂P := by
  let G := fun x => (μ.rnDeriv P x).toReal*f.val x+(1-Real.exp (f.val x))
  obtain ⟨C,hC⟩ := f.property.2
  have hF : Integrable f.val μ := Integrable.of_bound f.property.1.aestronglyMeasurable C
    (Eventually.of_forall hC)
  have hG : Integrable (fun x => (μ.rnDeriv P x).toReal*f.val x) P :=
    (integrable_toReal_rnDeriv_mul_iff hAC).2 hF
  have hExp : Integrable (fun x => Real.exp (f.val x)) P := by
    apply Integrable.of_bound (Real.measurable_exp.comp f.property.1).aestronglyMeasurable (Real.exp C)
    filter_upwards with x
    change ‖Real.exp (f.val x)‖ ≤ Real.exp C
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC x))
  have hJ : Integrable (fun x => 1-Real.exp (f.val x)) P := (integrable_const _).sub hExp
  refine ⟨hG.add hJ,?_⟩
  change entropyPrice μ P f = ∫ x,G x ∂P
  unfold entropyPrice
  rw [show (∫ x,G x ∂P)=_ from integral_add hG hJ,integral_toReal_rnDeriv_mul hAC]

theorem entropyPrice_le_entropy (μ P : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure P]
    (hAC : μ ≪ P) (f : BoundedPrice Ω) :
    ENNReal.ofReal (entropyPrice μ P f) ≤ probabilityRelativeEntropy μ P := by
  let G := fun x => (μ.rnDeriv P x).toReal*f.val x+(1-Real.exp (f.val x))
  obtain ⟨hI,hE⟩ := entropyPrice_eq_integral μ P hAC f
  have hG : Integrable G P := hI
  have gm : Measurable G :=
    (((Measure.measurable_rnDeriv μ P).ennreal_toReal.mul f.property.1).add
      (measurable_const.sub (Real.measurable_exp.comp f.property.1)))
  have hP : Integrable (fun x => max (G x) 0) P := by
    apply hG.mono (gm.max measurable_const).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [hE,probabilityRelativeEntropy,ite_eq_left hAC]
  refine (ENNReal.ofReal_le_ofReal (integral_mono hG hP (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hP (Eventually.of_forall (fun _ => le_max_right _ _))]
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  have hL := entropy_tangent_exp_le (μ.rnDeriv P x).toReal (f.val x) ENNReal.toReal_nonneg
  exact max_le ((show G x = _ from by dsimp [G]; ring).trans_le hL)
    (entropy_log_term_nonneg _ ENNReal.toReal_nonneg)

#print axioms entropyPrice_le_entropy

noncomputable def entropyProbe (d : Ω → ℝ) (n : ℕ) : Ω → ℝ := fun x =>
  if d x=0 then -(n : ℝ) else if |Real.log (d x)|≤(n : ℝ) then Real.log (d x) else 0

theorem entropyProbe_measurable (d : Ω → ℝ) (hd : Measurable d) (n : ℕ) :
    Measurable (entropyProbe d n) := by
  apply Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (Real.measurable_log.comp hd))
    measurable_const) (Real.measurable_log.comp hd) measurable_const

omit [MeasurableSpace Ω] in
theorem entropyProbe_bounded (d : Ω → ℝ) (n : ℕ) (x : Ω) :
    ‖entropyProbe d n x‖ ≤ (n : ℝ) := by
  unfold entropyProbe
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs with h0 h1
  · rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg hn]
  · simpa only [Real.norm_eq_abs] using h1
  · simpa only [norm_zero] using hn

omit [MeasurableSpace Ω] in
theorem entropyProbe_test_nonnegative (d : Ω → ℝ) (hd : ∀ x, 0 ≤ d x) (n : ℕ) (x : Ω) :
    0 ≤ d x*entropyProbe d n x+(1-Real.exp (entropyProbe d n x)) := by
  unfold entropyProbe
  split_ifs with h0 h1
  · have hE : Real.exp (-(n : ℝ)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
    simp only [h0,zero_mul,zero_add]
    exact sub_nonneg.mpr hE
  · rw [Real.exp_log (lt_of_le_of_ne (hd x) (Ne.symm h0))]
    have he := entropy_log_term_nonneg _ (hd x)
    linarith
  · simp

omit [MeasurableSpace Ω] in
theorem entropyProbe_test_limit (d : Ω → ℝ) (hd : ∀ x, 0 ≤ d x) (x : Ω) :
    Tendsto (fun n => ENNReal.ofReal (d x*entropyProbe d n x+
      (1-Real.exp (entropyProbe d n x)))) atTop
      (𝓝 (ENNReal.ofReal (entropyConvex (d x)))) := by
  by_cases h0 : d x=0
  · have hExp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hOne : Tendsto (fun n : ℕ => 1-Real.exp (-(n : ℝ))) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=1)).sub hExp
    rw [show entropyConvex (d x)=1 from by simp [h0,entropyConvex]]
    simpa [entropyProbe,h0,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hOne
  · apply (tendsto_const_nhds (x:=ENNReal.ofReal (entropyConvex (d x)))).congr'
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) |Real.log (d x)|] with n hn
    simp only [entropyProbe,ite_eq_right h0,ite_eq_left hn,Real.exp_log (lt_of_le_of_ne (hd x) (Ne.symm h0))]
    congr 1
    unfold entropyConvex
    ring

theorem entropy_le_of_all_bounded_prices
    (μ P : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure P]
    (hAC : μ ≪ P) (L : ℝ≥0∞)
    (hW : ∀ f : BoundedPrice Ω, ENNReal.ofReal (entropyPrice μ P f) ≤ L) :
    probabilityRelativeEntropy μ P ≤ L := by
  let d := fun x => (μ.rnDeriv P x).toReal
  have hd : Measurable d := (Measure.measurable_rnDeriv μ P).ennreal_toReal
  have hd0 : ∀ x, 0 ≤ d x := fun _ => ENNReal.toReal_nonneg
  let f (n : ℕ) : BoundedPrice Ω :=
    ⟨entropyProbe d n,entropyProbe_measurable d hd n,⟨n,entropyProbe_bounded d n⟩⟩
  let G (n : ℕ) (x : Ω) := d x*(f n).val x+(1-Real.exp ((f n).val x))
  have hm (n : ℕ) : Measurable (fun x => ENNReal.ofReal (G n x)) :=
    ((hd.mul (f n).property.1).add
      (measurable_const.sub (Real.measurable_exp.comp (f n).property.1))).ennreal_ofReal
  have ht (x : Ω) : Tendsto (fun n => ENNReal.ofReal (G n x)) atTop
      (𝓝 (ENNReal.ofReal (entropyConvex (d x)))) := entropyProbe_test_limit d hd0 x
  have hI (n : ℕ) : (∫⁻ x,ENNReal.ofReal (G n x) ∂P) ≤ L := by
    obtain ⟨hInt,hEq⟩ := entropyPrice_eq_integral μ P hAC (f n)
    have hG0 : 0 ≤ᵐ[P] G n := Eventually.of_forall (entropyProbe_test_nonnegative d hd0 n)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hG0,← hEq]
    exact hW (f n)
  rw [probabilityRelativeEntropy,ite_eq_left hAC]
  change (∫⁻ x,ENNReal.ofReal (entropyConvex (d x)) ∂P) ≤ L
  calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (G n x)) atTop ∂P :=
      lintegral_congr (fun x => (ht x).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x,ENNReal.ofReal (G n x) ∂P) atTop := lintegral_liminf_le hm
    _ ≤ L := liminf_le_of_frequently_le (Frequently.of_forall hI)

#print axioms entropy_le_of_all_bounded_prices

theorem eventwise_continuous_bounded_integral {T : Type*} [TopologicalSpace T]
    (m : T → ProbabilityMeasure Ω)
    (hEvent : ∀ A : Event Ω, Continuous (fun t => (m t).toMeasure A.val))
    (f : BoundedPrice Ω) :
    Continuous (fun t => ∫ x,f.val x ∂(m t).toMeasure) := by
  obtain ⟨M,hM⟩ := f.property.2
  let C := max M 1
  have hC : (0:ℝ)<C := (by norm_num : (0:ℝ)<1).trans_le (le_max_right ..)
  have hN (x : Ω) : |f.val x| ≤ C := (by simpa only [Real.norm_eq_abs] using hM x : |f.val x| ≤ M).trans
    (le_max_left ..)
  let g (x : Ω) := (f.val x+C)/(2*C)
  have hm : Measurable g := (f.property.1.add measurable_const).div measurable_const
  have hn (x : Ω) : 0 ≤ g x := div_nonneg (by linarith [(abs_le.mp (hN x)).1]) (by positivity)
  have h1 (x : Ω) : g x ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*C)).2
    linarith [(abs_le.mp (hN x)).2]
  let H (t : T) := ∫⁻ x,ENNReal.ofReal (g x) ∂(m t).toMeasure
  have hH : Continuous H := eventwise_continuous_lintegral m hEvent _ hm.ennreal_ofReal
    (fun x => (ENNReal.ofReal_le_ofReal (h1 x)).trans_eq ENNReal.ofReal_one)
  have hHt : Continuous (fun t => (H t).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have he : H t ≤ 1 :=
      (lintegral_mono (fun x => (ENNReal.ofReal_le_ofReal (h1 x)).trans_eq ENNReal.ofReal_one)).trans_eq (by simp)
    exact (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top he)).comp hH.continuousAt
  have he (t : T) : (∫ x,f.val x ∂(m t).toMeasure) = 2*C*(H t).toReal-C := by
    have hI : Integrable g (m t).toMeasure := Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall (fun x => (Real.norm_of_nonneg (hn x)).trans_le (h1 x)))
    have hF : ∀ x, f.val x = (2*C)*g x-C := by
      intro x
      dsimp [g]
      rw [mul_div_cancel₀ _ (ne_of_gt (by positivity : 0<2*C))]
      ring
    calc
      _ = ∫ x,(2*C)*g x-C ∂(m t).toMeasure := integral_congr_ae (Eventually.of_forall hF)
      _ = 2*C*(∫ x,g x ∂(m t).toMeasure)-C := by
        rw [integral_sub (hI.const_mul _) (integrable_const _),integral_const_mul]
        simp
      _ = _ := by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable]
  have hh : Continuous (fun t : T => 2*C*(H t).toReal-C) := by
    fun_prop
  convert hh using 1
  funext t
  exact he t

theorem eventwise_entropy_sublevel_closed {T : Type*} [TopologicalSpace T]
    (m : T → ProbabilityMeasure Ω) (P : Measure Ω) [IsFiniteMeasure P]
    (hEvent : ∀ A : Event Ω, Continuous (fun t => (m t).toMeasure A.val))
    (hAC : ∀ t, (m t).toMeasure ≪ P) (L : ℝ≥0∞) :
    IsClosed {t | probabilityRelativeEntropy (m t).toMeasure P ≤ L} := by
  have he : {t | probabilityRelativeEntropy (m t).toMeasure P ≤ L} =
      ⋂ f : BoundedPrice Ω,{t | ENNReal.ofReal (entropyPrice (m t).toMeasure P f) ≤ L} := by
    ext t
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h f => (entropyPrice_le_entropy _ _ (hAC t) f).trans h,
      fun h => entropy_le_of_all_bounded_prices _ _ (hAC t) L h⟩
  rw [he]
  exact isClosed_iInter fun f => isClosed_le
    (ENNReal.continuous_ofReal.comp ((eventwise_continuous_bounded_integral m hEvent f).add continuous_const))
    continuous_const

#print axioms eventwise_entropy_sublevel_closed

theorem physical_entropy_quota_repair_of_common_fragments
    (p : (v : V) → Ω → X v) (hp : ∀ v, Measurable (p v))
    (w : (v : V) → Measure (X v)) (P : Measure Ω) [IsFiniteMeasure P] (b L : ℝ≥0∞)
    (hL : L ≠ ∞)
    (hRepair : ∀ μ ∈ FixedBudgets p w, ∃ ν ∈ FixedBudgets p w,
      probabilityRelativeEntropy ν.toMeasure P ≤ L ∧ FragmentRepair b μ ν)
    (I : Type*) (f : I → UnitScore Ω) (a c : I → ℝ≥0∞)
    (hF : ∀ J : Finset I, ∃ μ ∈ FixedBudgets p w,
      ∀ i ∈ J, a i ≤ scoreRead μ (f i) ∧ scoreRead μ (f i) ≤ c i) :
    ∃ ν : ProbabilityMeasure Ω, ν ∈ FixedBudgets p w ∧
      probabilityRelativeEntropy ν.toMeasure P ≤ L ∧
      ∀ i, a i-b ≤ scoreRead ν (f i) ∧ scoreRead ν (f i) ≤ c i+b := by
  let S := {μ ∈ FixedBudgets p w | probabilityRelativeEntropy μ.toMeasure P ≤ L}
  let Q := eventRead ∘ ProbabilityMeasure.toMeasure '' S
  let K := closure Q
  have hS : S ⊆ FixedBudgets p w := fun _ h => h.1
  have hCap : SmallCap P Q := by
    intro e he
    obtain ⟨d,hd,h⟩ := entropy_sublevel_smallCap P L hL e he
    refine ⟨d,hd,?_⟩
    rintro _ ⟨ρ,hρ,rfl⟩ A hA
    exact h (eventRead ρ.toMeasure) ⟨ρ,hρ.2,rfl⟩ A hA
  obtain ⟨read,hR,_,hQ⟩ := arbitrary_quota_compact_readback_of_smallCap P S hCap
  obtain ⟨z,hz⟩ := hQ I f (fun i => a i-b) (fun i => c i+b) (by
    intro J
    obtain ⟨μ,hμ,hM⟩ := hF J
    obtain ⟨ν,hν,hB,hV⟩ := hRepair μ hμ
    refine ⟨ν,⟨hν,hB⟩,?_⟩
    intro i hi
    obtain ⟨hLo,hU⟩ := hM i hi
    have hb := hV.bounds b μ ν (f i)
    exact ⟨tsub_le_iff_right.mpr (hLo.trans hb.1), hb.2.trans (add_le_add_left hU _)⟩)
  have hEvent (A : Event Ω) : Continuous (fun t : K => (read t).toMeasure A.val) := by
    have he : (fun t : K => (read t).toMeasure A.val) = fun t => t.val A :=
      funext fun t => congrFun (hR t).2 A
    rw [he]
    exact (continuous_apply _).comp continuous_subtype_val
  let C : Set K := {t | probabilityRelativeEntropy (read t).toMeasure P ≤ L}
  have hCC : IsClosed C :=
    eventwise_entropy_sublevel_closed read P hEvent (fun t => (hR t).1) L
  have hSub : {t : K | t.val∈Q} ⊆ C := by
    intro t ht
    obtain ⟨ρ,hρ,he⟩ := ht
    have hRw : read t=ρ := Subtype.ext (eventRead_injective ((hR t).2.trans he.symm))
    change probabilityRelativeEntropy (read t).toMeasure P ≤ L
    rw [hRw]
    exact hρ.2
  have hDense : z ∈ closure {t : K | t.val ∈ Q} := by
    apply closure_subtype.2
    have he : Subtype.val '' {t : K | t.val ∈ Q} = Q := by
      ext q
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ht
      · intro hq
        exact ⟨⟨q,subset_closure hq⟩,hq,rfl⟩
    rw [he]
    exact z.property
  refine ⟨read z,?_,closure_minimal hSub hCC hDense,hz⟩
  apply fixedBudgets_closed_readback p hp w S hS
  rw [(hR z).2]
  exact z.property

#print axioms physical_entropy_quota_repair_of_common_fragments

/-- On a countably generated measurable space, the genuine compact
setwise body is metrizable by a fixed countable bank of event readings. -/
theorem compact_physical_event_body_metrizable [MeasurableSpace.CountablyGenerated Ω]
    (K : Set (Event Ω → ℝ≥0∞)) (hK : IsCompact K)
    (hPhys : ∀ q ∈ K, ∃ μ : ProbabilityMeasure Ω, eventRead μ.toMeasure=q) :
    TopologicalSpace.MetrizableSpace K := by
  classical
  let g (J : Finset ℕ) : Set Ω := ⋂ i ∈ J,MeasurableSpace.natGeneratingSequence Ω i
  have hg (J : Finset ℕ) : MeasurableSet (g J) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSpace.measurableSet_natGeneratingSequence (α:=Ω) i
  let G := Set.range g
  have hPi : IsPiSystem G := by
    rintro _ ⟨I,rfl⟩ _ ⟨J,rfl⟩ _
    refine ⟨I∪J,?_⟩
    ext x
    simp only [g,mem_iInter,Finset.mem_union,mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨hI,hJ⟩ i (hi | hj)
      exacts [hI i hi,hJ i hj]
  have hGen : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom G := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence (α:=Ω)]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨{i},by simp [g]⟩
    · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨J,rfl⟩; exact hg J)
  choose m hm using fun z : K => hPhys z.val z.property
  let F (z : K) (J : Finset ℕ) : ℝ := (z.val ⟨g J,hg J⟩).toReal
  have hContinuous : Continuous F := by
    apply continuous_pi
    intro J
    apply continuous_iff_continuousAt.mpr
    intro z
    have ht : z.val ⟨g J,hg J⟩ ≠ ∞ := by
      rw [← hm z]
      exact measure_ne_top _ _
    let E : Event Ω := ⟨g J,hg J⟩
    have hEval : Continuous (fun t : K => t.val E) :=
      (continuous_apply E).comp continuous_subtype_val
    change ContinuousAt ((fun x : ℝ≥0∞ => x.toReal) ∘ (fun t : K => t.val E)) z
    have hf : ContinuousAt (fun x : ℝ≥0∞ => x.toReal) (z.val E) :=
      ENNReal.continuousAt_toReal ht
    exact hf.comp (x:=z) hEval.continuousAt
  have hInjective : Function.Injective F := by
    intro z t hE
    have hx (J : Finset ℕ) : (m z).toMeasure (g J) = (m t).toMeasure (g J) := by
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [show ((m z).toMeasure (g J)).toReal=F z J from congrArg ENNReal.toReal (congrFun (hm z) ⟨g J,hg J⟩),
        show ((m t).toMeasure (g J)).toReal=F t J from congrArg ENNReal.toReal (congrFun (hm t) ⟨g J,hg J⟩)]
      exact congrFun hE J
    have hComp : (m z).toMeasure=(m t).toMeasure := by
      apply Measure.ext_of_generateFrom_of_iUnion G (fun _ => univ) hGen hPi
      · exact iUnion_const _
      · intro _
        exact ⟨∅,by simp [g]⟩
      · intro _
        exact measure_ne_top _ _
      · rintro _ ⟨J,rfl⟩
        exact hx J
    exact Subtype.ext ((hm z).symm.trans ((congrArg eventRead hComp).trans (hm t)))
  let hKC : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (hContinuous.isClosedEmbedding hInjective).isEmbedding.metrizableSpace

#print axioms compact_physical_event_body_metrizable

noncomputable def eventUnitScore (A : Event Ω) : UnitScore Ω :=
    ⟨A.val.indicator (fun _ => 1),measurable_const.indicator A.property,fun x => by
      by_cases hx : x ∈ A.val <;> simp [hx]⟩

theorem eventUnitScore_read (μ : ProbabilityMeasure Ω) (A : Event Ω) :
    scoreRead μ (eventUnitScore A) = μ.toMeasure A.val := by
  change (∫⁻ x,A.val.indicator (fun _ => 1) x ∂μ.toMeasure)=μ.toMeasure A.val
  rw [lintegral_indicator A.property,setLIntegral_one]

noncomputable def rewardSupremum (T : Set (ProbabilityMeasure Ω)) (f : UnitScore Ω) : ℝ≥0∞ :=
  ⨆ μ : T,scoreRead μ.val f

/-- The nonnegative deficit form of the book's V(f)-V_{ε,τ}(f).
For every term the unregularized score is bounded above by V(f). -/
noncomputable def entropicRewardDeficit
    (T : Set (ProbabilityMeasure Ω)) (τ : Measure Ω) (ε : ℝ≥0∞) (f : UnitScore Ω) : ℝ≥0∞ :=
  ⨅ μ : T, rewardSupremum T f-scoreRead μ.val f+ε*probabilityRelativeEntropy μ.val.toMeasure τ

noncomputable def maximumEntropicRewardDeficit
    (T : Set (ProbabilityMeasure Ω)) (τ : Measure Ω) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : UnitScore Ω, entropicRewardDeficit T τ ε f

theorem entropicRewardDeficit_upper_of_common_fragments
    (T : Set (ProbabilityMeasure Ω)) (hT : T.Nonempty) (P : Measure Ω) (b L ε : ℝ≥0∞)
    (hRepair : ∀ μ ∈ T, ∃ ν ∈ T, FragmentRepair b μ ν ∧ probabilityRelativeEntropy ν.toMeasure P ≤ L) :
    maximumEntropicRewardDeficit T P ε ≤ b+ε*L := by
  apply iSup_le
  intro f
  apply ENNReal.le_of_forall_pos_le_add
  intro e he _
  let v := rewardSupremum T f
  have hex : ∃ μ : T, v ≤ scoreRead μ.val f+e := by
    by_cases hv : v ≤ e
    · obtain ⟨μ,hμ⟩ := hT
      exact ⟨⟨μ,hμ⟩,hv.trans le_add_self⟩
    · have hV : v-(e:ℝ≥0∞) < v := ENNReal.sub_lt_self (by
        dsimp [v,rewardSupremum]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top
          (iSup_le fun μ => (lintegral_mono f.property.2).trans_eq (by simp)))
        ((ENNReal.coe_pos.mpr he).trans (lt_of_not_ge hv)).ne' (ENNReal.coe_pos.mpr he).ne'
      obtain ⟨μ,hμ⟩ := lt_iSup_iff.mp (show v-(e:ℝ≥0∞) < ⨆ μ : T,scoreRead μ.val f from hV)
      exact ⟨μ,tsub_le_iff_right.1 hμ.le⟩
  obtain ⟨μ,hμ⟩ := hex
  obtain ⟨ν,hν,hRep,hEnt⟩ := hRepair μ.val μ.property
  let u : T := ⟨ν,hν⟩
  have hBound : v-scoreRead ν f ≤ b+e := by
    apply tsub_le_iff_right.mpr
    have hh := add_le_add_left ((hRep.bounds b μ.val ν f).1) (e:ℝ≥0∞)
    exact (hμ.trans hh).trans_eq (by ac_rfl)
  unfold entropicRewardDeficit
  calc
    _ ≤ rewardSupremum T f-scoreRead ν f+ε*probabilityRelativeEntropy ν.toMeasure P :=
      iInf_le _ u
    _ ≤ (b+e)+ε*L := add_le_add hBound (mul_le_mul_right hEnt ε)
    _ = _ := by ac_rfl

theorem entropicRewardDeficit_lower_of_null_event
    (T : Set (ProbabilityMeasure Ω)) (τ : Measure Ω) (ε b : ℝ≥0∞) (hε : 0 < ε)
    (A : Event Ω) (hA : τ A.val=0) (hW : ∃ μ ∈ T, b ≤ μ.toMeasure A.val) :
    b ≤ maximumEntropicRewardDeficit T τ ε := by
  let f := eventUnitScore A
  apply le_trans _ (le_iSup (fun f => entropicRewardDeficit T τ ε f) f)
  obtain ⟨μ,hμ,hB⟩ := hW
  have hV : b ≤ rewardSupremum T f := by
    rw [← eventUnitScore_read μ A] at hB
    exact hB.trans (le_iSup (fun z : T => scoreRead z.val f) ⟨μ,hμ⟩)
  apply le_iInf
  intro ν
  by_cases hFin : probabilityRelativeEntropy ν.val.toMeasure τ=∞
  · rw [hFin,ENNReal.mul_top hε.ne',add_top]
    exact le_top
  · have hC := relative_entropy_ne_top_implies_ac ν.val.toMeasure τ hFin
    have hzero : scoreRead ν.val f=0 :=
      (eventUnitScore_read ν.val A).trans (hC hA)
    rw [hzero,tsub_zero]
    exact hV.trans le_self_add

theorem entropicRewardDeficit_minimax_bounds
    (T : Set (ProbabilityMeasure Ω)) (hT : T.Nonempty) (P : ProbabilityMeasure Ω)
    (b δ L ε : ℝ≥0∞) (hε : 0 < ε)
    (hRepair : ∀ μ ∈ T, ∃ ν ∈ T, FragmentRepair δ μ ν ∧ probabilityRelativeEntropy ν.toMeasure P.toMeasure ≤ L)
    (hNull : ∀ τ : ProbabilityMeasure Ω, ∃ A : Event Ω, τ.toMeasure A.val = 0 ∧
      ∃ μ ∈ T, b ≤ μ.toMeasure A.val) :
    b ≤ (⨅ τ : ProbabilityMeasure Ω, maximumEntropicRewardDeficit T τ.toMeasure ε) ∧
    (⨅ τ : ProbabilityMeasure Ω, maximumEntropicRewardDeficit T τ.toMeasure ε) ≤
      maximumEntropicRewardDeficit T P.toMeasure ε ∧
    maximumEntropicRewardDeficit T P.toMeasure ε ≤ δ+ε*L := by
  refine ⟨?_,iInf_le _ P,entropicRewardDeficit_upper_of_common_fragments T hT P.toMeasure δ L ε hRepair⟩
  apply le_iInf
  intro τ
  obtain ⟨A,hA,hW⟩ := hNull τ
  exact entropicRewardDeficit_lower_of_null_event T τ.toMeasure ε b hε A hA hW

#print axioms entropicRewardDeficit_minimax_bounds

/-- Restriction from all normalized bounded Borel observations to event readings. -/
noncomputable def eventReadOfScores (r : UnitScore Ω → ℝ≥0∞) : Event Ω → ℝ≥0∞ :=
  fun A => r (eventUnitScore A)

theorem eventReadOfScores_continuous : Continuous (eventReadOfScores (Ω:=Ω)) :=
  continuous_pi fun A => continuous_apply (eventUnitScore A)

theorem bounded_score_charge_closure_event_projection (T : Set (ProbabilityMeasure Ω)) :
    eventReadOfScores '' closure ((fun μ f => scoreRead μ f) '' T) =
      closure (eventRead ∘ ProbabilityMeasure.toMeasure '' T) := by
  let Q := (fun μ f => scoreRead μ f) '' T
  have he : eventReadOfScores '' Q = eventRead ∘ ProbabilityMeasure.toMeasure '' T := by
    rw [image_image]
    congr 1
    funext μ A
    exact eventUnitScore_read μ A
  have hC : Continuous (eventReadOfScores (Ω:=Ω)) := eventReadOfScores_continuous
  rw [← he]
  apply le_antisymm
  · exact hC.continuousOn.image_closure
  · exact closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image hC).isClosed

theorem greatest_pure_mass_in_bounded_score_closure
    (P : Measure Ω) [IsFiniteMeasure P] (T S : Set (ProbabilityMeasure Ω)) (b : ℝ≥0∞)
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S))
    (hRepair : ∀ μ ∈ T, ∃ ν ∈ S, FragmentRepair b μ ν)
    (D : ℕ → Event Ω) (hD : Antitone (fun n => (D n).val))
    (hE : (⋂ n,(D n).val)=∅)
    (hW : ∀ n, ∃ μ ∈ T, b ≤ μ.toMeasure (D n).val) :
    let K := closure ((fun μ f => scoreRead μ f) '' T)
    IsGreatest {v | ∃ r ∈ K, ∃ μ : Measure Ω, ChargeMinorant (eventReadOfScores r) μ ∧
      (∀ ν : Measure Ω, ChargeMinorant (eventReadOfScores r) ν → ν ≤ μ) ∧ v=1-μ univ} b := by
  let K := closure ((fun μ f => scoreRead μ f) '' T)
  have h := greatest_pure_mass_of_physical_repair P T S b hCap (by
    intro μ hμ
    obtain ⟨ν,hν,hF⟩ := hRepair μ hμ
    exact ⟨ν,hν,hF.event_bound b μ ν⟩) D hD hE hW
  rw [← bounded_score_charge_closure_event_projection T] at h
  refine ⟨?_,?_⟩
  · obtain ⟨q,⟨r,hr,hrq⟩,μ,hμ,hMax,hval⟩ := h.1
    exact ⟨r,hr,μ,hrq ▸ hμ,fun ν hν => hMax ν (hrq ▸ hν),hval⟩
  · rintro v ⟨r,hr,μ,hμ,hMax,rfl⟩
    exact h.2 ⟨eventReadOfScores r,⟨r,hr,rfl⟩,μ,hμ,hMax,rfl⟩

#print axioms greatest_pure_mass_in_bounded_score_closure


section BanachWeakReadback

noncomputable def indicatorL1 (P : Measure Ω) [IsFiniteMeasure P]
    (A : Event Ω) (c : ℝ) : Lp ℝ 1 P :=
  indicatorConstLp 1 A.property (measure_ne_top P A.val) c

theorem norm_indicatorL1_one (P : Measure Ω) [IsFiniteMeasure P] (A : Event Ω) :
    ‖indicatorL1 P A 1‖=P.real A.val := by
  rw [indicatorL1,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp

/-- An ordinary Banach-L¹ functional plus a sufficiently large integral
is a positive measure on indicators. -/
theorem L1_functional_indicator_measure (P : Measure Ω) [IsProbabilityMeasure P]
    (ℓ : Lp ℝ 1 P →L[ℝ] ℝ) :
    ∃ M : Measure Ω, M ≤ ENNReal.ofReal (2*‖ℓ‖+1) • P ∧
      ∀ A : Event Ω, M.real A.val=ℓ (indicatorL1 P A 1)+(‖ℓ‖+1)*P.real A.val := by
  classical
  let V : Event Ω := ⟨univ,MeasurableSet.univ⟩
  let q (A : Event Ω) := ℓ (indicatorL1 P A 1)+(‖ℓ‖+1)*P.real A.val
  have hBounds (A : Event Ω) : P.real A.val ≤ q A ∧ q A ≤ (2*‖ℓ‖+1)*P.real A.val := by
    have hn := ℓ.le_opNorm (indicatorL1 P A 1)
    rw [norm_indicatorL1_one P A,Real.norm_eq_abs] at hn
    obtain ⟨hl,hu⟩ := abs_le.mp hn
    exact ⟨by dsimp [q]; linarith,by dsimp [q]; linarith⟩
  have hq0 (A : Event Ω) : 0 ≤ q A := measureReal_nonneg.trans (hBounds A).1
  have hqV : 1 ≤ q V := by simpa only [V,probReal_univ] using (hBounds V).1
  have hv : 0 < q V := zero_lt_one.trans_le hqV
  have hAdd (A B : Event Ω) (hd : Disjoint A.val B.val) :
      q ⟨A.val∪B.val,A.property.union B.property⟩ = q A+q B := by
    dsimp only [q]
    have he : indicatorL1 P ⟨A.val ∪ B.val,A.property.union B.property⟩ 1 =
        indicatorL1 P A 1+indicatorL1 P B 1 :=
      indicatorConstLp_disjoint_union (p:=1) A.property B.property (measure_ne_top P _)
        (measure_ne_top P _) hd (1:ℝ)
    rw [he,map_add,measureReal_union hd B.property]
    ring
  let Q (A : Event Ω) := ENNReal.ofReal (q A/q V)
  have hQ : FiniteProbabilityCharge Q := by
    refine ⟨?_,?_,?_⟩
    · have he : indicatorL1 P ⟨∅,MeasurableSet.empty⟩ 1=0 := indicatorConstLp_empty
      change ENNReal.ofReal (q ⟨∅,MeasurableSet.empty⟩ / q V)=0
      have hqe : q ⟨∅,MeasurableSet.empty⟩=0 := by
        change ℓ (indicatorL1 P ⟨∅,MeasurableSet.empty⟩ 1)+(‖ℓ‖+1)*P.real ∅=0
        rw [he,map_zero,measureReal_empty,mul_zero,add_zero]
      simp only [hqe,zero_div,ENNReal.ofReal_zero]
    · change ENNReal.ofReal (q V/q V)=1
      rw [div_self hv.ne',ENNReal.ofReal_one]
    · intro A B hAB
      simp only [Q,hAdd A B hAB,add_div,ENNReal.ofReal_add (div_nonneg (hq0 A) hv.le)
        (div_nonneg (hq0 B) hv.le)]
  have hD : 0 < (2*‖ℓ‖+1 : ℝ) := by positivity
  let d := ENNReal.ofReal (2*‖ℓ‖+1)
  have hQB (A : Event Ω) : Q A ≤ d * P A.val := by
    change ENNReal.ofReal (q A/q V) ≤ d*P A.val
    have h := (div_le_self (hq0 A) hqV).trans (hBounds A).2
    have hM := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul hD.le,show ENNReal.ofReal (P.real A.val)=P A.val from
      ENNReal.ofReal_toReal (measure_ne_top P A.val)] at hM
    exact hM
  have hCap : SmallCap P {Q} := by
    intro a ha
    let b := a/d
    have hdt : d≠∞ := ENNReal.ofReal_ne_top
    have hdz : d≠0 := (ENNReal.ofReal_pos.mpr hD).ne'
    refine ⟨b,ENNReal.div_pos_iff.mpr ⟨ha.ne',hdt⟩,?_⟩
    intro r hr A hA
    cases (mem_singleton_iff.mp hr)
    exact (hQB A).trans ((mul_le_mul_right hA d).trans_eq (ENNReal.mul_div_cancel hdz hdt))
  obtain ⟨ν,_,_,hν⟩ := reify_charge_of_smallCap P Q hQ hCap
  let M := ENNReal.ofReal (q V) • ν
  have hMU (A : Event Ω) : M A.val=ENNReal.ofReal (q A) := by
    change (ENNReal.ofReal (q V) • ν) A.val=_
    rw [Measure.smul_apply,smul_eq_mul,hν A]
    change ENNReal.ofReal (q V)*ENNReal.ofReal (q A/q V)=_
    rw [← ENNReal.ofReal_mul hv.le,mul_div_cancel₀ _ hv.ne']
  refine ⟨M,?_ ,?_⟩
  · apply Measure.le_iff.2
    intro A hA
    have hm := ENNReal.ofReal_le_ofReal (hBounds ⟨A,hA⟩).2
    change ENNReal.ofReal (q ⟨A,hA⟩) ≤ ENNReal.ofReal ((2*‖ℓ‖+1)*(P A).toReal) at hm
    rw [ENNReal.ofReal_mul hD.le,ENNReal.ofReal_toReal (measure_ne_top P A)] at hm
    rw [hMU ⟨A,hA⟩,Measure.smul_apply,smul_eq_mul]
    exact hm
  · intro A
    rw [Measure.real_def,hMU A,ENNReal.toReal_ofReal (hq0 A)]

#print axioms L1_functional_indicator_measure

theorem indicatorL1_smul_one (P : Measure Ω) [IsFiniteMeasure P] (A : Event Ω) (c : ℝ) :
    indicatorL1 P A c = c • indicatorL1 P A 1 := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p:=1) (μ:=P) (hs:=A.property)
    (hμs:=measure_ne_top P A.val) (c:=c),
    indicatorConstLp_coeFn (p:=1) (μ:=P) (hs:=A.property)
    (hμs:=measure_ne_top P A.val) (c:=(1:ℝ)),
    Lp.coeFn_smul c (indicatorL1 P A 1)] with x hx hx1 hx2
  change indicatorL1 P A c x = (c • indicatorL1 P A 1) x
  rw [hx2]
  change indicatorL1 P A c x = c * indicatorL1 P A 1 x
  change indicatorL1 P A c x = A.val.indicator (fun _ => c) x at hx
  change indicatorL1 P A 1 x = A.val.indicator (fun _ => 1) x at hx1
  rw [hx,hx1]
  by_cases hA : x∈A.val <;> simp [hA]

noncomputable def L1dominatedIntegral
    (P M : Measure Ω) {c : ℝ≥0∞} (hc : c ≠ ∞) (h : M ≤ c • P) :
    Lp ℝ 1 P →L[ℝ] ℝ :=
  (L1.integralCLM (μ:=M)).comp (Lp.LpToLpOfMeasureLeSMul hc h)

theorem L1dominatedIntegral_apply (P M : Measure Ω) {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : M ≤ c • P) (f : Lp ℝ 1 P) :
    L1dominatedIntegral P M hc h f=∫ x,f x ∂M := by
  unfold L1dominatedIntegral
  rw [ContinuousLinearMap.comp_apply,← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul hc h f)

theorem L1dominatedIntegral_indicator (P M : Measure Ω) [IsFiniteMeasure P] {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : M ≤ c • P) (A : Event Ω) :
    L1dominatedIntegral P M hc h (indicatorL1 P A 1)=M.real A.val := by
  rw [L1dominatedIntegral_apply]
  have hAC : M ≪ P := Measure.absolutelyContinuous_of_le_smul h
  have he : ⇑(indicatorL1 P A 1)=ᵐ[M] A.val.indicator (fun _ => (1:ℝ)) :=
    hAC.ae_eq indicatorConstLp_coeFn
  rw [integral_congr_ae he,integral_indicator A.property,integral_const]
  simp [Measure.real_def]

theorem L1_functional_measure_difference (P : Measure Ω) [IsProbabilityMeasure P]
    (ℓ : Lp ℝ 1 P →L[ℝ] ℝ) :
    ∃ M : Measure Ω, M ≤ ENNReal.ofReal (2*‖ℓ‖+1) • P ∧
      ∀ f : Lp ℝ 1 P, ℓ f=(∫ x,f x ∂M)-(‖ℓ‖+1)*(∫ x,f x ∂P) := by
  obtain ⟨M,hM,hI⟩ := L1_functional_indicator_measure P ℓ
  let L := L1dominatedIntegral P M ENNReal.ofReal_ne_top hM
  have hSelf : P ≤ (1:ℝ≥0∞) • P := by simp
  let D := L1dominatedIntegral P P ENNReal.one_ne_top hSelf
  let F : Lp ℝ 1 P →L[ℝ] ℝ := L-(‖ℓ‖+1)•D
  have hEq : ∀ f : Lp ℝ 1 P, ℓ f=F f := by
    refine Lp.induction ENNReal.one_ne_top (fun f => ℓ f=F f) ?_ ?_
      (isClosed_eq ℓ.continuous F.continuous)
    · intro a A hA _
      let B : Event Ω := ⟨A,hA⟩
      change ℓ (indicatorL1 P B a)=F (indicatorL1 P B a)
      rw [indicatorL1_smul_one, map_smul,map_smul]
      congr 1
      change ℓ (indicatorL1 P B 1) = L (indicatorL1 P B 1) - (‖ℓ‖+1)*D (indicatorL1 P B 1)
      rw [show L (indicatorL1 P B 1)=M.real A from L1dominatedIntegral_indicator P M _ hM B,
        show D (indicatorL1 P B 1)=P.real A from L1dominatedIntegral_indicator P P _ hSelf B,
        hI B]
      change _ = ℓ (indicatorL1 P B 1) + (‖ℓ‖+1)*P.real A - (‖ℓ‖+1)*P.real A
      ring
    · intro _ _ hf hg _ hA hB
      rw [map_add,map_add,hA,hB]
  refine ⟨M,hM,?_⟩
  intro f
  rw [hEq]
  change L f-(‖ℓ‖+1)*D f=_
  rw [show L f=_ from L1dominatedIntegral_apply P M _ hM f,
    show D f=_ from L1dominatedIntegral_apply P P _ hSelf f]

#print axioms L1_functional_measure_difference

theorem integrable_actualRN (P M : Measure Ω) [IsFiniteMeasure M] :
    Integrable (fun x => (M.rnDeriv P x).toReal) P :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv M P).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top M P).ne

noncomputable def actualL1Density (P M : Measure Ω) [IsFiniteMeasure M] : Lp ℝ 1 P :=
  (integrable_actualRN P M).toL1 (fun x => (M.rnDeriv P x).toReal)

theorem actualL1Density_coe (P M : Measure Ω) [IsFiniteMeasure M] :
    ⇑(actualL1Density P M) =ᵐ[P] (fun x => (M.rnDeriv P x).toReal) :=
  Integrable.coeFn_toL1 (integrable_actualRN P M)

theorem L1_functional_density_as_bounded_readout (P : Measure Ω) [IsProbabilityMeasure P]
    (ℓ : Lp ℝ 1 P →L[ℝ] ℝ) :
    ∃ f : BoundedPrice Ω, ∀ μ : ProbabilityMeasure Ω, μ.toMeasure ≪ P →
      ℓ (actualL1Density P μ.toMeasure) = ∫ x,f.val x ∂μ.toMeasure := by
  obtain ⟨M,hM,hD⟩ := L1_functional_measure_difference P ℓ
  let C := 2*‖ℓ‖+1
  have hC : 0 < C := by positivity
  have hMa : M ≪ P := Measure.absolutelyContinuous_of_le_smul hM
  have hFM : IsFiniteMeasure M := by
    refine ⟨lt_of_le_of_lt (Measure.le_iff'.mp hM univ) ?_⟩
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  have hRN : M.rnDeriv P ≤ᵐ[P] fun _ => ENNReal.ofReal C := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv M P)
    intro A _ _
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (Measure.le_iff'.mp hM A)
  let g (x : Ω) := min C (M.rnDeriv P x).toReal
  have hgm : Measurable g := measurable_const.min (Measure.measurable_rnDeriv M P).ennreal_toReal
  have hgb : ∀ x, 0 ≤ g x ∧ g x ≤ C := fun _ => ⟨le_min hC.le ENNReal.toReal_nonneg,min_le_left ..⟩
  have hGe : g =ᵐ[P] (fun x => (M.rnDeriv P x).toReal) := by
    filter_upwards [hRN] with x hx
    apply min_eq_right
    simpa [ENNReal.toReal_ofReal hC.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  let k := ‖ℓ‖+1
  let f (x : Ω) := g x-k
  refine ⟨⟨f,hgm.sub measurable_const,⟨C+k,?_⟩⟩,?_⟩
  · intro x
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨h0,h1⟩ := hgb x
    constructor <;> dsimp [f,k] <;> linarith [norm_nonneg ℓ]
  · intro μ hμ
    rw [hD]
    let u := fun x => (μ.toMeasure.rnDeriv P x).toReal
    have hU : (actualL1Density P μ.toMeasure : Ω → ℝ)=ᵐ[P] u := actualL1Density_coe P μ.toMeasure
    have hInt : Integrable g μ.toMeasure := Integrable.of_bound hgm.aestronglyMeasurable C
      (Eventually.of_forall fun x => (Real.norm_of_nonneg (hgb x).1).trans_le (hgb x).2)
    have hOne : (∫ x,u x ∂P)=1 := by
      rw [Measure.integral_toReal_rnDeriv hμ,probReal_univ]
    have hI : (∫ x,u x ∂M) = ∫ x,g x ∂μ.toMeasure := by
      rw [← integral_toReal_rnDeriv_mul hMa,← integral_toReal_rnDeriv_mul hμ]
      refine integral_congr_ae (hGe.mono fun x hx => ?_)
      change g x=(M.rnDeriv P x).toReal at hx
      change (M.rnDeriv P x).toReal*u x=u x*g x
      rw [hx,mul_comm]
    rw [integral_congr_ae (hMa.ae_eq hU),integral_congr_ae hU,hOne,hI,mul_one]
    change _ = ∫ x,g x-k ∂μ.toMeasure
    rw [integral_sub hInt (integrable_const _),integral_const]
    simp [k]

theorem eventwise_continuous_banachWeak_density {T : Type*} [TopologicalSpace T]
    (m : T → ProbabilityMeasure Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (hAC : ∀ t, (m t).toMeasure ≪ P)
    (hEvent : ∀ A : Event Ω, Continuous (fun t => (m t).toMeasure A.val)) :
    Continuous (fun t => toWeakSpace ℝ (Lp ℝ 1 P) (actualL1Density P (m t).toMeasure)) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ (Lp ℝ 1 P)).flip
  intro ℓ
  obtain ⟨f,hf⟩ := L1_functional_density_as_bounded_readout P ℓ
  change Continuous (fun t => ℓ (actualL1Density P (m t).toMeasure))
  simpa only [hf _ (hAC _)] using eventwise_continuous_bounded_integral m hEvent f

#print axioms eventwise_continuous_banachWeak_density

abbrev WeakL1 (P : Measure Ω) := WeakSpace ℝ (Lp ℝ 1 P)

noncomputable def weakL1EventRead (P : Measure Ω) (u : WeakL1 P) (A : Event Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (L1dominatedIntegral P (P.restrict A.val) ENNReal.one_ne_top
    (by simpa using (Measure.restrict_le_self (μ:=P) (s:=A.val)))
    ((toWeakSpace ℝ (Lp ℝ 1 P)).symm u))

theorem weakL1EventRead_continuous (P : Measure Ω) :
    Continuous (weakL1EventRead P) := by
  apply continuous_pi
  intro A
  let L := L1dominatedIntegral P (P.restrict A.val) ENNReal.one_ne_top
    (by simpa using (Measure.restrict_le_self (μ:=P) (s:=A.val)))
  have hC := WeakBilin.eval_continuous (topDualPairing ℝ (Lp ℝ 1 P)).flip L
  change Continuous (fun u : WeakL1 P => L ((toWeakSpace ℝ (Lp ℝ 1 P)).symm u)) at hC
  exact ENNReal.continuous_ofReal.comp hC

theorem weakL1EventRead_density (P : Measure Ω) [IsFiniteMeasure P]
    (μ : ProbabilityMeasure Ω) (hAC : μ.toMeasure ≪ P) :
    weakL1EventRead P (toWeakSpace ℝ (Lp ℝ 1 P) (actualL1Density P μ.toMeasure)) =
      eventRead μ.toMeasure := by
  funext A
  unfold weakL1EventRead
  rw [LinearEquiv.symm_apply_apply,L1dominatedIntegral_apply]
  have hU := (Measure.restrict_le_self (μ:=P) (s:=A.val))
  have hrn := (Measure.absolutelyContinuous_of_le hU).ae_eq (actualL1Density_coe P μ.toMeasure)
  rw [integral_congr_ae hrn,Measure.setIntegral_toReal_rnDeriv hAC A.val]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem smallCap_compact_banachWeak_body (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace.CountablyGenerated Ω] (S : Set (ProbabilityMeasure Ω))
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S)) :
    let K := closure (eventRead ∘ ProbabilityMeasure.toMeasure '' S)
    ∃ m : K → ProbabilityMeasure Ω,
      (∀ z : K, (m z).toMeasure ≪ P ∧ eventRead (m z).toMeasure=z.val) ∧
      let F := fun z : K => toWeakSpace ℝ (Lp ℝ 1 P) (actualL1Density P (m z).toMeasure)
      Topology.IsEmbedding F ∧ IsCompact (Set.range F) ∧
      TopologicalSpace.MetrizableSpace (Set.range F) := by
  classical
  let K := closure (eventRead ∘ ProbabilityMeasure.toMeasure '' S)
  obtain ⟨hK,_,hPhys⟩ := setwise_closure_is_compact_physical P S hCap
  choose m hAC hv using fun z : K => hPhys z.val z.property
  let F := fun z : K => toWeakSpace ℝ (Lp ℝ 1 P) (actualL1Density P (m z).toMeasure)
  have hEvent (A : Event Ω) : Continuous (fun z => (m z).toMeasure A.val) := by
    have he : (fun z : K => (m z).toMeasure A.val) = fun z => z.val A :=
      funext fun z => congrFun (hv z) A
    rw [he]
    exact (continuous_apply A).comp continuous_subtype_val
  have hC : Continuous F := eventwise_continuous_banachWeak_density m P hAC hEvent
  have hR : weakL1EventRead P ∘ F = Subtype.val :=
    funext fun z => (weakL1EventRead_density P (m z) (hAC z)).trans (hv z)
  have hE : Topology.IsEmbedding F := Topology.IsEmbedding.of_comp hC
    (weakL1EventRead_continuous P) (hR.symm ▸ Topology.IsEmbedding.subtypeVal)
  have hRange : IsCompact (Set.range F) := by
    let hK' := isCompact_iff_compactSpace.mp hK
    exact isCompact_range hC
  let hMet : TopologicalSpace.MetrizableSpace K :=
    compact_physical_event_body_metrizable K hK (fun q hq => ⟨m ⟨q,hq⟩,hv ⟨q,hq⟩⟩)
  exact ⟨m,fun z => ⟨hAC z,hv z⟩,hE,hRange,hE.toHomeomorph.symm.isEmbedding.metrizableSpace⟩

#print axioms smallCap_compact_banachWeak_body

end BanachWeakReadback

section ExactEntropyFillConstant

theorem probabilityRelativeEntropy_le_log_of_dominated
    (P μ : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (C : ℝ) (hC : 1 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • P) :
    probabilityRelativeEntropy μ P ≤ ENNReal.ofReal (Real.log C) := by
  have hAC := Measure.absolutelyContinuous_of_le_smul hμ
  have hn : μ.rnDeriv P ≤ᵐ[P] fun _ => ENNReal.ofReal C := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ P)
    intro A _ _
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (Measure.le_iff'.mp hμ A)
  let d := fun x => (μ.rnDeriv P x).toReal
  let g := fun x => d x*Real.log C+1-d x
  have hd : Integrable d P := integrable_actualRN P μ
  have hdi : ∫ x,d x ∂P = 1 := by
    rw [Measure.integral_toReal_rnDeriv hAC,probReal_univ]
  have hG : Integrable g P := ((hd.mul_const _).add (integrable_const _)).sub hd
  have hg : ∀ᵐ x ∂P, entropyConvex (d x) ≤ g x := by
    filter_upwards [hn] with x hx
    have h0 : d x ≤ C := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
      rw [ENNReal.toReal_ofReal (zero_le_one.trans hC)] at h
      exact h
    have hp : 0 ≤ d x := ENNReal.toReal_nonneg
    by_cases he : d x=0
    · simp [g,entropyConvex,he]
    · have hLog := Real.log_le_log (lt_of_le_of_ne hp (Ne.symm he)) h0
      exact sub_le_sub_right (add_le_add_left (mul_le_mul_of_nonneg_left hLog hp) 1) _
  have hg0 : 0 ≤ᵐ[P] g := hg.mono fun x h => (entropy_log_term_nonneg _ ENNReal.toReal_nonneg).trans h
  rw [probabilityRelativeEntropy,ite_eq_left hAC]
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal (g x) ∂P := lintegral_mono_ae (hg.mono fun _ h => ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal (∫ x,g x ∂P) := (ofReal_integral_eq_lintegral_ofReal hG hg0).symm
    _ = _ := by
      congr 1
      change (∫ x, ((fun x : Ω => d x*Real.log C)+(fun _ : Ω => (1:ℝ))) x-d x ∂P)=Real.log C
      rw [integral_sub ((hd.mul_const _).add (integrable_const _)) hd]
      change (∫ x,d x*Real.log C+1 ∂P)-(∫ x,d x ∂P)=Real.log C
      rw [integral_add (hd.mul_const _) (integrable_const _),integral_mul_const,hdi,integral_const]
      simp

theorem probabilityRelativeEntropy_mixture_le
    (P μ ν : Measure Ω) [IsFiniteMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hSum : s+r=1)
    (hμ : μ ≪ P) (hν : ν ≪ P) :
    probabilityRelativeEntropy (ENNReal.ofReal s • μ + ENNReal.ofReal r • ν) P ≤
      ENNReal.ofReal s*probabilityRelativeEntropy μ P + ENNReal.ofReal r*probabilityRelativeEntropy ν P := by
  let M := ENNReal.ofReal s • μ + ENNReal.ofReal r • ν
  have hM : IsProbabilityMeasure M := by
    refine ⟨?_⟩
    change (ENNReal.ofReal s • μ + ENNReal.ofReal r • ν) univ=1
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_add hs hr,hSum,ENNReal.ofReal_one]
  have hAC : M ≪ P := (hμ.smul_left _).add_left (hν.smul_left _)
  apply entropy_le_of_all_bounded_prices M P hAC
  intro f
  obtain ⟨C,hC⟩ := f.property.2
  have hIμ : Integrable f.val μ := Integrable.of_bound f.property.1.aestronglyMeasurable C
    (Eventually.of_forall hC)
  have hIν : Integrable f.val ν := Integrable.of_bound f.property.1.aestronglyMeasurable C
    (Eventually.of_forall hC)
  have hPrice : entropyPrice M P f=s*entropyPrice μ P f+r*entropyPrice ν P f := by
    unfold entropyPrice
    change (∫ x,f.val x ∂(ENNReal.ofReal s • μ + ENNReal.ofReal r • ν))+
      (∫ x,1-Real.exp (f.val x) ∂P)=_
    rw [integral_add_measure (hIμ.smul_measure ENNReal.ofReal_ne_top)
      (hIν.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal hr,smul_eq_mul,smul_eq_mul]
    nlinarith [congrArg (fun z : ℝ => z*(∫ x,1-Real.exp (f.val x) ∂P)) hSum]
  rw [hPrice]
  exact ENNReal.ofReal_add_le.trans (by
    rw [ENNReal.ofReal_mul hs,ENNReal.ofReal_mul hr]
    exact add_le_add (mul_le_mul_right (entropyPrice_le_entropy μ P hμ f) _)
      (mul_le_mul_right (entropyPrice_le_entropy ν P hν f) _))

#print axioms probabilityRelativeEntropy_le_log_of_dominated
#print axioms probabilityRelativeEntropy_mixture_le

theorem mul_log_inverse_le_inv_exp (x : ℝ) (hx : 0 < x) :
    x*Real.log (1/x) ≤ (Real.exp 1)⁻¹ := by
  let y := (1/x) / Real.exp 1
  have hY : 0 < y := div_pos (one_div_pos.mpr hx) (Real.exp_pos _)
  have hL := Real.log_le_sub_one_of_pos hY
  have hEqu : Real.log y=Real.log (1/x)-1 :=
    (Real.log_div (one_div_pos.mpr hx).ne' (Real.exp_pos _).ne').trans
      (by rw [Real.log_exp])
  have hM : x*y = (Real.exp 1)⁻¹ := by
    dsimp [y]
    field_simp [hx.ne', (Real.exp_pos (1:ℝ)).ne']
  rw [hEqu] at hL
  have hh := mul_le_mul_of_nonneg_left hL hx.le
  calc
    _ = x*(Real.log (1/x)-1)+x := by ring
    _ ≤ x*(y-1)+x := add_le_add_left hh _
    _ = _ := by rw [← hM]; ring

theorem finite_entropy_fill_bound (P μ ν : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s r C N : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hSum : s+r=1)
    (hC : 1 ≤ C) (hN : 0 ≤ N) (hμ : μ ≪ P) (hν : ν ≪ P)
    (hRet : 0 < s → μ ≤ ENNReal.ofReal (C/s) • P)
    (hFill : 0 < r → probabilityRelativeEntropy ν P ≤ ENNReal.ofReal (N*Real.log (1/r))) :
    probabilityRelativeEntropy (ENNReal.ofReal s • μ+ENNReal.ofReal r • ν) P ≤
      ENNReal.ofReal (Real.log C+(N+1)/Real.exp 1) := by
  have hs1 : s ≤ 1 := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hLogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hA0 : 0 ≤ s*Real.log (C/s) := by
    rcases hs.eq_or_lt with h|h
    · rw [← h,zero_mul]
    · exact mul_nonneg hs (Real.log_nonneg ((le_div_iff₀ h).2 (by linarith)))
  have hB0 : 0 ≤ r*(N*Real.log (1/r)) := by
    rcases hr.eq_or_lt with h|h
    · rw [← h,zero_mul]
    · exact mul_nonneg hr (mul_nonneg hN (Real.log_nonneg ((le_div_iff₀ h).2 (by linarith))))
  have hA : ENNReal.ofReal s*probabilityRelativeEntropy μ P ≤ ENNReal.ofReal (s*Real.log (C/s)) := by
    rcases hs.eq_or_lt with h|h
    · rw [← h,zero_mul,ENNReal.ofReal_zero,zero_mul]
    · rw [ENNReal.ofReal_mul hs]
      exact mul_le_mul_right (probabilityRelativeEntropy_le_log_of_dominated P μ (C/s)
        ((le_div_iff₀ h).2 (by linarith)) (hRet h)) _
  have hB : ENNReal.ofReal r*probabilityRelativeEntropy ν P ≤ ENNReal.ofReal (r*(N*Real.log (1/r))) := by
    rcases hr.eq_or_lt with h|h
    · rw [← h,zero_mul,ENNReal.ofReal_zero,zero_mul]
    · rw [ENNReal.ofReal_mul hr]
      exact mul_le_mul_right (hFill h) _
  have hAr : s*Real.log (C/s) ≤ Real.log C+(Real.exp 1)⁻¹ := by
    rcases hs.eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact add_nonneg hLogC (inv_nonneg.mpr (Real.exp_pos _).le)
    · rw [Real.log_div (lt_of_lt_of_le zero_lt_one hC).ne' h.ne']
      have hEq : Real.log (1/s) = -Real.log s := by rw [one_div,Real.log_inv]
      have hS := mul_log_inverse_le_inv_exp s h
      have hCs := mul_le_mul_of_nonneg_right hs1 hLogC
      rw [one_mul] at hCs
      rw [hEq] at hS
      linarith
  have hBr : r*(N*Real.log (1/r)) ≤ N*(Real.exp 1)⁻¹ := by
    rcases hr.eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact mul_nonneg hN (inv_nonneg.mpr (Real.exp_pos _).le)
    · exact (by ac_rfl : r*(N*Real.log (1/r))=N*(r*Real.log (1/r))).trans_le
        (mul_le_mul_of_nonneg_left (mul_log_inverse_le_inv_exp r h) hN)
  refine (probabilityRelativeEntropy_mixture_le P μ ν s r hs hr hSum hμ hν).trans ?_
  apply (add_le_add hA hB).trans
  rw [← ENNReal.ofReal_add hA0 hB0]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.log C+(Real.exp 1)⁻¹)+N*(Real.exp 1)⁻¹ := add_le_add hAr hBr
    _ = _ := by ring

#print axioms finite_entropy_fill_bound

end ExactEntropyFillConstant

section UniformPhysicalResidual

open scoped NNReal

/-- Uniform small caps for the unnormalized residuals of any finite
junction repair. Even when normalized entropy grows as log(1/r),
small residual masses cannot spoil uniform integrability. -/
theorem unnormalized_residual_entropic_smallCap
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℝ) (hN : 0≤N) (e : ℝ≥0∞) (he : 0<e) :
    ∃ δ : ℝ≥0∞, 0<δ ∧ ∀ (Q : ProbabilityMeasure Ω) (r : ℝ)
      (_hr : 0≤r) (_h1 : r≤1),
      (0<r → probabilityRelativeEntropy Q.toMeasure P≤ENNReal.ofReal (N*Real.log (1/r))) →
      ∀ A : Event Ω, P A.val≤δ → (ENNReal.ofReal r • Q.toMeasure) A.val≤e := by
  by_cases he' : e=∞
  · exact ⟨1,zero_lt_one,by intros; rw [he']; exact le_top⟩
  let t := min 1 (e.toReal)
  have ht : 0<t := lt_min zero_lt_one (ENNReal.toReal_pos he.ne' he')
  have ht1 : t≤1 := min_le_left _ _
  have hte : ENNReal.ofReal t≤e := by
    rw [← ENNReal.ofReal_toReal he']
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  let L := ENNReal.ofReal (N*Real.log (1/t))
  obtain ⟨δ,hδ,hcap⟩ := entropy_sublevel_smallCap P L ENNReal.ofReal_ne_top e he
  refine ⟨δ,hδ,fun Q r hr h1 hKL A hA => ?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  by_cases hrt : r≤t
  · exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hrt)
      ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans (by simpa using hte)
  · have hpr : 0<r := ht.trans (lt_of_not_ge hrt)
    have hM : 1/r≤1/t := one_div_le_one_div_of_le ht (le_of_lt (lt_of_not_ge hrt))
    have hKL' : probabilityRelativeEntropy Q.toMeasure P≤L :=
      (hKL hpr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.log_le_log (one_div_pos.mpr hpr) hM) hN))
    have hQ := hcap (eventRead Q.toMeasure) ⟨Q,hKL',rfl⟩ A hA
    exact (mul_le_mul' (show ENNReal.ofReal r≤1 by simpa using ENNReal.ofReal_le_ofReal h1) hQ).trans_eq (one_mul _)

#print axioms unnormalized_residual_entropic_smallCap

/-- Constructive fixed convex envelope: event inequalities retain
convexity and a common controller, in addition to every clique budget. -/
theorem smallCap_event_envelope
    (P : Measure Ω) [IsFiniteMeasure P] (S : Set (ProbabilityMeasure Ω))
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S)) :
    let U := {μ : ProbabilityMeasure Ω | ∀ A : Event Ω, μ.toMeasure A.val ≤ ⨆ ν ∈ S, ν.toMeasure A.val}
    S⊆U ∧ SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' U) := by
  let U := {μ : ProbabilityMeasure Ω | ∀ A : Event Ω, μ.toMeasure A.val ≤ ⨆ ν ∈ S, ν.toMeasure A.val}
  refine ⟨fun μ hμ A => le_iSup₂ (f := fun ν _ => ν.toMeasure A.val) μ hμ,?_⟩
  intro e he
  obtain ⟨δ,hδ,h⟩ := hCap e he
  refine ⟨δ,hδ,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩ A hA
  apply (hμ A).trans
  exact iSup₂_le (fun ν hν => h (eventRead ν.toMeasure) ⟨ν,hν,rfl⟩ A hA)

#print axioms smallCap_event_envelope

theorem actualL1Density_convex_law
    (P μ ν : Measure Ω) [IsProbabilityMeasure P] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b : ℝ≥0) :
    actualL1Density P (a • μ + b • ν) =
      (a : ℝ) • actualL1Density P μ + (b : ℝ) • actualL1Density P ν := by
  apply Lp.ext
  have hA := Measure.rnDeriv_smul_left' μ P a
  have hB := Measure.rnDeriv_smul_left' ν P b
  have hS := Measure.rnDeriv_add' (a • μ) (b • ν) P
  filter_upwards [actualL1Density_coe P (a • μ + b • ν),actualL1Density_coe P μ,actualL1Density_coe P ν,
    Lp.coeFn_add ((a : ℝ) • actualL1Density P μ) ((b : ℝ) • actualL1Density P ν),
    Lp.coeFn_smul (a : ℝ) (actualL1Density P μ),Lp.coeFn_smul (b : ℝ) (actualL1Density P ν),
    hA,hB,hS,Measure.rnDeriv_ne_top μ P,Measure.rnDeriv_ne_top ν P] with x hZ hμ hν hAB hsa hsb h1 h2 h3 ht ht'
  rw [hZ,hAB]
  change ((a • μ + b • ν).rnDeriv P x).toReal =
    ((a : ℝ) • actualL1Density P μ) x + ((b : ℝ) • actualL1Density P ν) x
  rw [hsa,hsb]
  change ((a • μ + b • ν).rnDeriv P x).toReal =
    (a : ℝ) * actualL1Density P μ x + (b : ℝ) * actualL1Density P ν x
  rw [hμ,hν,h3]
  change (((a • μ).rnDeriv P x)+((b • ν).rnDeriv P x)).toReal = _
  rw [h1,h2]
  change ((a : ℝ≥0∞) * μ.rnDeriv P x + (b : ℝ≥0∞) * ν.rnDeriv P x).toReal=_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ht)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ht'),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.coe_toReal,ENNReal.coe_toReal]

#print axioms actualL1Density_convex_law

/-- Endpoint repair families made by retaining the good region and
canonically refilling the lost mass have one uniformly integrable
controller; the lost mass need not be bounded away from zero. -/
theorem retained_and_entropic_residual_smallCap
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Set Ω) (N : ℝ) (hN : 0≤N) (T S : Set (ProbabilityMeasure Ω))
    (hTier : ∀ ε : ℝ≥0∞, 0<ε → ∃ D : Event Ω, ∃ C : ℝ≥0∞, C≠∞ ∧ ∀ π∈T, π.toMeasure.restrict D.val≤C • P ∧
        π.toMeasure (G\D.val)≤ε)
    (hBuild : ∀ ν∈S, ∃ π∈T, ∃ (r : ℝ) (Q : ProbabilityMeasure Ω),
      0≤r ∧ r≤1 ∧ ν.toMeasure=π.toMeasure.restrict G+ENNReal.ofReal r • Q.toMeasure ∧
      (0<r → probabilityRelativeEntropy Q.toMeasure P≤ENNReal.ofReal (N*Real.log (1/r)))) :
    SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S) := by
  intro ε hε
  let e := ε/2
  have he : 0<e := ENNReal.half_pos hε.ne'
  have he' : 0<e/2 := ENNReal.half_pos he.ne'
  obtain ⟨D,C,hC,hD⟩ := hTier (e/2) he'
  obtain ⟨δ,hδ,hR⟩ := unnormalized_residual_entropic_smallCap P N hN e he
  let δ' := min δ ((e/2)/(C+1))
  have hd' : 0<δ' := lt_min hδ
    (ENNReal.div_pos he'.ne' (ENNReal.add_ne_top.mpr ⟨hC,ENNReal.one_ne_top⟩))
  refine ⟨δ',hd',?_⟩
  rintro _ ⟨ν,hν,rfl⟩ A hA
  obtain ⟨π,hπ,r,Q,hr,hr1,hn,hs⟩ := hBuild ν hν
  obtain ⟨hd,ht⟩ := hD π hπ
  have hA₁ : P A.val≤δ := hA.trans (min_le_left _ _)
  have hA₂ : P A.val≤(e/2)/(C+1) := hA.trans (min_le_right _ _)
  have hRR := hR Q r hr hr1 hs A hA₁
  have hRet : π.toMeasure.restrict G A.val≤e := by
    have hsub : A.val∩G ⊆ (A.val∩D.val)∪(G\D.val) := by
      intro z hz
      by_cases ha : z∈D.val
      · exact Or.inl ⟨hz.1,ha⟩
      · exact Or.inr ⟨hz.2,ha⟩
    have hU : π.toMeasure.restrict G A.val≤
        π.toMeasure.restrict D.val A.val+π.toMeasure (G\D.val) := by
      rw [Measure.restrict_apply A.property,Measure.restrict_apply A.property]
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hCapD : (C • P) A.val≤e/2 := by
      rw [Measure.smul_apply,smul_eq_mul]
      exact (mul_le_mul' (show C≤C+1 from le_self_add) hA₂).trans ENNReal.mul_div_le
    exact hU.trans ((add_le_add ((Measure.le_iff'.mp hd _).trans hCapD) ht).trans_eq
      (ENNReal.add_halves e))
  change ν.toMeasure A.val≤ε
  rw [hn,Measure.add_apply]
  exact (add_le_add hRet hRR).trans_eq (ENNReal.add_halves ε)

#print axioms retained_and_entropic_residual_smallCap

/-- The fixed-marginal cap envelope has an actual compact convex image
in the Banach weak topology of L1, containing the physical repairs. -/
theorem fixedBudget_weakCompact_convex_envelope
    (P : Measure Ω) [IsProbabilityMeasure P] [MeasurableSpace.CountablyGenerated Ω]
    (p : ∀ v, Ω→X v) (hp : ∀ v, Measurable (p v)) (w : ∀ v, Measure (X v))
    (S : Set (ProbabilityMeasure Ω)) (hS : S⊆FixedBudgets p w)
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S)) :
    let U := FixedBudgets p w ∩ {μ : ProbabilityMeasure Ω |
      ∀ A : Event Ω, μ.toMeasure A.val≤⨆ ν∈S,ν.toMeasure A.val}
    let K := (fun μ : ProbabilityMeasure Ω => toWeakSpace ℝ (Lp ℝ 1 P)
      (actualL1Density P μ.toMeasure)) '' U
    S⊆U ∧ (∀ μ∈U, μ.toMeasure ≪ P) ∧
      IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧ Convex ℝ K := by
  let U := FixedBudgets p w ∩ {μ : ProbabilityMeasure Ω |
    ∀ A : Event Ω, μ.toMeasure A.val≤⨆ ν∈S,ν.toMeasure A.val}
  let K := (fun μ : ProbabilityMeasure Ω => toWeakSpace ℝ (Lp ℝ 1 P)
    (actualL1Density P μ.toMeasure)) '' U
  let U₀ := {μ : ProbabilityMeasure Ω |
    ∀ A : Event Ω, μ.toMeasure A.val≤⨆ ν∈S,ν.toMeasure A.val}
  let J := closure (eventRead ∘ ProbabilityMeasure.toMeasure '' U)
  have hU : S⊆U := fun μ hμ => ⟨hS hμ,(smallCap_event_envelope P S hCap).1 hμ⟩
  have hC : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' U) := by
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := (smallCap_event_envelope P S hCap).2 ε hε
    exact ⟨δ,hδ,fun q hq A hA => h q (by
      obtain ⟨μ,hμ,rfl⟩ := hq
      exact ⟨μ,hμ.2,rfl⟩) A hA⟩
  obtain ⟨m,hm,hK⟩ := smallCap_compact_banachWeak_body P U hC
  change (∀ z : J, (m z).toMeasure≪P ∧ eventRead (m z).toMeasure = z.val) at hm
  have hmU (z : J) : m z∈U := by
    refine ⟨?_,?_⟩
    · intro v
      ext B hB
      let A : Event Ω := ⟨p v ⁻¹' B,hp v hB⟩
      have hz : z.val A=w v B := by
        have hClosed : IsClosed {q : Event Ω→ℝ≥0∞ | q A=w v B} :=
          isClosed_eq (continuous_apply A) continuous_const
        refine closure_minimal ?_ hClosed z.property
        rintro _ ⟨μ,hμ,rfl⟩
        have eq := congrArg (fun M : Measure (X v) => M B) (hμ.1 v)
        rwa [Measure.map_apply (hp v) hB] at eq
      rw [Measure.map_apply (hp v) hB]
      exact (congrFun (hm z).2 A).trans hz
    · intro A
      show (m z).toMeasure A.val ≤ _
      rw [show (m z).toMeasure A.val=z.val A from congrFun (hm z).2 A]
      have hClosed : IsClosed {q : Event Ω→ℝ≥0∞ | q A≤⨆ ν∈S,ν.toMeasure A.val} :=
        isClosed_le (continuous_apply A) continuous_const
      refine closure_minimal ?_ hClosed z.property
      rintro _ ⟨μ,hμ,rfl⟩
      exact hμ.2 A
  have hMem (μ : ProbabilityMeasure Ω) (hμ : μ∈U) : eventRead μ.toMeasure ∈ J :=
    subset_closure (show eventRead μ.toMeasure ∈ eventRead ∘ ProbabilityMeasure.toMeasure '' U
      from ⟨μ,hμ,rfl⟩)
  have hId (μ : ProbabilityMeasure Ω) (hμ : μ∈U) :
      m ⟨eventRead μ.toMeasure,hMem μ hμ⟩=μ := by
    apply Subtype.ext
    ext A hA
    exact congrFun (hm ⟨eventRead μ.toMeasure,hMem μ hμ⟩).2
      (⟨A,hA⟩ : Event Ω)
  have he : Set.range (fun z : J => toWeakSpace ℝ (Lp ℝ 1 P)
      (actualL1Density P (m z).toMeasure))=K := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨m z,hmU z,rfl⟩
    · rintro ⟨μ,hμ,rfl⟩
      refine ⟨⟨eventRead μ.toMeasure,hMem μ hμ⟩,?_⟩
      exact congrArg (fun ρ : ProbabilityMeasure Ω => toWeakSpace ℝ (Lp ℝ 1 P)
        (actualL1Density P ρ.toMeasure)) (hId μ hμ)
  change S⊆U ∧ (∀ μ∈U, μ.toMeasure ≪ P) ∧
      IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧ Convex ℝ K
  refine ⟨hU,fun μ hμ => ?_,?_,?_,?_⟩
  · rw [← hId μ hμ]
    exact (hm _).1
  · exact he ▸ hK.2.1
  · exact he ▸ hK.2.2
  · intro x hx y hy a b ha hb hab
    obtain ⟨μ,hμ,rfl⟩ := hx
    obtain ⟨ν,hν,rfl⟩ := hy
    let a₀ : ℝ≥0 := ⟨a,ha⟩
    let b₀ : ℝ≥0 := ⟨b,hb⟩
    have hab₀ : (a₀ : ℝ≥0∞) + (b₀ : ℝ≥0∞)=1 := by
      rw [← ENNReal.coe_add,← ENNReal.coe_one]
      congr 1
      exact NNReal.eq hab
    let M : Measure Ω := a₀ • μ.toMeasure + b₀ • ν.toMeasure
    have hM : IsProbabilityMeasure M := by
      refine ⟨?_⟩
      change (a₀ • μ.toMeasure + b₀ • ν.toMeasure) univ=1
      rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ]
      change (a₀ : ℝ≥0∞)*1+(b₀ : ℝ≥0∞)*1=1
      rwa [mul_one,mul_one]
    let π : ProbabilityMeasure Ω := ⟨M,hM⟩
    have hπ : π∈U := by
      refine ⟨fun v => ?_,fun A => ?_⟩
      · change (a₀ • μ.toMeasure+b₀ • ν.toMeasure).map (p v) = w v
        rw [Measure.map_add _ _ (hp v),Measure.map_smul _ (hp v).aemeasurable,
          Measure.map_smul _ (hp v).aemeasurable,hμ.1 v,hν.1 v]
        ext B _
        rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
        change (a₀ : ℝ≥0∞)*w v B+(b₀ : ℝ≥0∞)*w v B=w v B
        rw [← add_mul,hab₀,one_mul]
      · let c : ℝ≥0∞ := ⨆ ν∈S,ν.toMeasure A.val
        change M A.val≤c
        rw [show M=a₀ • μ.toMeasure+b₀ • ν.toMeasure from rfl,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
        change (a₀ : ℝ≥0∞)*μ.toMeasure A.val+(b₀ : ℝ≥0∞)*ν.toMeasure A.val≤c
        exact (add_le_add (mul_le_mul' le_rfl (hμ.2 A)) (mul_le_mul' le_rfl (hν.2 A))).trans_eq
          (by rw [← add_mul,hab₀,one_mul])
    refine ⟨π,hπ,?_⟩
    change toWeakSpace ℝ (Lp ℝ 1 P) (actualL1Density P (a₀ • μ.toMeasure+b₀ • ν.toMeasure))=_
    rw [actualL1Density_convex_law P _ _ a₀ b₀,map_add,map_smul,map_smul]
    rfl

#print axioms fixedBudget_weakCompact_convex_envelope

/-- All simultaneous finitely-feasible Borel quotas can use the same
actual weak-compact convex set at the exact common-fragment loss. -/
theorem weakCompact_convex_common_quota_repair
    (P : Measure Ω) [IsProbabilityMeasure P] [MeasurableSpace.CountablyGenerated Ω]
    (p : ∀ v, Ω→X v) (hp : ∀ v, Measurable (p v)) (w : ∀ v, Measure (X v))
    (S : Set (ProbabilityMeasure Ω)) (hS : S⊆FixedBudgets p w) (b : ℝ≥0∞)
    (hCap : SmallCap P (eventRead ∘ ProbabilityMeasure.toMeasure '' S))
    (hRepair : ∀ π∈FixedBudgets p w, ∃ ν∈S, FragmentRepair b π ν) :
    ∃ K : Set (WeakSpace ℝ (Lp ℝ 1 P)),
      IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧ Convex ℝ K ∧
      ∀ (I : Type*) (f : I→UnitScore Ω) (l u : I→ℝ≥0∞),
        (∀ J : Finset I, ∃ μ∈FixedBudgets p w,
          ∀ j∈J, l j≤scoreRead μ (f j) ∧ scoreRead μ (f j)≤u j) →
        ∃ ν∈FixedBudgets p w, ν.toMeasure≪P ∧
          toWeakSpace ℝ (Lp ℝ 1 P) (actualL1Density P ν.toMeasure)∈K ∧
          ∀ i, l i-b≤scoreRead ν (f i) ∧ scoreRead ν (f i)≤u i+b := by
  let U := FixedBudgets p w ∩ {μ : ProbabilityMeasure Ω |
    ∀ A : Event Ω, μ.toMeasure A.val≤⨆ ν∈S,ν.toMeasure A.val}
  let K := (fun μ : ProbabilityMeasure Ω => toWeakSpace ℝ (Lp ℝ 1 P)
    (actualL1Density P μ.toMeasure)) '' U
  have h := fixedBudget_weakCompact_convex_envelope P p hp w S hS hCap
  change S⊆U ∧ (∀ μ∈U, μ.toMeasure≪P) ∧
    IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧ Convex ℝ K at h
  obtain ⟨_,_,hK,hm,hCv⟩ := h
  refine ⟨K,hK,hm,hCv,?_⟩
  intro I f l u hF
  obtain ⟨read,hr,_,hQ⟩ := arbitrary_quota_compact_readback_of_smallCap P S hCap
  obtain ⟨z,hz⟩ := hQ I f (fun i => l i-b) (fun i => u i+b) (by
    intro J
    obtain ⟨π,hπ,hFJ⟩ := hF J
    obtain ⟨ν,hν,hFrag⟩ := hRepair π hπ
    refine ⟨ν,hν,?_⟩
    intro j hj
    obtain ⟨hl,hu⟩ := hFJ j hj
    obtain ⟨h₀,h₁⟩ := hFrag.bounds b π ν (f j)
    exact ⟨tsub_le_iff_right.2 (hl.trans h₀),h₁.trans (add_le_add_left hu b)⟩)
  have hU : read z∈U := by
    refine ⟨?_,?_⟩
    · intro v
      ext E hE
      let A : Event Ω := ⟨p v ⁻¹' E,(hp v) hE⟩
      have hval : z.val A=w v E := by
        have hClosed : IsClosed {q : Event Ω→ℝ≥0∞ | q A=w v E} :=
          isClosed_eq (continuous_apply A) continuous_const
        refine closure_minimal ?_ hClosed z.property
        rintro _ ⟨μ,hμ,rfl⟩
        have eq := congrArg (fun M : Measure (X v) => M E) (hS hμ v)
        rwa [Measure.map_apply (hp v) hE] at eq
      rw [Measure.map_apply (hp v) hE]
      exact (congrFun (hr z).2 A).trans hval
    · intro A
      show (read z).toMeasure A.val ≤ _
      rw [show (read z).toMeasure A.val=z.val A from congrFun (hr z).2 A]
      have hClosed : IsClosed {q : Event Ω→ℝ≥0∞ | q A≤⨆ ν∈S,ν.toMeasure A.val} :=
        isClosed_le (continuous_apply A) continuous_const
      refine closure_minimal ?_ hClosed z.property
      rintro _ ⟨μ,hμ,rfl⟩
      exact le_iSup₂ (f := fun ρ _ => ρ.toMeasure A.val) μ hμ
  exact ⟨read z,hU.1,(hr z).1,⟨read z,hU,rfl⟩,hz⟩

#print axioms weakCompact_convex_common_quota_repair

end UniformPhysicalResidual

end InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators

variable {V : Type*} [Countable V] {X : V→Type*}
  [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]


omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
def restrictRecordEquiv {A B : Set V} (h : A=B) : CoordinateRecord A X ≃ᵐ CoordinateRecord B X where
  toFun := restrictRecord h.symm.subset
  invFun := restrictRecord h.subset
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_restrictRecord h.symm.subset
  measurable_invFun := measurable_restrictRecord h.subset

/-- Exact typed old head/private child split, induced by the same raw
physical state update used in the actual canonical reference. -/
noncomputable def actualHeadSplit {H B S : Set V} (h : H∩B=S) :
    CoordinateRecord (H∪B) X ≃ᵐ CoordinateRecord H X × CoordinateRecord (B\S) X :=
  splitCoordinateRecord subset_union_left (sdiff_subset.trans subset_union_right)
    (fun d hd => by
      obtain hd | hd := hd
      · exact Or.inl hd
      by_cases he : d∈H
      · exact Or.inl he
      · exact Or.inr ⟨hd,fun hs => he ((h.symm ▸ hs : d∈H∩B).1)⟩)
    (Set.disjoint_left.2 (fun _ hh hb => hb.2 (h ▸ (show _∈H∩B from ⟨hh,hb.1⟩))))

theorem actual_head_attachment_compProd {H B S : Set V} (h : H∩B=S) (hS : S⊆B)
    (μ : Measure (CoordinateRecord B X)) (P : Measure (∀ v,X v)) [SFinite P] :
    let r := restrictRecord (X := X) (h.symm.subset.trans inter_subset_left)
    let κ := stdCondKernel (μ.map (boundaryChildRead hS))
    ((P.bind (actualSeparatorStateStep hS μ)).map (stateRead (H∪B))).map (actualHeadSplit h)=
      (P.map (stateRead H)) ⊗ₘ (κ.comap r (measurable_restrictRecord _)) := by
  let κ := stdCondKernel (μ.map (boundaryChildRead hS))
  let r := restrictRecord (X := X) (h.symm.subset.trans inter_subset_left)
  let K := κ.comap (stateRead S) (stateRead_measurable S)
  let L := κ.comap r (measurable_restrictRecord _)
  have eK : K=L.comap (stateRead H) (stateRead_measurable H) := by ext1 _; rfl
  let e := actualHeadSplit (X := X) h
  have hm : Measurable e := e.measurable
  have mW : Measurable (stateOverwrite (X := X) (B\S)) := stateOverwrite_measurable _
  have mR : Measurable (stateRead (X := X) (H∪B)) := stateRead_measurable _
  have he : e ∘ stateRead (H∪B) ∘ stateOverwrite (B\S) =
      (fun z : (∀ v,X v)×CoordinateRecord (B\S) X => (stateRead H z.1,z.2)) := by
    funext z
    apply Prod.ext
    · funext d
      have hN : d.val∉B\S := fun hh => hh.2 (h ▸ (show d.val∈H∩B from ⟨d.property,hh.1⟩))
      change stateOverwrite (B\S) z d.val=z.1 d.val
      simp [stateOverwrite,hN]
    · funext d
      have hI : d.val∈B\S := d.property
      change stateOverwrite (B\S) z d.val=z.2 d
      simp [stateOverwrite,hI]
  change ((P.bind (actualSeparatorStateStep hS μ)).map (stateRead (H∪B))).map e=
    (P.map (stateRead H)) ⊗ₘ L
  rw [actualSeparatorStateStep_as_joint,Measure.map_map mR mW,Measure.map_map hm (mR.comp mW),he]
  change (P ⊗ₘ K).map (fun z => (stateRead H z.1,z.2))=(P.map (stateRead H)) ⊗ₘ L
  rw [eK]
  exact physical_compProd_push_left P (stateRead H) (stateRead_measurable H) L

#print axioms actual_head_attachment_compProd

end InvariantsUniversality.Transport.JunctionGeometry
public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Classical Function

namespace InvariantsUniversality.Transport.Quotas

variable {Ω : Type*} [MeasurableSpace Ω]

open InvariantsUniversality.Transport.EntropyEnvelope
open InvariantsUniversality.Transport.InvariantEntropy
theorem relativeEntropy_eq_integral_logRN
    (P μ : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hAC : μ ≪ P) (hI : Integrable (fun x => Real.log (μ.rnDeriv P x).toReal) μ) :
    let v := ∫ x, Real.log (μ.rnDeriv P x).toReal ∂μ
    0 ≤ v ∧ probabilityRelativeEntropy μ P=ENNReal.ofReal v := by
  let d := fun x => (μ.rnDeriv P x).toReal
  let F := fun x => d x*Real.log (d x)+1-d x
  have hd : Integrable d P := integrable_actualRN P μ
  have hf : Integrable (fun x => d x*Real.log (d x)) P :=
    (integrable_toReal_rnDeriv_mul_iff hAC).2 hI
  have hJ : Integrable F P := (hf.add (integrable_const _)).sub hd
  have hN : 0 ≤ᵐ[P] F := Eventually.of_forall (fun _ => entropy_log_term_nonneg _ ENNReal.toReal_nonneg)
  have hEq : (∫ x,F x ∂P)=∫ x,Real.log (d x) ∂μ := by
    change (∫ x, ((fun x : Ω => d x*Real.log (d x))+(fun _ : Ω => (1:ℝ))) x-d x ∂P) = _
    rw [integral_sub (hf.add (integrable_const _)) hd]
    change (∫ x,d x*Real.log (d x)+1 ∂P)-(∫ x,d x ∂P)=_
    rw [integral_add hf (integrable_const _),integral_toReal_rnDeriv_mul hAC,
      Measure.integral_toReal_rnDeriv hAC,probReal_univ,integral_const]
    simp
  refine ⟨hEq ▸ integral_nonneg_of_ae hN,?_⟩
  rw [probabilityRelativeEntropy,ite_eq_left hAC]
  change (∫⁻ x,ENNReal.ofReal (F x) ∂P)=_
  rw [← ofReal_integral_eq_lintegral_ofReal hJ hN,hEq]

theorem dominated_integrable_logRN
    (P μ : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (C : ℝ) (hC : 1 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • P) :
    Integrable (fun x => Real.log (μ.rnDeriv P x).toReal) μ := by
  have hAC := Measure.absolutelyContinuous_of_le_smul hμ
  apply (integrable_toReal_rnDeriv_mul_iff hAC).1
  have hD : μ.rnDeriv P ≤ᵐ[P] (fun _ => ENNReal.ofReal C) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ P)
    intro A _ _
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (Measure.le_iff'.mp hμ A)
  have hB : BddAbove ((fun x : ℝ => ‖x*Real.log x‖) '' Icc 0 C) :=
    (isCompact_Icc.image (show Continuous (fun x : ℝ => ‖x*Real.log x‖) by
      have H := (InvariantsUniversality.Transport.InvariantEntropy.entropyConvex_continuous.add
        (continuous_id : Continuous (fun x : ℝ => x))).sub (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
      apply H.norm.congr
      intro x
      change ‖(x*Real.log x+1-x)+x-1‖ = ‖x*Real.log x‖
      congr 1
      ring)).bddAbove
  obtain ⟨M,hM⟩ := hB
  have hD' : Measurable (fun x => (μ.rnDeriv P x).toReal) :=
    (Measure.measurable_rnDeriv μ P).ennreal_toReal
  apply Integrable.of_bound (hD'.mul (Real.measurable_log.comp hD')).aestronglyMeasurable M
  filter_upwards [hD] with x hx
  have hC' : (μ.rnDeriv P x).toReal ≤ C := by
    simpa [ENNReal.toReal_ofReal (zero_le_one.trans hC)] using ENNReal.toReal_mono
      ENNReal.ofReal_ne_top hx
  exact hM ⟨(μ.rnDeriv P x).toReal,⟨ENNReal.toReal_nonneg,hC'⟩,rfl⟩

#print axioms relativeEntropy_eq_integral_logRN
#print axioms dominated_integrable_logRN


private theorem rn_readout_toReal_pos {T : Type*} [MeasurableSpace T]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] (hAC : Q ≪ P)
    (f : Ω→T) (mf : Measurable f) :
    ∀ᵐ z ∂Q, 0 < ((Q.map f).rnDeriv (P.map f) (f z)).toReal := by
  have ha' := hAC.map mf
  have h : ∀ᵐ x ∂Q.map f, 0 < ((Q.map f).rnDeriv (P.map f) x).toReal := by
    filter_upwards [Measure.rnDeriv_pos ha',ha' (Measure.rnDeriv_ne_top (Q.map f) (P.map f))]
      with x h₀ ht
    exact ENNReal.toReal_pos h₀.ne' ht
  exact ae_of_ae_map mf.aemeasurable h

theorem entropy_chain_of_three_RN_readouts
    {A B S : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a : Ω→A) (b : Ω→B) (s : Ω→S) (ma : Measurable a) (mb : Measurable b) (ms : Measurable s)
    (hAC : Q ≪ P)
    (ha : Integrable (fun x => Real.log ((Q.map a).rnDeriv (P.map a) x).toReal) (Q.map a))
    (hb : Integrable (fun x => Real.log ((Q.map b).rnDeriv (P.map b) x).toReal) (Q.map b))
    (hs : Integrable (fun x => Real.log ((Q.map s).rnDeriv (P.map s) x).toReal) (Q.map s))
    (hFactor : ∀ᵐ z ∂Q, Q.rnDeriv P z =
      (Q.map a).rnDeriv (P.map a) (a z) * (Q.map b).rnDeriv (P.map b) (b z) /
          (Q.map s).rnDeriv (P.map s) (s z)) :
    Integrable (fun x => Real.log (Q.rnDeriv P x).toReal) Q ∧
    probabilityRelativeEntropy Q P + probabilityRelativeEntropy (Q.map s) (P.map s) =
      probabilityRelativeEntropy (Q.map a) (P.map a) + probabilityRelativeEntropy (Q.map b) (P.map b) := by
  have hpa : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).2 inferInstance
  have hqa : IsProbabilityMeasure (Q.map a) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).2 inferInstance
  have hpb : IsProbabilityMeasure (P.map b) := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  have hqb : IsProbabilityMeasure (Q.map b) := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  have hps : IsProbabilityMeasure (P.map s) := (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
  have hqs : IsProbabilityMeasure (Q.map s) := (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).2 inferInstance
  let L (z : Ω) := Real.log ((Q.map a).rnDeriv (P.map a) (a z)).toReal
  let R (z : Ω) := Real.log ((Q.map b).rnDeriv (P.map b) (b z)).toReal
  let M (z : Ω) := Real.log ((Q.map s).rnDeriv (P.map s) (s z)).toReal
  have hl : Integrable L Q := ha.comp_measurable ma
  have hr : Integrable R Q := hb.comp_measurable mb
  have hm : Integrable M Q := hs.comp_measurable ms
  have hLog : (fun z => Real.log (Q.rnDeriv P z).toReal)=ᵐ[Q] (L+R)-M := by
    filter_upwards [hFactor,rn_readout_toReal_pos P Q hAC a ma,rn_readout_toReal_pos P Q hAC b mb,
      rn_readout_toReal_pos P Q hAC s ms] with z hz hL hR hM
    change Real.log (Q.rnDeriv P z).toReal=L z+R z-M z
    rw [hz,ENNReal.toReal_div,ENNReal.toReal_mul,Real.log_div (mul_ne_zero hL.ne' hR.ne') hM.ne',
      Real.log_mul hL.ne' hR.ne']
  have hI : Integrable (fun x => Real.log (Q.rnDeriv P x).toReal) Q :=
    ((hl.add hr).sub hm).congr hLog.symm
  refine ⟨hI,?_⟩
  have ha' := relativeEntropy_eq_integral_logRN (P.map a) (Q.map a) (hAC.map ma) ha
  have hb' := relativeEntropy_eq_integral_logRN (P.map b) (Q.map b) (hAC.map mb) hb
  have hs' := relativeEntropy_eq_integral_logRN (P.map s) (Q.map s) (hAC.map ms) hs
  have h' := relativeEntropy_eq_integral_logRN P Q hAC hI
  rw [h'.2,ha'.2,hb'.2,hs'.2,← ENNReal.ofReal_add h'.1 hs'.1,← ENNReal.ofReal_add ha'.1 hb'.1]
  congr 1
  rw [integral_congr_ae hLog]
  change (∫ z,L z+R z-M z ∂Q)+_ = _
  rw [integral_sub (show Integrable (fun z => L z+R z) Q from hl.add hr) hm,
    integral_add hl hr,integral_map ma.aemeasurable ha.aestronglyMeasurable,
    integral_map mb.aemeasurable hb.aestronglyMeasurable,integral_map ms.aemeasurable hs.aestronglyMeasurable]
  change (∫ z,L z ∂Q)+(∫ z,R z ∂Q)-(∫ z,M z ∂Q)+(∫ z,M z ∂Q)=_
  ring

#print axioms entropy_chain_of_three_RN_readouts

end InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.JunctionGeometry

open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.EntropyEnvelope
open InvariantsUniversality.Transport.ConditionalRead
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory ENNReal

variable {S X Y : Type*} [MeasurableSpace S]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Exact separator-corrected relative entropy for the canonical two-
clique Markov gluing, with finite local log-RN integrals. -/
theorem separator_residual_entropy
    (L L' : Measure (S×X)) (R R' : Measure (S×Y))
    [IsProbabilityMeasure L] [IsProbabilityMeasure L'] [IsProbabilityMeasure R] [IsProbabilityMeasure R']
    (hM : L.fst=R.fst) (hM' : L'.fst=R'.fst) (hL : L'≪L) (hR : R'≪R)
    (hIL : Integrable (fun z => Real.log (L'.rnDeriv L z).toReal) L')
    (hIR : Integrable (fun z => Real.log (R'.rnDeriv R z).toReal) R')
    (hIS : Integrable (fun z => Real.log (L'.fst.rnDeriv L.fst z).toReal) L'.fst) :
    let P := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
    let Q := L'.fst ⊗ₘ (stdCondKernel L' ×ₖ stdCondKernel R')
    Q ≪ P ∧ Integrable (fun x => Real.log (Q.rnDeriv P x).toReal) Q ∧
    probabilityRelativeEntropy Q P + probabilityRelativeEntropy L'.fst L.fst =
        probabilityRelativeEntropy L' L + probabilityRelativeEntropy R' R := by
  let P := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
  let Q := L'.fst ⊗ₘ (stdCondKernel L' ×ₖ stdCondKernel R')
  let a (z : S×(X×Y)) : S×X := (z.1,z.2.1)
  let b (z : S×(X×Y)) : S×Y := (z.1,z.2.2)
  let s (z : S×(X×Y)) : S := z.1
  have ma : Measurable a := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have mb : Measurable b := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have ms : Measurable s := measurable_fst
  have hp := separator_two_clique_canonical_glue L R hM
  have hq := separator_two_clique_canonical_glue L' R' hM'
  have hp₁ : P.map a=L := hp.1
  have hp₂ : P.map b=R := hp.2.1
  have hq₁ : Q.map a=L' := hq.1
  have hq₂ : Q.map b=R' := hq.2.1
  have hpₛ : P.map s=L.fst := Measure.fst_compProd _ _
  have hqₛ : Q.map s=L'.fst := Measure.fst_compProd _ _
  have w := separator_residual_withDensity L L' R R' hM hM' hL hR
  have w' : Q=P.withDensity (fun z =>
      L'.rnDeriv L (a z)*R'.rnDeriv R (b z)/L'.fst.rnDeriv L.fst (s z)) := w.2
  have hAC : Q ≪ P := by rw [w']; exact withDensity_absolutelyContinuous _ _
  have hF : ∀ᵐ z ∂Q, Q.rnDeriv P z =
      (Q.map a).rnDeriv (P.map a) (a z) * (Q.map b).rnDeriv (P.map b) (b z) /
        (Q.map s).rnDeriv (P.map s) (s z) := by
    rw [hp₁,hp₂,hpₛ,hq₁,hq₂,hqₛ]
    exact hAC.ae_le (show ∀ᵐ z ∂P, Q.rnDeriv P z =
      L'.rnDeriv L (a z)*R'.rnDeriv R (b z)/L'.fst.rnDeriv L.fst (s z) by
        rw [w']; exact Measure.rnDeriv_withDensity _ w.1)
  refine ⟨hAC,?_⟩
  have h := entropy_chain_of_three_RN_readouts P Q a b s ma mb ms hAC
    (by rwa [hp₁,hq₁]) (by rwa [hp₂,hq₂]) (by rwa [hpₛ,hqₛ]) hF
  rwa [hp₁,hp₂,hpₛ,hq₁,hq₂,hqₛ] at h

#print axioms separator_residual_entropy

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry

open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.EntropyEnvelope
open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory ENNReal

theorem logRN_measurableEmbedding
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (e : A→B) (he : MeasurableEmbedding e)
    (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hAC : Q ≪ P) :
    let L (x : A) := Real.log (Q.rnDeriv P x).toReal
    let M (x : B) := Real.log ((Q.map e).rnDeriv (P.map e) x).toReal
    (Integrable M (Q.map e) ↔ Integrable L Q) ∧
    (Integrable L Q → probabilityRelativeEntropy (Q.map e) (P.map e) = probabilityRelativeEntropy Q P) := by
  let L (x : A) := Real.log (Q.rnDeriv P x).toReal
  let M (x : B) := Real.log ((Q.map e).rnDeriv (P.map e) x).toReal
  have mM : Measurable M :=
    Real.measurable_log.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hRN : (fun x => (Q.map e).rnDeriv (P.map e) (e x)) =ᵐ[Q] Q.rnDeriv P :=
    hAC.ae_le (he.rnDeriv_map Q P)
  have heq : M ∘ e =ᵐ[Q] L := by
    filter_upwards [hRN] with x hx
    exact congrArg (fun n : ℝ≥0∞ => Real.log n.toReal) hx
  have hmap := integrable_map_measure (μ := Q) mM.aestronglyMeasurable he.measurable.aemeasurable
  have hi : Integrable M (Q.map e) ↔ Integrable L Q := ⟨fun h => (hmap.1 h).congr heq,
    fun h => hmap.2 (h.congr heq.symm)⟩
  refine ⟨hi,fun h => ?_⟩
  have : IsProbabilityMeasure (P.map e) := (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (Q.map e) := (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  rw [(relativeEntropy_eq_integral_logRN (P.map e) (Q.map e) (hAC.map he.measurable) (hi.2 h)).2,
    (relativeEntropy_eq_integral_logRN P Q hAC h).2]
  change ENNReal.ofReal (∫ x,M x ∂Q.map e)=ENNReal.ofReal (∫ x,L x ∂Q)
  rw [integral_map he.measurable.aemeasurable mM.aestronglyMeasurable]
  exact congrArg ENNReal.ofReal (integral_congr_ae heq)

variable {S H Y : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Exact chain from the physical history, not from an assumed
history-to-separator factorization. -/
theorem parent_attach_residual_entropy
    (P Q : Measure H) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (sep : H→S) (msep : Measurable sep)
    (R R' : Measure (S×Y)) [IsProbabilityMeasure R] [IsProbabilityMeasure R']
    (hP : P.map sep=R.fst) (hQ : Q.map sep=R'.fst)
    (hH : Q ≪ P) (hR : R' ≪ R)
    (hIH : Integrable (fun x => Real.log (Q.rnDeriv P x).toReal) Q)
    (hIR : Integrable (fun x => Real.log (R'.rnDeriv R x).toReal) R')
    (hIS : Integrable (fun x => Real.log (R'.fst.rnDeriv R.fst x).toReal) R'.fst) :
    let A := P ⊗ₘ (stdCondKernel R).comap sep msep
    let B := Q ⊗ₘ (stdCondKernel R').comap sep msep
    B ≪ A ∧ Integrable (fun x => Real.log (B.rnDeriv A x).toReal) B ∧
    probabilityRelativeEntropy B A + probabilityRelativeEntropy R'.fst R.fst =
      probabilityRelativeEntropy Q P + probabilityRelativeEntropy R' R := by
  let e (x : H) : S×H := (sep x,x)
  let L := observationLaw P sep
  let L' := observationLaw Q sep
  have me : Measurable e := msep.prodMk measurable_id
  have ee : MeasurableEmbedding e := me.measurableEmbedding (fun _ _ h => congrArg Prod.snd h)
  have hL : L.fst=R.fst := (observationLaw_fst P msep).trans hP
  have hL' : L'.fst=R'.fst := (observationLaw_fst Q msep).trans hQ
  have hAC : L' ≪ L := hH.map me
  have : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure L' := (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 inferInstance
  let P' := L.fst ⊗ₘ (stdCondKernel L ×ₖ stdCondKernel R)
  let Q' := L'.fst ⊗ₘ (stdCondKernel L' ×ₖ stdCondKernel R')
  have hp : Integrable (fun x => Real.log (L'.rnDeriv L x).toReal) L' :=
    (logRN_measurableEmbedding e ee P Q hH).1.2 hIH
  have hj := separator_residual_entropy L L' R R' hL hL' hAC hR hp hIR (by rwa [hL,hL'])
  have hjAC : Q' ≪ P' := hj.1
  let A := P ⊗ₘ (stdCondKernel R).comap sep msep
  let B := Q ⊗ₘ (stdCondKernel R').comap sep msep
  have hpA : P'.map Prod.snd=A := parent_attach_physical_join P sep msep R hP
  have hqB : Q'.map Prod.snd=B := parent_attach_physical_join Q sep msep R' hQ
  have hAB : B ≪ A := by rw [←hpA,←hqB]; exact hjAC.map measurable_snd
  let f (z : H×Y) : S×(H×Y) := (sep z.1,z)
  have mf : Measurable f := (msep.comp measurable_fst).prodMk measurable_id
  have ef : MeasurableEmbedding f := mf.measurableEmbedding (fun _ _ h => congrArg Prod.snd h)
  have ha : ∀ᵐ z ∂P', z.1=sep z.2.1 := physical_join_separator_graph P sep msep R hP
  have hb : ∀ᵐ z ∂Q', z.1=sep z.2.1 := physical_join_separator_graph Q sep msep R' hQ
  have ha' : A.map f=P' := by
    rw [← hpA,Measure.map_map mf measurable_snd]
    have hh : f ∘ (Prod.snd : S×(H×Y) → H×Y) =ᵐ[P'] id := by
      filter_upwards [ha] with z hz
      exact Prod.ext hz.symm rfl
    rw [Measure.map_congr hh,Measure.map_id]
  have hb' : B.map f=Q' := by
    rw [← hqB,Measure.map_map mf measurable_snd]
    have hh : f ∘ (Prod.snd : S×(H×Y) → H×Y) =ᵐ[Q'] id := by
      filter_upwards [hb] with z hz
      exact Prod.ext hz.symm rfl
    rw [Measure.map_congr hh,Measure.map_id]
  have hEmb := logRN_measurableEmbedding f ef A B hAB
  rw [ha',hb'] at hEmb
  have hIB := hEmb.1.1 hj.2.1
  refine ⟨hAB,hIB,?_⟩
  rw [← hEmb.2 hIB,← (logRN_measurableEmbedding e ee P Q hH).2 hIH,
    ← hL,← hL']
  exact hj.2.2

#print axioms logRN_measurableEmbedding
#print axioms parent_attach_residual_entropy

section ParentFirstEntropyIteration

variable {H Y S : ℕ → Type*}
  [∀ n, MeasurableSpace (H n)] [∀ n, StandardBorelSpace (H n)] [∀ n, Nonempty (H n)]
  [∀ n, MeasurableSpace (Y n)] [∀ n, StandardBorelSpace (Y n)] [∀ n, Nonempty (Y n)]
  [∀ n, MeasurableSpace (S n)] [∀ n, StandardBorelSpace (S n)]

/-- On an actual typed parent-first history, the residual KL has an
exact edge subtraction and the printed number-of-cliques upper bound. -/
theorem parent_first_residual_entropy
    (P Q : ∀ n, Measure (H n))
    (L R : ∀ n, Measure (S n × Y n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    [∀ n, IsProbabilityMeasure (L n)] [∀ n, IsProbabilityMeasure (R n)]
    (e : ∀ n, H (n+1) ≃ᵐ H n × Y n)
    (sep : ∀ n, H n → S n) (msep : ∀ n, Measurable (sep n))
    (hp : ∀ n, (P n).map (sep n)=(L n).fst)
    (hq : ∀ n, (Q n).map (sep n)=(R n).fst)
    (wp : ∀ n, (P (n+1)).map (e n)=(P n) ⊗ₘ (stdCondKernel (L n)).comap (sep n) (msep n))
    (wq : ∀ n, (Q (n+1)).map (e n)=(Q n) ⊗ₘ (stdCondKernel (R n)).comap (sep n) (msep n))
    (C : ℝ) (hC : 1≤C) (h₀ : Q 0 ≤ ENNReal.ofReal C • P 0)
    (hR : ∀ n, R n ≤ ENNReal.ofReal C • L n) :
    ∀ n, Q n ≪ P n ∧ Integrable (fun x => Real.log ((Q n).rnDeriv (P n) x).toReal) (Q n) ∧
      (probabilityRelativeEntropy (Q n) (P n) +
        ∑ i ∈ Finset.range n, probabilityRelativeEntropy (R i).fst (L i).fst =
        probabilityRelativeEntropy (Q 0) (P 0) +
        ∑ i ∈ Finset.range n, probabilityRelativeEntropy (R i) (L i)) ∧
      probabilityRelativeEntropy (Q n) (P n) ≤ ENNReal.ofReal ((n+1 : ℝ)*Real.log C) := by
  have hlog : 0≤Real.log C := Real.log_nonneg hC
  intro n
  induction n with
  | zero =>
    refine ⟨Measure.absolutelyContinuous_of_le_smul h₀,dominated_integrable_logRN _ _ C hC h₀,
      by simp,?_⟩
    simpa using probabilityRelativeEntropy_le_log_of_dominated (P 0) (Q 0) C hC h₀
  | succ n IH =>
    have hRs : (R n).fst ≤ ENNReal.ofReal C • (L n).fst := by
      exact (Measure.map_mono (hR n) measurable_fst).trans_eq (Measure.map_smul _ measurable_fst.aemeasurable)
    have Hstep := parent_attach_residual_entropy (P n) (Q n) (sep n) (msep n) (L n) (R n)
      (hp n) (hq n) IH.1 (Measure.absolutelyContinuous_of_le_smul (hR n)) IH.2.1
      (dominated_integrable_logRN _ _ C hC (hR n)) (dominated_integrable_logRN _ _ C hC hRs)
    have Hmap : (Q (n+1)).map (e n) ≪ (P (n+1)).map (e n) := by
      rw [wp,wq]; exact Hstep.1
    have Hac : Q (n+1) ≪ P (n+1) := by
      have hh := Hmap.map (e n).symm.measurable
      simpa only [MeasurableEquiv.map_symm_map] using hh
    have hE := logRN_measurableEmbedding (e n) (e n).measurableEmbedding (P (n+1)) (Q (n+1)) Hac
    rw [wp,wq] at hE
    have hI := hE.1.1 Hstep.2.1
    have Hent := Hstep.2.2
    rw [hE.2 hI] at Hent
    refine ⟨Hac,hI,?_,?_⟩
    · rw [Finset.sum_range_succ,Finset.sum_range_succ,← add_assoc,
        add_right_comm (probabilityRelativeEntropy (Q (n+1)) (P (n+1))),Hent,
        add_right_comm (probabilityRelativeEntropy (Q n) (P n)),IH.2.2.1,add_assoc]
    · calc
        _ ≤ probabilityRelativeEntropy (Q (n+1)) (P (n+1)) +
              probabilityRelativeEntropy (R n).fst (L n).fst := le_self_add
        _ = probabilityRelativeEntropy (Q n) (P n) + probabilityRelativeEntropy (R n) (L n) := Hent
        _ ≤ ENNReal.ofReal ((n+1 : ℝ)*Real.log C) + ENNReal.ofReal (Real.log C) :=
          add_le_add IH.2.2.2 (probabilityRelativeEntropy_le_log_of_dominated (L n) (R n) C hC (hR n))
        _ = _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hlog) hlog]
          congr 1
          push_cast
          ring

#print axioms parent_first_residual_entropy

end ParentFirstEntropyIteration

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory Quotas
open InvariantsUniversality.Transport.InvariantEntropy
open InvariantsUniversality.Transport.EntropyEnvelope
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

omit [Fintype I] in
theorem prefixHeadLaw_isProbability
    (C : I→Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsProbabilityMeasure (μ i)]
    (default : ∀ v,X v) (r : I) (pre : List (I×I)) :
    IsProbabilityMeasure ((rootedProgramPrefixLaw C μ default r pre).map
      (stateRead (stateHeadCoordinates C r pre))) := by
  refine ⟨?_⟩
  rw [Measure.map_apply (stateRead_measurable _) MeasurableSet.univ,preimage_univ,
    rootedProgramPrefixLaw_mass,measure_univ]

/-- The canonically filled normalized residual has the exact entropy
chain addition at each actual parent-first edge, and the finite
\(N\log(1/r)\) bound. No new reference law or equilibrium is substituted. -/
theorem actual_canonical_finite_residual_KL
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ ν : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    (hν : ∀ i j, G.Adj i j →
      (ν i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (ν j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    (default : ∀ v,X v) (r : I) (K : ℝ) (hK : 1≤K)
    (hDom : ∀ i, ν i≤ENNReal.ofReal K • μ i) :
    let P := rootedJunctionPhysicalLaw G C μ default r
    let Q := rootedJunctionPhysicalLaw G C ν default r
    Q≪P ∧ Integrable (fun x => Real.log (Q.rnDeriv P x).toReal) Q ∧
      probabilityRelativeEntropy Q P≤ENNReal.ofReal ((Fintype.card I : ℝ)*Real.log K) := by
  let P (pre : List (I×I)) := rootedProgramPrefixLaw C μ default r pre
  let Q (pre : List (I×I)) := rootedProgramPrefixLaw C ν default r pre
  let H (pre : List (I×I)) := stateHeadCoordinates C r pre
  let Pm (pre : List (I×I)) := (P pre).map (stateRead (H pre))
  let Qm (pre : List (I×I)) := (Q pre).map (stateRead (H pre))
  have hp (pre : List (I×I)) : IsProbabilityMeasure (P pre) :=
    ⟨(rootedProgramPrefixLaw_mass C μ default r pre).trans measure_univ⟩
  have hq (pre : List (I×I)) : IsProbabilityMeasure (Q pre) :=
    ⟨(rootedProgramPrefixLaw_mass C ν default r pre).trans measure_univ⟩
  let _ : ∀ pre, IsProbabilityMeasure (Pm pre) := fun pre => prefixHeadLaw_isProbability C μ default r pre
  let _ : ∀ pre, IsProbabilityMeasure (Qm pre) := fun pre => prefixHeadLaw_isProbability C ν default r pre
  have hlog : 0≤Real.log K := Real.log_nonneg hK
  have hB : ∀ pre post : List (I×I), rootEdgeList G r=pre++post →
      Qm pre≪Pm pre ∧ Integrable (fun x => Real.log ((Qm pre).rnDeriv (Pm pre) x).toReal) (Qm pre) ∧
      probabilityRelativeEntropy (Qm pre) (Pm pre)≤ENNReal.ofReal ((pre.length+1 : ℝ)*Real.log K) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro post _
      have ez : H []=C r := stateHeadCoordinates_nil C r
      have eqP : Pm []=(μ r).map (restrictRecord (X := X) ez.subset) := by
        have e : stateRead (X := X) (H []) = restrictRecord ez.subset ∘ stateRead (C r) := rfl
        change (P []).map (stateRead (H []))=_
        rw [e,← Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _)]
        have h := actualRootState_root_law default (μ r)
        exact congrArg (fun z : Measure (CoordinateRecord (C r) X) => z.map (restrictRecord ez.subset)) h
      have eqQ : Qm []=(ν r).map (restrictRecord (X := X) ez.subset) := by
        have e : stateRead (X := X) (H []) = restrictRecord ez.subset ∘ stateRead (C r) := rfl
        change (Q []).map (stateRead (H []))=_
        rw [e,← Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _)]
        have h := actualRootState_root_law default (ν r)
        exact congrArg (fun z : Measure (CoordinateRecord (C r) X) => z.map (restrictRecord ez.subset)) h
      have hd : Qm []≤ENNReal.ofReal K • Pm [] := by
        rw [eqP,eqQ,← Measure.map_smul _ (measurable_restrictRecord _).aemeasurable]
        exact Measure.map_mono (hDom r) (measurable_restrictRecord _)
      refine ⟨Measure.absolutelyContinuous_of_le_smul hd,
        dominated_integrable_logRN _ _ K hK hd,?_⟩
      simpa using Quotas.probabilityRelativeEntropy_le_log_of_dominated _ _ K hK hd
    | append_singleton pre e ih =>
      intro post he
      have hf : rootEdgeList G r=pre++e::post := by simpa only [List.append_assoc,List.singleton_append] using he
      have hAdj : G.Adj e.1 e.2 := (mem_rootEdgeList.1 (by rw [hf]; exact List.mem_append_right _ (List.mem_cons_self ..))).1
      obtain ⟨hPar,ho⟩ := rootEdgeList_parent_first_overlap hG C hRI hf
      obtain ⟨hAC,hInt,hBound⟩ := ih _ hf
      let S := C e.1∩C e.2
      let B := C e.2
      let hS : S⊆B := inter_subset_right
      let A := H pre
      have hh : A∩B=S := ho
      let t := restrictRecord (X := X) (hh.symm.subset.trans inter_subset_left)
      have mt : Measurable t := measurable_restrictRecord _
      let L := (μ e.2).map (boundaryChildRead hS)
      let R := (ν e.2).map (boundaryChildRead hS)
      let _ : IsProbabilityMeasure L := ⟨by
        change ((μ e.2).map (boundaryChildRead hS)) univ=1
        rw [Measure.map_apply (measurable_boundaryChildRead hS) MeasurableSet.univ,preimage_univ,measure_univ]⟩
      let _ : IsProbabilityMeasure R := ⟨by
        change ((ν e.2).map (boundaryChildRead hS)) univ=1
        rw [Measure.map_apply (measurable_boundaryChildRead hS) MeasurableSet.univ,preimage_univ,measure_univ]⟩
      have hD : R≤ENNReal.ofReal K • L := by
        change (ν e.2).map (boundaryChildRead hS)≤ENNReal.ofReal K • (μ e.2).map (boundaryChildRead hS)
        rw [← Measure.map_smul _ (measurable_boundaryChildRead hS).aemeasurable]
        exact Measure.map_mono (hDom _) (measurable_boundaryChildRead hS)
      have hS₀ : (Pm pre).map t=L.fst := by
        have hp' := rootedProgramPrefixLaw_keeps_cliques hG C hRI μ default hμ r pre (e::post) hf e.1 hPar
        change (P pre).map (stateRead (C e.1))=μ e.1 at hp'
        change ((P pre).map (stateRead A)).map t=L.fst
        rw [Measure.map_map mt (stateRead_measurable A)]
        have hT : t ∘ stateRead A=restrictRecord (X := X) (inter_subset_left : S⊆C e.1) ∘
            stateRead (C e.1) := rfl
        rw [hT,← Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _),
          hp',hμ e.1 e.2 hAdj]
        change (μ e.2).map (restrictRecord hS)=((μ e.2).map (boundaryChildRead hS)).map Prod.fst
        rw [Measure.map_map measurable_fst (measurable_boundaryChildRead hS)]
        rfl
      have hR₀ : (Qm pre).map t=R.fst := by
        have hp' := rootedProgramPrefixLaw_keeps_cliques hG C hRI ν default hν r pre (e::post) hf e.1 hPar
        change (Q pre).map (stateRead (C e.1))=ν e.1 at hp'
        change ((Q pre).map (stateRead A)).map t=R.fst
        rw [Measure.map_map mt (stateRead_measurable A)]
        have hT : t ∘ stateRead A=restrictRecord (X := X) (inter_subset_left : S⊆C e.1) ∘
            stateRead (C e.1) := rfl
        rw [hT,← Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _),
          hp',hν e.1 e.2 hAdj]
        change (ν e.2).map (restrictRecord hS)=((ν e.2).map (boundaryChildRead hS)).map Prod.fst
        rw [Measure.map_map measurable_fst (measurable_boundaryChildRead hS)]
        rfl
      have hDr : R.fst≤ENNReal.ofReal K • L.fst :=
        (Measure.map_mono hD measurable_fst).trans_eq (Measure.map_smul _ measurable_fst.aemeasurable)
      have step := parent_attach_residual_entropy (Pm pre) (Qm pre) t mt L R hS₀ hR₀ hAC
        (Measure.absolutelyContinuous_of_le_smul hD) hInt (dominated_integrable_logRN _ _ K hK hD)
        (dominated_integrable_logRN _ _ K hK hDr)
      let l := pre++[e]
      have eqH : H l=A∪B := stateHeadCoordinates_snoc C r pre e
      let φ : CoordinateRecord (H l) X ≃ᵐ CoordinateRecord A X × CoordinateRecord (B\S) X :=
        (restrictRecordEquiv (X := X) eqH).trans (actualHeadSplit hh)
      have hφP : (Pm l).map φ=(Pm pre) ⊗ₘ (stdCondKernel L).comap t mt := by
        change ((P l).map (stateRead (H l))).map φ=_
        rw [show P l=(P pre).bind (actualSeparatorStateStep hS (μ e.2)) from
          rootedProgramPrefixLaw_snoc C μ default r pre e,
          Measure.map_map φ.measurable (stateRead_measurable _)]
        have hComp : φ ∘ stateRead (X := X) (H l)=actualHeadSplit hh ∘ stateRead (A∪B) := by
          funext z
          change actualHeadSplit hh (restrictRecord eqH.symm.subset (stateRead (H l) z)) = _
          rfl
        rw [hComp,← Measure.map_map (actualHeadSplit hh).measurable (stateRead_measurable _)]
        exact actual_head_attachment_compProd hh hS (μ e.2) (P pre)
      have hφQ : (Qm l).map φ=(Qm pre) ⊗ₘ (stdCondKernel R).comap t mt := by
        change ((Q l).map (stateRead (H l))).map φ=_
        rw [show Q l=(Q pre).bind (actualSeparatorStateStep hS (ν e.2)) from
          rootedProgramPrefixLaw_snoc C ν default r pre e,
          Measure.map_map φ.measurable (stateRead_measurable _)]
        have hComp : φ ∘ stateRead (X := X) (H l)=actualHeadSplit hh ∘ stateRead (A∪B) := by
          funext z
          change actualHeadSplit hh (restrictRecord eqH.symm.subset (stateRead (H l) z)) = _
          rfl
        rw [hComp,← Measure.map_map (actualHeadSplit hh).measurable (stateRead_measurable _)]
        exact actual_head_attachment_compProd hh hS (ν e.2) (Q pre)
      have mac : (Qm l).map φ≪(Pm l).map φ := by rw [hφP,hφQ]; exact step.1
      have ac : Qm l≪Pm l := by
        have H := mac.map φ.symm.measurable
        simpa only [MeasurableEquiv.map_symm_map] using H
      have hent := logRN_measurableEmbedding φ φ.measurableEmbedding (Pm l) (Qm l) ac
      rw [hφP,hφQ] at hent
      have hi := hent.1.1 step.2.1
      have hEq := step.2.2
      rw [hent.2 hi] at hEq
      refine ⟨ac,hi,?_⟩
      calc
        _≤probabilityRelativeEntropy (Qm l) (Pm l)+probabilityRelativeEntropy R.fst L.fst := le_self_add
        _=probabilityRelativeEntropy (Qm pre) (Pm pre)+probabilityRelativeEntropy R L := hEq
        _≤ENNReal.ofReal ((pre.length+1 : ℝ)*Real.log K)+ENNReal.ofReal (Real.log K) :=
          add_le_add hBound (Quotas.probabilityRelativeEntropy_le_log_of_dominated L R K hK hD)
        _=_ := by
          rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hlog) hlog]
          congr 1
          simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
          ring
  let f := rootEdgeList G r
  have hE : H f=univ := by
    change stateHeadCoordinates C r (rootEdgeList G r)=univ
    unfold stateHeadCoordinates
    rw [rootEdgeList_all_cliques_visited hG]
    exact eq_univ_iff_forall.2 (fun d => by obtain ⟨i,hi⟩ := cov d; exact mem_coordinatesOfCliques.2 ⟨i,mem_univ _,hi⟩)
  let e := (fullCoordinateRecord (X := X) (fun d => hE.symm ▸ (mem_univ d))).symm
  have eP : Pm f=(P f).map e := rfl
  have eQ : Qm f=(Q f).map e := rfl
  obtain ⟨hAC,hI,hU⟩ := hB f [] (List.append_nil _).symm
  rw [eP,eQ] at hAC hI hU
  have ac : Q f≪P f := by
    simpa only [MeasurableEquiv.map_symm_map] using hAC.map e.symm.measurable
  have hMap := logRN_measurableEmbedding e e.measurableEmbedding (P f) (Q f) ac
  have hIn := hMap.1.1 hI
  rw [hMap.2 hIn] at hU
  refine ⟨ac,hIn,hU.trans_eq ?_⟩
  rw [show f.length=Fintype.card I-1 from rootEdgeList_length hG r]
  have hp0 : 0<Fintype.card I := Fintype.card_pos_iff.2 ⟨r⟩
  have hN : (Fintype.card I-1)+1=Fintype.card I := Nat.sub_add_cancel hp0
  have hC := congrArg (fun n : ℕ => (n : ℝ)) hN
  push_cast at hC
  rw [hC]

#print axioms actual_canonical_finite_residual_KL

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.EntropyEnvelope
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

noncomputable def normalizeJunctionPart {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (h : μ univ≠0) : ProbabilityMeasure Ω :=
  ⟨(μ univ)⁻¹ • μ,⟨by
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩

theorem normalizeJunctionPart_rescale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (h : μ univ≠0) :
    μ univ • (normalizeJunctionPart μ h : Measure Ω)=μ := by
  change μ univ • ((μ univ)⁻¹ • μ)=μ
  rw [smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

omit [Fintype I] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem actualJunctionFamily_fixedBudget_eq
    (C : I→Set V) (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X)) :
    actualJunctionFamily C μ=
      Quotas.FixedBudgets (staticCliqueRead C)
        (fun i => (μ i : Measure (CoordinateRecord (C i) X))) := by
  ext π
  exact ⟨fun h i => congrArg (fun ρ : ProbabilityMeasure (CoordinateRecord (C i) X) =>
    (ρ : Measure (CoordinateRecord (C i) X))) (h i),fun h i => Subtype.ext (h i)⟩

/-- Retain a physical part and fill precisely its complement's local
budgets by the canonical finite residual. The same normalized
reference law governs every retained region. -/
theorem actual_canonical_complement_fill
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hμ : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))))
    (default : ∀ v,X v) (r₀ : I)
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ)
    (D : Set (∀ v,X v)) (hD : MeasurableSet D) :
    let P := actualCanonicalJunctionProbability G C μ default r₀
    let r := (π : Measure (∀ v,X v)) Dᶜ
    ∃ Q ν : ProbabilityMeasure (∀ v,X v), ν∈actualJunctionFamily C μ ∧ Q.toMeasure≪P.toMeasure ∧
      ν.toMeasure=(π : Measure (∀ v,X v)).restrict D+r • Q.toMeasure ∧
      Quotas.FragmentRepair r π ν ∧
      (r≠0 → probabilityRelativeEntropy Q.toMeasure P.toMeasure ≤
        ENNReal.ofReal ((Fintype.card I : ℝ)*Real.log (1/r.toReal))) := by
  let T := actualJunctionFamily C μ
  let P := actualCanonicalJunctionProbability G C μ default r₀
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let η := (π : Measure (∀ v,X v)).restrict Dᶜ
  let L := (π : Measure (∀ v,X v)).restrict D
  let r := (π : Measure (∀ v,X v)) Dᶜ
  have hr : η univ=r := Measure.restrict_apply_univ _
  have hr1 : r≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hFin : r≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have hπR : L+η=(π : Measure (∀ v,X v)) := Measure.restrict_add_restrict_compl hD
  have hP : P∈T := fun i => Subtype.ext
    (rootedJunctionPhysicalLaw_clique_marginals hG C hRI m default hμ r₀ i)
  by_cases h0 : r=0
  · have hη : η=0 := Measure.measure_univ_eq_zero.mp (hr.trans h0)
    have hL : L=(π : Measure (∀ v,X v)) := by simpa [hη] using hπR
    refine ⟨P,π,hπ,Measure.AbsolutelyContinuous.rfl,?_,?_,fun hn => (hn h0).elim⟩
    · change (π : Measure (∀ v,X v))=L+r • P.toMeasure
      rw [hL,h0,zero_smul,add_zero]
    · exact ⟨(π : Measure (∀ v,X v)),0,0,by simp,by simp,by simp,by simp⟩
  have hRpos : 0<r.toReal := ENNReal.toReal_pos h0 hFin
  let α (i : I) := η.map (staticCliqueRead C i)
  have hα (i : I) : α i≤m i := by
    have z := congrArg (fun p : ProbabilityMeasure (CoordinateRecord (C i) X) =>
      (p : Measure (CoordinateRecord (C i) X))) (hπ i)
    change (π : Measure (∀ v,X v)).map (staticCliqueRead C i)=m i at z
    rw [← z]
    exact Measure.map_mono Measure.restrict_le_self (measurable_staticCliqueRead C i)
  have hMass (i : I) : (α i) univ=r := by
    change (η.map (staticCliqueRead C i)) univ=r
    rw [Measure.map_apply (measurable_staticCliqueRead C i) MeasurableSet.univ,preimage_univ,hr]
  let w (i : I) : ProbabilityMeasure (CoordinateRecord (C i) X) :=
    normalizeJunctionPart (α i) ((hMass i).trans_ne h0)
  let n (i : I) : Measure (CoordinateRecord (C i) X) := w i
  let _ : ∀ i, IsProbabilityMeasure (n i) := fun i => (w i).prop
  have hn (i : I) : n i=r⁻¹ • α i := by
    change ((α i) univ)⁻¹ • α i=r⁻¹ • α i
    rw [hMass i]
  have hs : ∀ i j, G.Adj i j →
      (n i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (n j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)) := by
    intro i j _
    rw [hn i,hn j,Measure.map_smul _ (measurable_restrictRecord _).aemeasurable,
      Measure.map_smul _ (measurable_restrictRecord _).aemeasurable]
    change r⁻¹ • ((η.map (staticCliqueRead C i)).map (restrictRecord _)) =
      r⁻¹ • ((η.map (staticCliqueRead C j)).map (restrictRecord _))
    rw [Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead _ _),
      Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead _ _)]
    rfl
  have hK : 1≤1/r.toReal := (le_div_iff₀ hRpos).2 (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr1)
  have hK_eq : ENNReal.ofReal (1/r.toReal)=r⁻¹ := by
    rw [one_div,← ENNReal.toReal_inv,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 h0)]
  have hDom (i : I) : n i≤ENNReal.ofReal (1/r.toReal) • m i := by
    rw [hn,hK_eq]
    exact smul_mono_right r⁻¹ (hα i)
  let Q := actualCanonicalJunctionProbability G C w default r₀
  have hh := actual_canonical_finite_residual_KL hG C hRI cov m n hμ hs default r₀ (1/r.toReal) hK hDom
  have hQ (i : I) : Q.toMeasure.map (staticCliqueRead C i)=n i :=
    rootedJunctionPhysicalLaw_clique_marginals hG C hRI n default hs r₀ i
  have hFill (i : I) : (r • Q.toMeasure).map (staticCliqueRead C i)=α i := by
    rw [Measure.map_smul _ (measurable_staticCliqueRead C i).aemeasurable,hQ,hn,
      smul_smul,ENNReal.mul_inv_cancel h0 hFin,one_smul]
  let ν : ProbabilityMeasure (∀ v,X v) := ⟨L+r • Q.toMeasure,⟨by
    have eq := congrArg (fun P : Measure (∀ v,X v) => P univ) hπR
    rw [Measure.add_apply,hr] at eq
    rw [Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      show Q.toMeasure univ=1 from measure_univ,mul_one,eq]
    exact measure_univ⟩⟩
  refine ⟨Q,ν,?_,hh.1,rfl,⟨L,η,r • Q.toMeasure,hπR.symm,rfl,hr.le,?_⟩,fun _ => hh.2.2⟩
  · intro i
    apply Subtype.ext
    change (L+r • Q.toMeasure).map (staticCliqueRead C i)=m i
    rw [Measure.map_add _ _ (measurable_staticCliqueRead C i),hFill]
    change L.map (staticCliqueRead C i)+η.map (staticCliqueRead C i)=m i
    rw [← Measure.map_add _ _ (measurable_staticCliqueRead C i),hπR]
    exact congrArg (fun p : ProbabilityMeasure (CoordinateRecord (C i) X) =>
      (p : Measure (CoordinateRecord (C i) X))) (hπ i)
  · rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]

#print axioms actual_canonical_complement_fill

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.EntropyEnvelope
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

theorem actual_finite_junction_entropy_fragment
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hμ : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))))
    (default : ∀ v,X v) (r₀ : I)
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ)
    (D : Set (∀ v,X v)) (hD : MeasurableSet D) (K : ℝ) (hK : 1≤K)
    (hRet : (π : Measure (∀ v,X v)).restrict D≤ENNReal.ofReal K •
      (actualCanonicalJunctionProbability G C μ default r₀).toMeasure) :
    let P := actualCanonicalJunctionProbability G C μ default r₀
    ∃ ν∈actualJunctionFamily C μ,
      Quotas.FragmentRepair ((π : Measure (∀ v,X v)) Dᶜ) π ν ∧
      probabilityRelativeEntropy ν.toMeasure P.toMeasure ≤
        ENNReal.ofReal (Real.log K+((Fintype.card I : ℝ)+1)/Real.exp 1) := by
  let P := actualCanonicalJunctionProbability G C μ default r₀
  obtain ⟨Q,ν,hν,hAC,hνeq,hFrag,hFill⟩ :=
    actual_canonical_complement_fill hG C hRI cov μ hμ default r₀ π hπ D hD
  let R := (π : Measure (∀ v,X v)).restrict D
  let s := (π : Measure (∀ v,X v)) D
  let r := (π : Measure (∀ v,X v)) Dᶜ
  have hS : R univ=s := Measure.restrict_apply_univ _
  have hs : s≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hr : r≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hs' : s≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
  have hr' : r≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
  have hsum : s.toReal+r.toReal=1 := by
    rw [← ENNReal.toReal_add hs' hr',
      show s+r=1 from (measure_add_measure_compl hD).trans measure_univ,ENNReal.toReal_one]
  have hF (h : 0<r.toReal) : probabilityRelativeEntropy Q.toMeasure P.toMeasure ≤
      ENNReal.ofReal ((Fintype.card I : ℝ)*Real.log (1/r.toReal)) :=
    hFill (by change r≠0; intro hz; exact h.ne' (by rw [hz,ENNReal.toReal_zero]))
  refine ⟨ν,hν,hFrag,?_⟩
  by_cases hz : s=0
  · have hR : R=0 := Measure.measure_univ_eq_zero.mp (hS.trans hz)
    have hEq : ν.toMeasure=ENNReal.ofReal s.toReal • P.toMeasure+
        ENNReal.ofReal r.toReal • Q.toMeasure := by
      rw [ENNReal.ofReal_toReal hs',ENNReal.ofReal_toReal hr',hz,zero_smul,zero_add,hνeq]
      change R+r • Q.toMeasure=r • Q.toMeasure
      rw [hR,zero_add]
    rw [hEq]
    exact Quotas.finite_entropy_fill_bound P.toMeasure P.toMeasure Q.toMeasure s.toReal r.toReal
      K (Fintype.card I : ℝ) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum hK (by positivity)
      Measure.AbsolutelyContinuous.rfl hAC (fun h => (h.ne' (by rw [hz,ENNReal.toReal_zero])).elim) hF
  · let U := normalizeJunctionPart R (hS.trans_ne hz)
    have hU : U.toMeasure=s⁻¹ • R := by
      change (R univ)⁻¹ • R=s⁻¹ • R
      rw [hS]
    have hUC : U.toMeasure≪P.toMeasure := by
      rw [hU]
      exact (Measure.absolutelyContinuous_of_le_smul hRet).smul_left _
    have hRet' (h : 0<s.toReal) :
        U.toMeasure≤ENNReal.ofReal (K/s.toReal) • P.toMeasure := by
      rw [hU,div_eq_mul_inv,ENNReal.ofReal_mul (by linarith : 0≤K),
        ← ENNReal.toReal_inv,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hz),mul_comm,← smul_smul]
      exact smul_mono_right s⁻¹ hRet
    have hEq : ν.toMeasure=ENNReal.ofReal s.toReal • U.toMeasure+
        ENNReal.ofReal r.toReal • Q.toMeasure := by
      rw [ENNReal.ofReal_toReal hs',ENNReal.ofReal_toReal hr',hU,smul_smul,
        ENNReal.mul_inv_cancel hz hs',one_smul]
      exact hνeq
    rw [hEq]
    exact Quotas.finite_entropy_fill_bound P.toMeasure U.toMeasure Q.toMeasure s.toReal r.toReal
      K (Fintype.card I : ℝ) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum hK (by positivity)
      hUC hAC hRet' hF

#print axioms actual_finite_junction_entropy_fragment

end InvariantsUniversality.Transport.JunctionGeometry

namespace InvariantsUniversality.Transport.Quotas
open MeasureTheory Set Filter
open InvariantsUniversality.Transport.EntropyEnvelope
open scoped ENNReal Topology Classical
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The quantitative fixed-controller estimate yields the actual
right-limit, with no illicit interchange of limit and reference infimum. -/
theorem zero_temperature_tendsto_of_uniform_finite_slack
    (F J : ℝ≥0∞→ℝ≥0∞) (b : ℝ≥0∞)
    (hl : ∀ ε : ℝ≥0∞, 0<ε → b≤J ε ∧ J ε≤F ε)
    (hu : ∀ a : ℝ≥0∞, 0<a → ∃ L : ℝ≥0∞, L≠∞ ∧
      ∀ ε : ℝ≥0∞, 0<ε → F ε≤b+a+ε*L) :
    Tendsto F (𝓝[>] (0 : ℝ≥0∞)) (𝓝 b) ∧ Tendsto J (𝓝[>] (0 : ℝ≥0∞)) (𝓝 b) := by
  let ℓ := 𝓝[>] (0 : ℝ≥0∞)
  have hp : ∀ᶠ ε in ℓ, 0<ε := self_mem_nhdsWithin
  have hHigh : ∀ k, b<k → ∀ᶠ ε in ℓ, F ε<k := by
    intro k hk
    obtain ⟨u,hbu,huk⟩ := exists_between hk
    let a := u-b
    have ha : 0<a := tsub_pos_of_lt hbu
    obtain ⟨L,hL,h⟩ := hu a ha
    have h₀ : Tendsto (fun ε : ℝ≥0∞ => b+a+ε*L) ℓ (𝓝 u) := by
      have hc : Continuous (fun ε : ℝ≥0∞ => b+a+ε*L) :=
        (continuous_const : Continuous (fun _ : ℝ≥0∞ => b+a)).add (ENNReal.continuous_mul_const hL)
      have h' := hc.continuousAt (x := (0 : ℝ≥0∞))
      change Tendsto (fun ε : ℝ≥0∞ => b+a+ε*L) (𝓝 0) (𝓝 (b+a+0*L)) at h'
      have e : b+a=u := by rw [add_comm,tsub_add_cancel_of_le hbu.le]
      rw [show b+a+0*L=u by rw [zero_mul,add_zero,e]] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have hv := (tendsto_order.1 h₀).2 k huk
    filter_upwards [hp,hv] with ε he hk
    exact (h ε he).trans_lt hk
  refine ⟨tendsto_order.2 ⟨?_,hHigh⟩,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro k hk
    exact hp.mono (fun ε he => hk.trans_le ((hl ε he).1.trans (hl ε he).2))
  · intro k hk
    exact hp.mono (fun ε he => hk.trans_le (hl ε he).1)
  · intro k hk
    filter_upwards [hp,hHigh k hk] with ε he h'
    exact (hl ε he).2.trans_lt h'

theorem entropicRewardDeficit_zero_temperature_minimax
    (T : Set (ProbabilityMeasure Ω)) (hT : T.Nonempty) (P : ProbabilityMeasure Ω)
    (b : ℝ≥0∞)
    (hRepair : ∀ a : ℝ≥0∞, 0<a → ∃ L : ℝ≥0∞, L≠∞ ∧
      ∀ μ∈T, ∃ ν∈T, FragmentRepair (b+a) μ ν ∧ probabilityRelativeEntropy ν.toMeasure P.toMeasure≤L)
    (hNull : ∀ τ : ProbabilityMeasure Ω, ∃ A : Event Ω, τ.toMeasure A.val=0 ∧
      ∃ μ∈T, b≤μ.toMeasure A.val) :
    Tendsto (fun ε => maximumEntropicRewardDeficit T P.toMeasure ε) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 b) ∧
    Tendsto (fun ε => ⨅ τ : ProbabilityMeasure Ω, maximumEntropicRewardDeficit T τ.toMeasure ε)
      (𝓝[>] (0 : ℝ≥0∞)) (𝓝 b) := by
  apply zero_temperature_tendsto_of_uniform_finite_slack _ _ b
  · intro ε he
    obtain ⟨L,_,h⟩ := hRepair 1 zero_lt_one
    exact ⟨(entropicRewardDeficit_minimax_bounds T hT P b (b+1) L ε he h hNull).1,iInf_le _ P⟩
  · intro a ha
    obtain ⟨L,hL,h⟩ := hRepair a ha
    exact ⟨L,hL,fun ε he => (entropicRewardDeficit_minimax_bounds T hT P b (b+a) L ε he h hNull).2.2⟩

#print axioms entropicRewardDeficit_zero_temperature_minimax

end InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsUniversality.Transport.EntropyEnvelope
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators Topology

universe u
variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

/-- Uniform slack for arbitrary-index normalized two-sided Borel
quotas. A one-sided lower quota takes the vacuous upper value one. -/
def UniformRubricSlack {Ω : Type*} [MeasurableSpace Ω] (T : Set (ProbabilityMeasure Ω))
    (d : ℝ≥0∞) : Prop :=
  ∀ (J : Type u) (f : J→Quotas.UnitScore Ω) (a c : J→ℝ≥0∞),
    (∀ F : Finset J, ∃ μ∈T, ∀ j∈F, a j≤Quotas.scoreRead μ (f j) ∧ Quotas.scoreRead μ (f j)≤c j) →
      ∃ ν∈T, ∀ j, a j-d≤Quotas.scoreRead ν (f j) ∧ Quotas.scoreRead ν (f j)≤c j+d

theorem junctionSharpSlack_from_tails {Ω : Type*} [MeasurableSpace Ω]
    (T : Set (ProbabilityMeasure Ω)) (b : ℝ≥0∞) (_hb : b≤1)
    (D : ℕ→Quotas.Event Ω) (hD : Antitone (fun n => (D n).val))
    (hE : (⋂ n,(D n).val)=∅)
    (hW : ∀ n, ∃ μ∈T,b≤μ.toMeasure (D n).val)
    {d} (h : UniformRubricSlack.{u} T d) : b≤d := by
  let J := ULift.{u} ℕ
  let f (j : J) := Quotas.eventUnitScore (D j.down)
  obtain ⟨ν,_,hν⟩ := h J f (fun _ => b) (fun _ => 1) (by
    intro F
    let n := F.sup ULift.down
    obtain ⟨μ,hμ,hM⟩ := hW n
    refine ⟨μ,hμ,fun j hj => ?_⟩
    have hjn : j.down≤n := Finset.le_sup (f := ULift.down) hj
    rw [show f j=Quotas.eventUnitScore (D j.down) from rfl,Quotas.eventUnitScore_read]
    exact ⟨hM.trans (measure_mono (hD hjn)),(measure_mono (subset_univ _)).trans_eq measure_univ⟩)
  apply Quotas.sharp_quota_slack_from_empty_tails D hD hE b d ν
  intro n
  simpa only [f,Quotas.eventUnitScore_read] using (hν (ULift.up n)).1

noncomputable def finiteTreePriceConstant (I : Type*) [Fintype I] (η : ℝ≥0∞) : ℝ≥0∞ :=
  ↑(Fintype.card I)*η⁻¹^(Fintype.card I-1)

noncomputable def finiteTreeEntropyConstant (I : Type*) [Fintype I] (η : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (finiteTreePriceConstant I η).toReal+((Fintype.card I : ℝ)+1)/Real.exp 1)

theorem finiteTreePriceConstant_ne_top (I : Type*) [Fintype I] {η : ℝ≥0∞} (h : 0<η) :
    finiteTreePriceConstant I η≠∞ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 h.ne'))

theorem finiteTreePriceConstant_toReal_ge_one (I : Type*) [Fintype I] [Nonempty I]
    {η : ℝ≥0∞} (h : 0<η) (h₁ : η≤1) : 1≤(finiteTreePriceConstant I η).toReal := by
  have hInv : (1 : ℝ≥0∞)≤η⁻¹ := by
    simpa using (ENNReal.inv_le_inv.2 h₁)
  have hN : (1 : ℝ≥0∞)≤↑(Fintype.card I) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty I))
  have hP : (1 : ℝ≥0∞)≤η⁻¹^(Fintype.card I-1) := by
    simpa only [one_pow] using pow_le_pow_left' hInv (Fintype.card I-1)
  have hh : (1 : ℝ≥0∞)≤finiteTreePriceConstant I η := by
    simpa only [one_mul,finiteTreePriceConstant] using mul_le_mul' hN hP
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (finiteTreePriceConstant_ne_top I h) hh

theorem actual_finite_junction_arbitrarily_fine_thin
    (C : I→Set V) (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ)
    (ε : ℝ≥0∞) (hε : 0<ε) :
    ∃ η : ℝ≥0∞, 0<η ∧ η≤1 ∧
      actualJunctionThin G C (fun i => (μ i : Measure (CoordinateRecord (C i) X))) η≤ε := by
  let q : ℝ≥0∞ := 2⁻¹
  have hq : q<1 := by norm_num [q]
  let δ (n : ℕ) := q^n
  have hδ : Antitone δ := fun a b hab => pow_le_pow_right_of_le_one' hq.le hab
  have hlim := actualJunctionThin_tendsto_zero (G := G) C μ π hπ δ hδ
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨δ n,pos_iff_ne_zero.2 (pow_ne_zero _ (by norm_num [q])),
    by simpa only [δ,pow_zero] using hδ (Nat.zero_le n),hn.le⟩

theorem JunctionFragmentRepair_mono {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ≥0∞} (h : a≤b) {μ ν : ProbabilityMeasure Ω}
    (hh : Quotas.FragmentRepair a μ ν) : Quotas.FragmentRepair b μ ν := by
  obtain ⟨l,u,v,hu,hv,h₁,h₂⟩ := hh
  exact ⟨l,u,v,hu,hv,h₁.trans h,h₂.trans h⟩

/-- All conclusions at the printed exact finite-tree scope:
the bounded-Borel charge maximum, least arbitrary quota slack,
a single weak compact metrizable convex physical density body,
finite-entropy slack with the printed constant, and the worst-score
positive and zero-temperature minimax. -/
theorem actual_finite_junction_quota_and_entropy
    [Fintype (JunctionWitness G)] (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected) (cov : ∀ d : V, ∃ i,d∈C i)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hSep : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))))
    (default : ∀ v,X v) (r₀ : I) :
    let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
    let P₀ := actualCanonicalJunctionProbability G C μ default r₀
    let T := actualJunctionFamily C μ
    let B := junctionBadEvent G C m
    let b := ⨆ π : T, (π.val : Measure (∀ v,X v)) B
    let W := closure ((fun π f => Quotas.scoreRead π f) '' T)
    IsGreatest {v | ∃ r ∈ W, ∃ μ : Measure (∀ v,X v),
      Quotas.ChargeMinorant (Quotas.eventReadOfScores r) μ ∧
      (∀ ν : Measure (∀ v,X v), Quotas.ChargeMinorant (Quotas.eventReadOfScores r) ν → ν≤μ) ∧
      v=1-μ univ} b ∧
    IsLeast {d | UniformRubricSlack.{u} T d} b ∧
    (∃ K : Set (WeakSpace ℝ (Lp ℝ 1 P₀.toMeasure)),
      IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧ Convex ℝ K ∧
      ∀ (J : Type u) (f : J→Quotas.UnitScore (∀ v,X v)) (a c : J→ℝ≥0∞),
        (∀ F : Finset J, ∃ π∈T, ∀ j∈F,
          a j≤Quotas.scoreRead π (f j) ∧ Quotas.scoreRead π (f j)≤c j) →
        ∃ ν∈T, ν.toMeasure≪P₀.toMeasure ∧
          toWeakSpace ℝ (Lp ℝ 1 P₀.toMeasure) (Quotas.actualL1Density P₀.toMeasure ν.toMeasure)∈K ∧
          ∀ j, a j-b≤Quotas.scoreRead ν (f j) ∧ Quotas.scoreRead ν (f j)≤c j+b) ∧
    (∀ η : ℝ≥0∞, 0<η → η≤1 →
      ∀ (J : Type u) (f : J→Quotas.UnitScore (∀ v,X v)) (a c : J→ℝ≥0∞),
        (∀ F : Finset J, ∃ π∈T, ∀ j∈F,
          a j≤Quotas.scoreRead π (f j) ∧ Quotas.scoreRead π (f j)≤c j) →
        ∃ ν∈T, probabilityRelativeEntropy ν.toMeasure P₀.toMeasure≤finiteTreeEntropyConstant I η ∧
          ∀ j, a j-(b+actualJunctionThin G C m η)≤Quotas.scoreRead ν (f j) ∧
            Quotas.scoreRead ν (f j)≤c j+(b+actualJunctionThin G C m η)) ∧
    (∀ η ε : ℝ≥0∞, 0<η → η≤1 → 0<ε →
      b≤(⨅ τ : ProbabilityMeasure (∀ v,X v), Quotas.maximumEntropicRewardDeficit T τ.toMeasure ε) ∧
      (⨅ τ : ProbabilityMeasure (∀ v,X v), Quotas.maximumEntropicRewardDeficit T τ.toMeasure ε)≤
        Quotas.maximumEntropicRewardDeficit T P₀.toMeasure ε ∧
      Quotas.maximumEntropicRewardDeficit T P₀.toMeasure ε≤b+actualJunctionThin G C m η+ε*finiteTreeEntropyConstant I η) ∧
    Tendsto (fun ε => Quotas.maximumEntropicRewardDeficit T P₀.toMeasure ε) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 b) ∧
    Tendsto (fun ε => ⨅ τ : ProbabilityMeasure (∀ v,X v), Quotas.maximumEntropicRewardDeficit T τ.toMeasure ε)
      (𝓝[>] (0 : ℝ≥0∞)) (𝓝 b) := by
  classical
  let _ := Fintype.ofFinite (JunctionArc G)
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let P₀ := actualCanonicalJunctionProbability G C μ default r₀
  let T := actualJunctionFamily C μ
  let B := junctionBadEvent G C m
  let b := ⨆ π : T, (π.val : Measure (∀ v,X v)) B
  let _ : Nonempty I := ⟨r₀⟩
  have mB : MeasurableSet B := measurableSet_junctionBadEvent G C m
  obtain ⟨hP,⟨π₀,hπ₀,hb₀⟩,_,hTiers,_,_,_,_,_,hTail⟩ :=
    actual_finite_junction_defect hG C hRI cov μ hSep default r₀
  have hb : b≤1 := iSup_le (fun π => (measure_mono (subset_univ _)).trans_eq measure_univ)
  obtain ⟨D,md,hD,hE,hW⟩ := hTail
  let D₀ (n : ℕ) : Quotas.Event (∀ v,X v) := ⟨D n,md n⟩
  have ht : T=Quotas.FixedBudgets (staticCliqueRead C) m := actualJunctionFamily_fixedBudget_eq C μ
  have near (ε : ℝ≥0∞) (hε : 0<ε) : ∃ η : ℝ≥0∞, 0<η ∧ η≤1 ∧ actualJunctionThin G C m η≤ε :=
    actual_finite_junction_arbitrarily_fine_thin (G := G) C μ π₀ hπ₀ ε hε
  have hLow : ∀ τ : ProbabilityMeasure (∀ v,X v), ∃ A : Quotas.Event (∀ v,X v), τ.toMeasure A.val=0 ∧
      ∃ π∈T,b≤π.toMeasure A.val := by
    intro τ
    obtain ⟨ν,hν,A,mA,hA,hw⟩ :=
      (actual_finite_junction_lower_witnesses hG C hRI cov μ π₀ hπ₀).1 τ.toMeasure inferInstance
    change (π₀ : Measure (∀ v,X v)) B=b at hb₀
    exact ⟨⟨A,mA⟩,hA,ν,hν,hb₀.symm.le.trans hw⟩
  let BB := Bᶜ
  let S : Set (ProbabilityMeasure (∀ v,X v)) := {ν∈T |
    ∃ π∈T, ∃ r : ℝ, ∃ Q : ProbabilityMeasure (∀ v,X v), 0≤r ∧ r≤1 ∧
      ν.toMeasure=π.toMeasure.restrict BB+ENNReal.ofReal r • Q.toMeasure ∧
      (0<r → probabilityRelativeEntropy Q.toMeasure P₀.toMeasure≤
        ENNReal.ofReal ((Fintype.card I : ℝ)*Real.log (1/r)))}
  have hS : S⊆T := fun _ h => h.1
  have hRepair : ∀ π∈T, ∃ ν∈S, Quotas.FragmentRepair b π ν := by
    intro π hπ
    obtain ⟨Q,ν,hν,_,hRep,hFrag,hKL⟩ :=
      actual_canonical_complement_fill hG C hRI cov μ hSep default r₀ π hπ BB mB.compl
    let r := π.toMeasure BBᶜ
    have hr : r≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    have hr' : r≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
    have hBr : r≤b := by
      change π.toMeasure Bᶜᶜ≤b
      rw [compl_compl]
      exact le_iSup (fun π : T => π.val.toMeasure B) ⟨π,hπ⟩
    refine ⟨ν,⟨hν,π,hπ,r.toReal,Q,ENNReal.toReal_nonneg,?_,?_,?_⟩,
      JunctionFragmentRepair_mono hBr hFrag⟩
    · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hr
    · rw [ENNReal.ofReal_toReal hr']; exact hRep
    · intro h
      exact hKL (by change r≠0; intro hz; exact h.ne' (by rw [hz,ENNReal.toReal_zero]))
  have hCap : Quotas.SmallCap P₀.toMeasure (Quotas.eventRead ∘ ProbabilityMeasure.toMeasure '' S) := by
    refine Quotas.retained_and_entropic_residual_smallCap P₀.toMeasure BB (Fintype.card I : ℝ)
      (by positivity) T S ?_ (fun ν hν => hν.2)
    intro ε hε
    obtain ⟨η,hη,hη₁,hthin⟩ := near ε hε
    have mH := quantitativeRootGood_measurable (junctionOutward G) (junctionPhysicalArcMass C m)
      (junctionArcMass_measurable C m) η
    refine ⟨⟨actualJunctionThreshold G C m η,mH⟩,finiteTreePriceConstant I η,
      finiteTreePriceConstant_ne_top I hη,fun π hπ => ?_⟩
    obtain ⟨hA,hB⟩ := hTiers π hπ η hη hη₁
    exact ⟨hA,hB.trans hthin⟩
  have hWk := Quotas.weakCompact_convex_common_quota_repair P₀.toMeasure
    (staticCliqueRead C) (measurable_staticCliqueRead C) m S (ht ▸ hS) b hCap
    (by intro π hπ; exact hRepair π (ht.symm ▸ hπ))
  rw [← ht] at hWk
  have hUp : UniformRubricSlack.{u} T b := by
    obtain ⟨K,_,_,_,hK⟩ := hWk
    intro J f l u hF
    obtain ⟨ν,hν,_,_,hh⟩ := hK J f l u hF
    exact ⟨ν,hν,hh⟩
  have hGreat := Quotas.greatest_pure_mass_in_bounded_score_closure
    P₀.toMeasure T S b hCap hRepair D₀ hD hE hW
  have hEnt (η : ℝ≥0∞) (hη : 0<η) (hη₁ : η≤1) (π : ProbabilityMeasure (∀ v,X v))
      (hπ : π∈T) : ∃ ν∈T, Quotas.FragmentRepair (b+actualJunctionThin G C m η) π ν ∧
      probabilityRelativeEntropy ν.toMeasure P₀.toMeasure ≤ finiteTreeEntropyConstant I η := by
    let H := actualJunctionThreshold G C m η
    have hm : MeasurableSet H := quantitativeRootGood_measurable (junctionOutward G)
      (junctionPhysicalArcMass C m) (junctionArcMass_measurable C m) η
    have hK : 1≤(finiteTreePriceConstant I η).toReal := finiteTreePriceConstant_toReal_ge_one I hη hη₁
    obtain ⟨hd,hs⟩ := hTiers π hπ η hη hη₁
    obtain ⟨ν,hν,hf,hKL⟩ := actual_finite_junction_entropy_fragment
      hG C hRI cov μ hSep default r₀ π hπ H hm (finiteTreePriceConstant I η).toReal hK
        (by rw [ENNReal.ofReal_toReal (finiteTreePriceConstant_ne_top I hη)]; exact hd)
    have hsub : Hᶜ⊆B∪(Bᶜ\H) := by
      intro x hx
      by_cases h : x∈B
      · exact Or.inl h
      · exact Or.inr ⟨h,hx⟩
    have hbπ : π.toMeasure B≤b := le_iSup (fun π : T => π.val.toMeasure B) ⟨π,hπ⟩
    have hTot : π.toMeasure Hᶜ≤b+actualJunctionThin G C m η :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hbπ hs))
    exact ⟨ν,hν,JunctionFragmentRepair_mono hTot hf,hKL⟩
  have hEQuota (η : ℝ≥0∞) (hη : 0<η) (hη₁ : η≤1) :=
    Quotas.physical_entropy_quota_repair_of_common_fragments (staticCliqueRead C)
      (measurable_staticCliqueRead C) m P₀.toMeasure (b+actualJunctionThin G C m η)
      (finiteTreeEntropyConstant I η) ENNReal.ofReal_ne_top (by
        intro π hπ
        obtain ⟨ν,hν,hF,hKL⟩ := hEnt η hη hη₁ π (ht.symm ▸ hπ)
        exact ⟨ν,ht ▸ hν,hKL,hF⟩)
  have hLims := Quotas.entropicRewardDeficit_zero_temperature_minimax T
    ⟨P₀,hP⟩ P₀ b (by
      intro a ha
      obtain ⟨η,hη,hη₁,hthin⟩ := near a ha
      refine ⟨finiteTreeEntropyConstant I η,ENNReal.ofReal_ne_top,?_⟩
      intro π hπ
      obtain ⟨ν,hν,hf,hKL⟩ := hEnt η hη hη₁ π hπ
      exact ⟨ν,hν,JunctionFragmentRepair_mono (add_le_add le_rfl hthin) hf,hKL⟩) hLow
  refine ⟨hGreat,⟨hUp,fun d hd => junctionSharpSlack_from_tails T b hb D₀ hD hE hW hd⟩,hWk,?_,?_,hLims⟩
  · intro η hη hη₁ J f a c hF
    have h := hEQuota η hη hη₁
    rw [← ht] at h
    exact h J f a c hF
  · intro η ε hη hη₁ hε
    exact Quotas.entropicRewardDeficit_minimax_bounds T ⟨P₀,hP⟩ P₀ b
      (b+actualJunctionThin G C m η) (finiteTreeEntropyConstant I η) ε hε (hEnt η hη hη₁) hLow

#print axioms actual_finite_junction_quota_and_entropy

end InvariantsUniversality.Transport.JunctionGeometry
