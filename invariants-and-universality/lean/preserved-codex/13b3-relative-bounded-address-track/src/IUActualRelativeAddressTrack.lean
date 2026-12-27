import IUActualRelativeOrdinalMultiplication

/-!
# Reading a bounded ordinal track on the relative level

The supplied width determines the two address graphs independently of the
track. All graph images, the product domain and the separated relation live
in the same relative level. The final formula takes the width, track,
relation and root in that order.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Inside Mark Presentation
universe u
attribute [local instance] structureOnX

/-- Totalize only to compose definable functions on arbitrary assignments.
Both arithmetic calls in the address tables have ordinal inputs. -/
def addressOp (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) (x y : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if x.IsOrdinal ∧ y.IsOrdinal then (op x.rank y.rank).toZFSet else ∅

theorem addressOp_ord (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) (i j : Ordinal.{u}) :
    addressOp op i.toZFSet j.toZFSet = (op i j).toZFSet := by
  simp only [addressOp, ZFSet.isOrdinal_toZFSet, and_self, ite_true, Ordinal.rank_toZFSet]

namespace DF
variable {I : Type} {f g d : Fn.{u} I}

/-- Bind the two inputs using the original output-first arithmetic formula. -/
theorem arithmetic (hf : DF f) (hg : DF g)
    (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) (φ : language.Formula (Fin 3))
    (bound : ∀ (W : World.{u}) {a b : Ordinal.{u}}, a < W.κ.ord → b < W.κ.ord →
      op a b < W.κ.ord)
    (test : ∀ (W : World.{u}) (z x y : W.X), φ.Realize ![z,x,y] ↔
      x.val.IsOrdinal ∧ y.val.IsOrdinal ∧ z.val = (op x.val.rank y.val.rank).toZFSet) :
    DF (I := I) (fun W v => addressOp op (f W v) (g W v)) := by
  constructor
  · intro W v
    simp only [addressOp]
    split
    · next h =>
        exact W.index_mem (bound W (W.rank_lt ⟨_,hf.1 W v⟩ h.1) (W.rank_lt ⟨_,hg.1 W v⟩ h.2))
    · exact W.empty
  · let ρ : Fin 3 → (I ⊕ Fin 1) ⊕ Fin 2 := ![.inl (.inr 0),.inr 0,.inr 1]
    have call := hf.up.combine hg.up (fun _ v x y =>
      x.IsOrdinal ∧ y.IsOrdinal ∧ (v (.inr 0)).val = (op x.rank y.rank).toZFSet)
      (φ.relabel ρ) (by
        intro W v w
        rw [Formula.realize_relabel]
        have e : Sum.elim v w ∘ ρ = ![v (.inr 0),w 0,w 1] := by
          funext j
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j => rw [Fin.eq_zero j]; rfl
        rw [e]
        exact test W _ _ _)
    have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
    have guard := (DP.ordinal hf.up).and (DP.ordinal hg.up)
    apply (call.or (guard.neg.and (z.eq DF.zero))).congr
    intro W v
    simp only [addressOp]
    split
    · next h => simp only [h.1,h.2,true_and,not_true_eq_false,false_and,or_false]
    · next h =>
        simp only [← and_assoc,h,false_and,not_false_eq_true,true_and,false_or]

theorem addressSum (hf : DF f) (hg : DF g) :
    DF (I := I) (fun W v => addressOp (· + ·) (f W v) (g W v)) :=
  hf.arithmetic hg (· + ·) addFormula.{u} (fun W => W.add_lt) World.addFormula_iff

theorem addressMul (hf : DF f) (hg : DF g) :
    DF (I := I) (fun W v => addressOp (· * ·) (f W v) (g W v)) :=
  hf.arithmetic hg (· * ·) mulFormula.{u} (fun W => W.mul_lt) World.mulFormula_iff

end DF

/-- The first component of an edge key is the first relation argument. -/
def edgeEntry (x y d : ZFSet.{u}) :=
  ZFSet.pair (ZFSet.pair x y) (addressOp (· + ·) (addressOp (· * ·) d x) y)

def rootEntry (x d : ZFSet.{u}) :=
  let square := addressOp (· * ·) d d
  ZFSet.pair x (addressOp (· + ·) (insert square square) x)

theorem DF.edgeEntry {I : Type} {f g d : Fn.{u} I} (hf : DF f) (hg : DF g) (hd : DF d) :
    DF (I := I) (fun W v => edgeEntry (f W v) (g W v) (d W v)) :=
  (hf.pair hg).pair ((hd.addressMul hf).addressSum hg)

theorem DF.rootEntry {I : Type} {f d : Fn.{u} I} (hf : DF f) (hd : DF d) :
    DF (I := I) (fun W v => rootEntry (f W v) (d W v)) :=
  have s := hd.addressMul hd
  hf.pair ((s.ins s).addressSum hf)

theorem edgeEntry_ord {a : Ordinal.{u}} (i j : a.ToType) :
    edgeEntry (i : Ordinal).toZFSet (j : Ordinal).toZFSet a.toZFSet =
      ZFSet.pair (ZFSet.pair (i : Ordinal).toZFSet (j : Ordinal).toZFSet)
        (pairIndex i j).toZFSet := by
  rw [edgeEntry,addressOp_ord,addressOp_ord,pairIndex]

theorem rootEntry_ord {a : Ordinal.{u}} (i : a.ToType) :
    rootEntry (i : Ordinal).toZFSet a.toZFSet =
      ZFSet.pair (i : Ordinal).toZFSet (tag (a*a) i).toZFSet := by
  simp only [rootEntry,addressOp_ord,← Ordinal.toZFSet_add_one,tag]

/-- Total table expressions can be composed inside formulas. At an ordinal
width they coincide extensionally with the original Inside graphs. -/
def edgeTable (d : ZFSet.{u}) :=
  ZFSet.range fun ij : ↥d × ↥d => edgeEntry ij.1.val ij.2.val d

def rootTable (d : ZFSet.{u}) :=
  ZFSet.range fun i : d => rootEntry i.val d

theorem mem_edgeTable {z d : ZFSet.{u}} :
    z ∈ edgeTable d ↔ ∃ x ∈ d, ∃ y ∈ d, z = edgeEntry x y d := by
  rw [edgeTable,ZFSet.mem_range]
  exact ⟨fun ⟨⟨x,y⟩,h⟩ => ⟨_,x.property,_,y.property,h.symm⟩,
    fun ⟨x,hx,y,hy,h⟩ => ⟨(⟨x,hx⟩,⟨y,hy⟩),h.symm⟩⟩

theorem mem_rootTable {z d : ZFSet.{u}} :
    z ∈ rootTable d ↔ ∃ x ∈ d, z = rootEntry x d := by
  rw [rootTable,ZFSet.mem_range]
  exact ⟨fun ⟨x,h⟩ => ⟨_,x.property,h.symm⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h.symm⟩⟩

theorem position_iff {a : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ a.toZFSet ↔ ∃ i : a.ToType, (i : Ordinal).toZFSet = x := by
  exact (congrArg (fun s : ZFSet => x ∈ s) (ord_domain a).symm).to_iff.trans ZFSet.mem_range

theorem edgeTable_ord (a : Ordinal.{u}) : edgeTable a.toZFSet = edgeAddresses a := by
  apply ZFSet.ext
  intro z
  rw [mem_edgeTable,edgeAddresses,mem_graph]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨i,rfl⟩ := position_iff.mp hx
    obtain ⟨j,rfl⟩ := position_iff.mp hy
    exact ⟨(i,j),(edgeEntry_ord i j).symm⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,position_iff.mpr ⟨i,rfl⟩,_,position_iff.mpr ⟨j,rfl⟩,(edgeEntry_ord i j).symm⟩

theorem rootTable_ord (a : Ordinal.{u}) : rootTable a.toZFSet = rootAddresses a := by
  apply ZFSet.ext
  intro z
  rw [mem_rootTable,rootAddresses,ordGraph,mem_graph]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,rfl⟩ := position_iff.mp hx
    exact ⟨i,(rootEntry_ord i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,position_iff.mpr ⟨i,rfl⟩,(rootEntry_ord i).symm⟩

theorem zero_addresses :
    edgeAddresses (0 : Ordinal.{u}) = ∅ ∧ rootAddresses (0 : Ordinal.{u}) = ∅ := by
  rw [← edgeTable_ord,← rootTable_ord]
  constructor <;> apply ZFSet.ext <;> intro z <;> simp [mem_edgeTable,mem_rootTable]

namespace World
variable (W : World.{u}) {a : Ordinal.{u}} {d : ZFSet.{u}}

/-- The two applications of functional Replacement and the final sUnion
are those of World.cross on this exact X. -/
theorem edgeTable_mem (hd : d ∈ W.X) : edgeTable d ∈ W.X := by
  obtain ⟨g,hg,h⟩ := W.cross hd hd hd edgeEntry (fun x y t => x.edgeEntry y t)
  have e : g = edgeTable d := ZFSet.ext fun _ => (h _).trans mem_edgeTable.symm
  exact e ▸ hg

/-- A single functional Replacement with the width as parameter. -/
theorem rootTable_mem (hd : d ∈ W.X) : rootTable d ∈ W.X := by
  have q (i : Fin 3) := DF.var.{u} i
  have f := (q 1).rootEntry (q 2)
  refine W.image hd (fun x => rootEntry x d) ?_ ((q 0).eq f) (n := 1)
    ![⟨d,hd⟩] (fun _ _ => Iff.rfl)
  intro x hx
  exact f.1 W ![⟨x,hx⟩,⟨x,hx⟩,⟨d,hd⟩]

theorem edgeAddresses_mem (ha : a < W.κ.ord) : edgeAddresses a ∈ W.X :=
  edgeTable_ord a ▸ W.edgeTable_mem (W.index_mem ha)

theorem rootAddresses_mem (ha : a < W.κ.ord) : rootAddresses a ∈ W.X :=
  rootTable_ord a ▸ W.rootTable_mem (W.index_mem ha)

theorem addressDomain_mem (ha : a < W.κ.ord) : a.toZFSet.prod a.toZFSet ∈ W.X :=
  W.product (W.index_mem ha) (W.index_mem ha)

end World

namespace DF
variable {I : Type} {d : Fn.{u} I}

theorem edgeTable (hd : DF d) : DF (I := I) (fun W v => edgeTable (d W v)) := by
  apply DF.ext (fun W v => W.edgeTable_mem (hd.1 W v))
  have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := (y.mem hd.up.up.up).and (z.up.up.eq (x.up.edgeEntry y hd.up.up.up))
  apply ((x.mem hd.up.up).and t.ex).ex.congr
  intro W v
  rw [mem_edgeTable]
  have hm := hd.1 W (v ∘ Sum.inl)
  exact ⟨fun ⟨x,hx,y,hy,e⟩ => ⟨x.val,hx,y.val,hy,e⟩,fun ⟨x,hx,y,hy,e⟩ =>
    ⟨⟨x,W.tr.mem_trans hx hm⟩,hx,⟨y,W.tr.mem_trans hy hm⟩,hy,e⟩⟩

theorem rootTable (hd : DF d) : DF (I := I) (fun W v => rootTable (d W v)) := by
  apply DF.ext (fun W v => W.rootTable_mem (hd.1 W v))
  have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  apply ((x.mem hd.up.up).and (z.up.eq (x.rootEntry hd.up.up))).ex.congr
  intro W v
  rw [mem_rootTable]
  have hm := hd.1 W (v ∘ Sum.inl)
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x.val,hx,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,W.tr.mem_trans hx hm⟩,hx,e⟩⟩

end DF

namespace DP
variable {I : Type} {t g z k h r i : Fn.{u} I}

/-- The old Hit and ReadTrack predicates are used with W.X itself. -/
theorem addressHit (ht : DF t) (hg : DF g) (hz : DF z) :
    DP (I := I) (fun W v => Hit W.X (t W v) (g W v) (z W v)) := by
  have w := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (((hz.up.pair w).mem hg.up).and (w.mem ht.up)).ex

theorem addressRead (ht : DF t) (hk : DF k) (hh : DF h) (hr : DF r) (hi : DF i) :
    DP (I := I) (fun W v => ReadTrack W.X (t W v) (k W v) (h W v) (r W v) (i W v)) := by
  have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((z.mem hr.up).iff (addressHit ht.up hk.up z)).all.and (addressHit ht hh hi)

end DP

/-- Variables are key, track, address graph. This is the Separation test. -/
def addressHitFormula : language.Formula (Fin 3) :=
  (DP.addressHit (DF.var.{u} 1) (DF.var 2) (DF.var 0)).choose

/-- Variables are width, edge graph, root graph. -/
def addressGraphsFormula : language.Formula (Fin 3) :=
  let q (i : Fin 3) := DF.var.{u} i
  ((DP.ordinal (q 0)).and (((q 1).eq (q 0).edgeTable).and
    ((q 2).eq (q 0).rootTable))).choose

/-- With only width and track as inputs, test the relation and the root.
The graph computations are composed in the original first-order language. -/
def addressTrackFormula : language.Formula (Fin 4) :=
  let q (i : Fin 4) := DF.var.{u} i
  ((DP.ordinal (q 0)).and (DP.addressRead (q 1) (q 0).edgeTable (q 0).rootTable
    (q 2) (q 3))).choose

namespace World
variable (W : World.{u}) {a : Ordinal.{u}}

theorem addressHitFormula_iff (x t g : W.X) :
    addressHitFormula.{u}.Realize (Fin.cons x ![t,g]) ↔ Hit W.X t.val g.val x.val :=
  (DP.addressHit (DF.var.{u} (I := Fin 3) 1) (DF.var 2) (DF.var 0)).choose_spec W
    (Fin.cons x ![t,g])

theorem addressGraphsFormula_iff (d k h : W.X) :
    addressGraphsFormula.{u}.Realize ![d,k,h] ↔ d.val.IsOrdinal ∧
      k.val = edgeAddresses d.val.rank ∧ h.val = rootAddresses d.val.rank := by
  have q (i : Fin 3) := DF.var.{u} i
  refine (((DP.ordinal (q 0)).and (((q 1).eq (q 0).edgeTable).and
    ((q 2).eq (q 0).rootTable))).choose_spec W ![d,k,h]).trans ?_
  change d.val.IsOrdinal ∧ k.val = edgeTable d.val ∧ h.val = rootTable d.val ↔ _
  apply and_congr_right
  intro hd
  rw [← edgeTable_ord,← rootTable_ord,hd.toZFSet_rank_eq]

theorem addressGraphsFormula_toZFSet (ha : a < W.κ.ord) (k h : W.X) :
    addressGraphsFormula.{u}.Realize ![⟨_,W.index_mem ha⟩,k,h] ↔
      k.val = edgeAddresses a ∧ h.val = rootAddresses a := by
  rw [W.addressGraphsFormula_iff]
  exact (and_iff_right (ZFSet.isOrdinal_toZFSet a)).trans (by rw [Ordinal.rank_toZFSet])

theorem addressGraphs_exist (ha : a < W.κ.ord) :
    ∃ k h : W.X, addressGraphsFormula.{u}.Realize ![⟨_,W.index_mem ha⟩,k,h] :=
  ⟨⟨_,W.edgeAddresses_mem ha⟩,⟨_,W.rootAddresses_mem ha⟩,
    (W.addressGraphsFormula_toZFSet ha _ _).mpr ⟨rfl,rfl⟩⟩

theorem addressTrackFormula_iff (d t r i : W.X) :
    addressTrackFormula.{u}.Realize ![d,t,r,i] ↔ d.val.IsOrdinal ∧
      ReadTrack W.X t.val (edgeAddresses d.val.rank) (rootAddresses d.val.rank) r.val i.val := by
  have q (j : Fin 4) := DF.var.{u} j
  refine (((DP.ordinal (q 0)).and (DP.addressRead (q 1) (q 0).edgeTable (q 0).rootTable
    (q 2) (q 3))).choose_spec W ![d,t,r,i]).trans ?_
  change d.val.IsOrdinal ∧
    ReadTrack W.X t.val (edgeTable d.val) (rootTable d.val) r.val i.val ↔ _
  apply and_congr_right
  intro hd
  rw [← edgeTable_ord,← rootTable_ord,hd.toZFSet_rank_eq]

/-- At width zero the tables are empty. No track can supply a root. -/
theorem addressTrackFormula_zero (t s i : W.X) :
    ¬ addressTrackFormula.{u}.Realize ![⟨∅,W.empty⟩,t,s,i] := by
  intro h
  obtain ⟨_,_,w,hw,_⟩ := (W.addressTrackFormula_iff _ _ _ _).mp h
  change ZFSet.pair i.val w.val ∈ rootAddresses (∅ : ZFSet.{u}).rank at hw
  rw [← Ordinal.toZFSet_zero,Ordinal.rank_toZFSet,zero_addresses.2] at hw
  exact ZFSet.notMem_empty _ hw

/-- Every intermediate cut in a row stays below the same initial ordinal. -/
theorem edge_cut_lt (ha : a < W.κ.ord) (i j : a.ToType) :
    pairIndex i j < W.κ.ord :=
  W.add_lt (W.mul_lt ha (i.toOrd.property.trans ha)) (j.toOrd.property.trans ha)

theorem root_cut_lt (ha : a < W.κ.ord) (i : a.ToType) :
    tag (a*a) i < W.κ.ord :=
  W.add_lt (W.below_succ (W.mul_lt ha ha)) (i.toOrd.property.trans ha)

/-- A hit at a genuine edge key tests exactly the original edge position. -/
theorem edge_hit_at (ha : a < W.κ.ord) (t : W.X) (i j : a.ToType) :
    Hit W.X t.val (edgeAddresses a) (ZFSet.pair (i : Ordinal).toZFSet (j : Ordinal).toZFSet) ↔
      (pairIndex i j).toZFSet ∈ t.val := by
  constructor
  · rintro ⟨w,hw,ht⟩
    obtain ⟨⟨p,q⟩,e,f⟩ := pair_mem_graph.mp hw
    obtain ⟨hp,hq⟩ := ZFSet.pair_inj.mp e
    obtain rfl := ord_domain_injective a hp
    obtain rfl := ord_domain_injective a hq
    exact f.symm ▸ ht
  · intro ht
    exact ⟨⟨_,W.index_mem (W.edge_cut_lt ha i j)⟩,pair_mem_graph.mpr ⟨(i,j),rfl,rfl⟩,ht⟩

theorem root_hit_at (ha : a < W.κ.ord) (t : W.X) (i : a.ToType) :
    Hit W.X t.val (rootAddresses a) (i : Ordinal).toZFSet ↔
      (tag (a*a) i).toZFSet ∈ t.val := by
  constructor
  · rintro ⟨w,hw,ht⟩
    exact ((pair_mem_ordGraph _ i _).mp hw).symm ▸ ht
  · intro ht
    exact ⟨⟨_,W.index_mem (W.root_cut_lt ha i)⟩,pair_mem_graph.mpr ⟨i,rfl,rfl⟩,ht⟩

variable (E : a.ToType → a.ToType → Prop) (r : a.ToType) {t : W.X}

/-- This equivalence also excludes every key outside the square. -/
theorem edge_hit_iff (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) (z : ZFSet.{u}) :
    Hit W.X t.val (edgeAddresses a) z ↔ z ∈ ordRelation E := by
  have key (i j : a.ToType) :
      Hit W.X t.val (edgeAddresses a)
        (ZFSet.pair (i : Ordinal).toZFSet (j : Ordinal).toZFSet) ↔ E i j := by
    rw [W.edge_hit_at ha t i j,ht,read_edge]
  constructor
  · intro h
    obtain ⟨w,hw,hm⟩ := h
    obtain ⟨⟨i,j⟩,e,_⟩ := pair_mem_graph.mp hw
    rw [← e, pair_mem_ordRelation]
    exact (key i j).mp ⟨w,by rwa [e],hm⟩
  · intro h
    obtain ⟨_,i,j,rfl,e⟩ := ZFSet.mem_sep.mp h
    exact (key i j).mpr e

theorem root_hit_iff (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) (z : ZFSet.{u}) :
    Hit W.X t.val (rootAddresses a) z ↔ z = (r : Ordinal).toZFSet := by
  constructor
  · rintro ⟨w,hw,hm⟩
    obtain ⟨i,hi,e⟩ := pair_mem_graph.mp hw
    rw [ht] at hm
    have h := (read_root E r i).mp (e.symm ▸ hm)
    subst i
    exact hi.symm
  · rintro rfl
    rw [W.root_hit_at ha t r,ht,read_root]

/-- Use the supplied track and the edge graph computed from the width.
The set used as the Separation domain is the actual internal product. -/
theorem ordRelation_mem (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) :
    ordRelation E ∈ W.X := by
  have hd := W.addressDomain_mem ha
  let g : W.X := ⟨_,W.edgeAddresses_mem ha⟩
  obtain ⟨s,hs⟩ := W.H.separation W.inc W.good W.bound W.small
    ⟨_,hd⟩ (m := 2) ![t,g] addressHitFormula.{u}
  have test (z : W.X) : z.val ∈ s.val ↔ z.val ∈ ordRelation E := by
    refine (hs z).trans ?_
    have h := (W.addressHitFormula_iff z t g).trans (W.edge_hit_iff E r ha ht z.val)
    exact ⟨fun q => h.mp q.2, fun q => ⟨ordRelation_subset E q,h.mpr q⟩⟩
  have e : s.val = ordRelation E := by
    apply ZFSet.ext
    intro z
    exact ⟨fun h => (test ⟨_,W.tr.mem_trans h s.property⟩).mp h,
      fun h => (test ⟨_,W.tr.mem_trans (ordRelation_subset E h) hd⟩).mpr h⟩
  exact e ▸ s.property

theorem unique_root_hit (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) :
    ∃! i : W.X, addressHitFormula.{u}.Realize
      (Fin.cons i ![t,⟨_,W.rootAddresses_mem ha⟩]) := by
  have test (i : W.X) : addressHitFormula.{u}.Realize
      (Fin.cons i ![t,⟨_,W.rootAddresses_mem ha⟩]) ↔ i.val = (r : Ordinal).toZFSet :=
    (W.addressHitFormula_iff i t _).trans (W.root_hit_iff E r ha ht _)
  exact ⟨⟨_,W.index_mem (r.toOrd.property.trans ha)⟩,(test _).mpr rfl,
    fun i h => Subtype.ext ((test i).mp h)⟩

/-- The same-X formula determines both outputs extensionally. The track
is only required to be present and to be the presentation under study. -/
theorem read_addressTrack (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) (s i : W.X) :
    addressTrackFormula.{u}.Realize ![⟨_,W.index_mem ha⟩,t,s,i] ↔
      s.val = ordRelation E ∧ i.val = (r : Ordinal).toZFSet := by
  rw [W.addressTrackFormula_iff]
  change a.toZFSet.IsOrdinal ∧ ReadTrack W.X t.val (edgeAddresses a.toZFSet.rank)
    (rootAddresses a.toZFSet.rank) s.val i.val ↔ _
  rw [and_iff_right (ZFSet.isOrdinal_toZFSet a),Ordinal.rank_toZFSet,ReadTrack,
    W.root_hit_iff E r ha ht]
  refine and_congr_left fun _ => ?_
  constructor
  · intro hs
    have h (z : W.X) := (hs z).trans (W.edge_hit_iff E r ha ht z.val)
    apply ZFSet.ext
    intro z
    exact ⟨fun hz => (h ⟨_,W.tr.mem_trans hz s.property⟩).mp hz,
      fun hz => (h ⟨_,W.tr.mem_trans hz (W.ordRelation_mem E r ha ht)⟩).mpr hz⟩
  · intro hs z
    rw [hs,W.edge_hit_iff E r ha ht]

/-- There is exactly one pair of internal outputs for the given inputs. -/
theorem unique_addressTrack (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) :
    ∃! p : ↥W.X × ↥W.X,
      addressTrackFormula.{u}.Realize ![⟨_,W.index_mem ha⟩,t,p.1,p.2] := by
  refine ⟨(⟨_,W.ordRelation_mem E r ha ht⟩,⟨_,W.index_mem (r.toOrd.property.trans ha)⟩),
    (W.read_addressTrack E r ha ht _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro p hp
  have h := (W.read_addressTrack E r ha ht p.1 p.2).mp hp
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

/-- Bounded address readout with the original presentation as input. -/
theorem bounded_addressTrack (ha : a < W.κ.ord) (hT : ordinalTrack E r ∈ W.X) :
    edgeAddresses a ∈ W.X ∧ rootAddresses a ∈ W.X ∧ ordRelation E ∈ W.X ∧
    (r : Ordinal).toZFSet ∈ W.X ∧
    (∀ s i : W.X, addressTrackFormula.{u}.Realize ![⟨_,W.index_mem ha⟩,⟨_,hT⟩,s,i] ↔
      s.val = ordRelation E ∧ i.val = (r : Ordinal).toZFSet) ∧
    ∃! p : ↥W.X × ↥W.X,
      addressTrackFormula.{u}.Realize ![⟨_,W.index_mem ha⟩,⟨_,hT⟩,p.1,p.2] :=
  ⟨W.edgeAddresses_mem ha,W.rootAddresses_mem ha,
    W.ordRelation_mem E r (t := ⟨_,hT⟩) ha rfl,W.index_mem (r.toOrd.property.trans ha),
    W.read_addressTrack E r ha rfl,W.unique_addressTrack E r ha rfl⟩

end World
end IU.CardinalFoundation.Relative.Internal
