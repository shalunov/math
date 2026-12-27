import IUActualSurvivalCode
import IUActualSurvivalSelectors

/-!
# Ground enumeration from the canonical relative well-order

We assign each element of the carrier the set of indices of its strict
predecessors. The partial certificates, predecessor sections, index sets
and finally the actual graph are all made inside the same relative level.
No prior enumeration of the forcing is required.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language IUActualGroundForcing Relative ZFSet
universe u

namespace Inner
attribute [local instance] structureOnX

namespace World
variable (W : World.{u})

/-- Coordinates are written with the index first for use in Lists. -/
def indexRules (D F : ZFSet.{u}) : Prop :=
  ∀ x i : W.X, ZFSet.pair i.val x.val ∈ F →
    (∀ y : W.X, y.val ∈ D → W.comparison y.val x.val → ∃ j : W.X, ZFSet.pair j.val y.val ∈ F) ∧
    ∀ j : W.X, j.val ∈ i.val ↔
      ∃ y : W.X, y.val ∈ D ∧ W.comparison y.val x.val ∧ ZFSet.pair j.val y.val ∈ F

def indexed (D x i : ZFSet.{u}) : Prop :=
  ∃ F : W.X, W.indexRules D F.val ∧ ZFSet.pair i x ∈ F.val

def indexCell (D x z : ZFSet.{u}) : Prop :=
  ∃ i : W.X, W.indexed D x i.val ∧ z = ZFSet.pair i.val x

end World

namespace DP
variable {I : Type} {D F x i z : Fn.{u} I}

theorem indexRules (hd : DF D) (hf : DF F) :
    DP (I := I) (fun W v => W.indexRules (D W v) (F W v)) := by
  have a := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have j := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have c := ((y.mem hd.up.up.up).imp ((comparison y a.up).imp
    ((j.pair y.up).mem hf.up.up.up.up).ex)).all
  have r := ((y.mem b.up).iff ((j.mem hd.up.up.up.up).and
    ((comparison j a.up.up).and ((y.up.pair j).mem hf.up.up.up.up))).ex).all
  exact (((b.pair a).mem hf.up.up).imp (c.and r)).all.all

theorem indexed (hd : DF D) (hx : DF x) (hi : DF i) :
    DP (I := I) (fun W v => W.indexed (D W v) (x W v) (i W v)) := by
  have g := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((indexRules hd.up g).and ((hi.up.pair hx.up).mem g)).ex

theorem indexCell (hd : DF D) (hx : DF x) (hz : DF z) :
    DP (I := I) (fun W v => W.indexCell (D W v) (x W v) (z W v)) := by
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((indexed hd.up hx.up j).and (hz.up.eq (j.pair hx.up))).ex

end DP

namespace World
variable (W : World.{u}) (eq : W.X = W.level W.A W.θ) (pred : W.A ∈ W.X)
  {D : W.X}

include eq pred

/-- Overlapping rows agree before any existence assertion. -/
theorem indexed_unique (x i j : W.X)
    (a : W.indexed D.val x.val i.val) (b : W.indexed D.val x.val j.val) : i = j := by
  induction x using (W.precedes_wellOrder eq pred).wf.induction generalizing i j with
  | h x ih =>
    obtain ⟨F,f,hf⟩ := a
    obtain ⟨G,g,hg⟩ := b
    obtain ⟨df,rf⟩ := f x i hf
    obtain ⟨dg,rg⟩ := g x j hg
    apply Subtype.ext
    apply W.ext_in_X i.prop j.prop
    intro z
    rw [rf z,rg z]
    constructor
    · rintro ⟨y,hy,t,p⟩
      obtain ⟨w,q⟩ := dg y hy t
      have e := ih y t z w ⟨F,f,p⟩ ⟨G,g,q⟩
      exact ⟨y,hy,t,by rw [e]; exact q⟩
    · rintro ⟨y,hy,t,p⟩
      obtain ⟨w,q⟩ := df y hy t
      have e := ih y t z w ⟨G,g,p⟩ ⟨F,f,q⟩
      exact ⟨y,hy,t,by rw [e]; exact q⟩

theorem indexed_read (x i : W.X) (a : W.indexed D.val x.val i.val) (j : W.X) :
    j.val ∈ i.val ↔
      ∃ y : W.X, y.val ∈ D.val ∧ W.comparison y.val x.val ∧ W.indexed D.val y.val j.val := by
  obtain ⟨F,f,h⟩ := a
  obtain ⟨d,r⟩ := f x i h
  rw [r j]
  constructor
  · exact fun ⟨y,hy,t,p⟩ => ⟨y,hy,t,F,f,p⟩
  · rintro ⟨y,hy,t,p⟩
    obtain ⟨w,q⟩ := d y hy t
    obtain rfl := W.indexed_unique eq pred y j w p ⟨F,f,q⟩
    exact ⟨y,hy,t,q⟩

/-- Replacement collects both the ordinal candidate and the graph.
The same lemma applies to predecessor sections and the whole domain. -/
theorem index_collect (T : W.X)
    (total : ∀ x : W.X, x.val ∈ T.val → ∃ i : W.X, W.indexed D.val x.val i.val) :
    ∃ V F : W.X,
      (∀ i : W.X, i.val ∈ V.val ↔ ∃ x : W.X, x.val ∈ T.val ∧ W.indexed D.val x.val i.val) ∧
      (∀ x i : W.X, ZFSet.pair i.val x.val ∈ F.val ↔ x.val ∈ T.val ∧ W.indexed D.val x.val i.val) := by
  have a := DF.var.{u} (I := Fin 3)
  obtain ⟨φ,f⟩ := DP.indexed (a 2) (a 1) (a 0)
  obtain ⟨ψ,g⟩ := DP.indexCell (a 2) (a 1) (a 0)
  have r (i x : W.X) : φ.Realize (Fin.cons i (Fin.cons x ![D])) ↔ W.indexed D.val x.val i.val :=
    f W _
  have s (z x : W.X) : ψ.Realize (Fin.cons z (Fin.cons x ![D])) ↔ W.indexCell D.val x.val z.val :=
    g W _
  obtain ⟨V,hV⟩ := W.functional_replacement T ![D] φ (by
    intro x hx
    obtain ⟨i,h⟩ := total x hx
    exact ⟨i,(r i x).mpr h,fun j k => W.indexed_unique eq pred x j i ((r j x).mp k) h⟩)
  obtain ⟨F,hF⟩ := W.functional_replacement T ![D] ψ (by
    intro x hx
    obtain ⟨i,h⟩ := total x hx
    refine ⟨⟨_,W.pair i.prop x.prop⟩,(s _ x).mpr ⟨i,h,rfl⟩,?_⟩
    intro z hz
    obtain ⟨j,k,e⟩ := (s z x).mp hz
    obtain rfl := W.indexed_unique eq pred x j i k h
    exact Subtype.ext e)
  refine ⟨V,F,fun i => (hV i).trans (exists_congr fun x => and_congr_right fun _ => r i x),?_⟩
  intro x i
  let z : W.X := ⟨_,W.pair i.prop x.prop⟩
  refine (hF z).trans ?_
  constructor
  · rintro ⟨y,hy,hy'⟩
    obtain ⟨j,k,e⟩ := (s z y).mp hy'
    obtain ⟨l,m⟩ := ZFSet.pair_inj.mp e
    exact ⟨m.symm ▸ hy,by rw [l,m]; exact k⟩
  · exact fun ⟨h,k⟩ => ⟨x,h,(s z x).mpr ⟨i,k,rfl⟩⟩

/-- A predecessor section suffices for the next index. In particular, the first
index is the empty set and no bound on the order type is needed beforehand. -/
theorem indexed_total (D x : W.X) : ∃ i : W.X, W.indexed D.val x.val i.val := by
  have ord := W.comparison_order eq pred
  induction x using (W.precedes_wellOrder eq pred).wf.induction with
  | h x ih =>
    obtain ⟨φ,f⟩ := DP.comparison (DF.var.{u} (I := Fin 2) 0) (DF.var 1)
    obtain ⟨T,hT⟩ := W.separation D ![x] φ
    have sect (y : W.X) : y.val ∈ T.val ↔ y.val ∈ D.val ∧ W.comparison y.val x.val :=
      (hT y).trans (and_congr_right fun _ => f W (Fin.cons y ![x]))
    have total (y : W.X) (hy : y.val ∈ T.val) := ih y ((sect y).mp hy).2
    obtain ⟨V,F,hV,hF⟩ := W.index_collect eq pred T total
    let G : W.X := ⟨_,W.ins (W.pair V.prop x.prop) F.prop⟩
    have lower (z j : W.X) (hz : z.val ∈ T.val) :
        ZFSet.pair j.val z.val ∈ G.val ↔ W.indexed D.val z.val j.val := by
      have n : z.val ≠ x.val := by
        have t := ((sect z).mp hz).2
        intro e
        rw [e] at t
        exact ord.asymm x.prop x.prop t t
      rw [show G.val = insert (ZFSet.pair V.val x.val) F.val from rfl, mem_insert_iff,
        or_iff_right (fun e => n (ZFSet.pair_inj.mp e).2), hF, and_iff_right hz]
    refine ⟨V,G,?_,mem_insert _ _⟩
    intro y i hi
    have read : (∀ z : W.X, z.val ∈ D.val → W.comparison z.val y.val → z.val ∈ T.val) ∧
        (∀ j : W.X, j.val ∈ i.val ↔
          ∃ z : W.X, z.val ∈ D.val ∧ W.comparison z.val y.val ∧ W.indexed D.val z.val j.val) := by
      rcases mem_insert_iff.mp hi with e|h
      · obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.mp e
        obtain rfl : i = V := Subtype.ext e₁
        obtain rfl : y = x := Subtype.ext e₂
        refine ⟨fun z hz t => (sect z).mpr ⟨hz,t⟩,fun j => (hV j).trans ?_⟩
        exact exists_congr fun z => by rw [sect, and_assoc]
      · obtain ⟨hy,r⟩ := (hF y i).mp h
        exact ⟨fun z hz t => (sect z).mpr
          ⟨hz,ord.chain z.prop y.prop x.prop t ((sect y).mp hy).2⟩,
          W.indexed_read eq pred y i r⟩
    constructor
    · intro z hz t
      have k := read.1 z hz t
      obtain ⟨j,g⟩ := total z k
      exact ⟨j,(lower z j k).mpr g⟩
    · intro j
      exact (read.2 j).trans (exists_congr fun z => and_congr_right fun hz =>
        and_congr_right fun t => (lower z j (read.1 z hz t)).symm)

theorem indexed_inj (x y i : W.X) (hx : x.val ∈ D.val) (hy : y.val ∈ D.val)
    (a : W.indexed D.val x.val i.val) (b : W.indexed D.val y.val i.val) : x = y := by
  apply Subtype.ext
  apply (W.comparison_order eq pred).total x.prop y.prop
  · exact fun t => mem_irrefl _ ((W.indexed_read eq pred y i b i).mpr ⟨x,hx,t,a⟩)
  · exact fun t => mem_irrefl _ ((W.indexed_read eq pred x i a i).mpr ⟨y,hy,t,b⟩)

theorem indexed_transitive (x i : W.X) (a : W.indexed D.val x.val i.val) :
    i.val.IsTransitive := by
  intro j hj k hk
  let v : W.X := ⟨_,W.tr.mem_trans hj i.prop⟩
  let w : W.X := ⟨_,W.tr.mem_trans hk v.prop⟩
  obtain ⟨y,_,t,b⟩ := (W.indexed_read eq pred x i a v).mp hj
  obtain ⟨z,hz,u,c⟩ := (W.indexed_read eq pred y v b w).mp hk
  exact (W.indexed_read eq pred x i a w).mpr
    ⟨z,hz,(W.comparison_order eq pred).chain z.prop y.prop x.prop u t,c⟩

/-- The actual collapsed ordinal is a member of the same relative level.
Ordinal readback therefore bounds it strictly by the height. -/
theorem list_carrier {M : ZFSet.{u}} (P : InternalForcing M) (hc : P.carrier ∈ W.X) :
    ∃ d < W.θ, ∃ e ∈ W.X, Lists P d e := by
  let D : W.X := ⟨_,hc⟩
  obtain ⟨V,F,hV,hF⟩ := W.index_collect eq pred D (fun x _ => W.indexed_total eq pred D x)
  have ord : V.val.IsOrdinal := by
    apply isOrdinal_iff_forall_mem_isTransitive.mpr
    constructor
    · intro i hi j hj
      let v : W.X := ⟨_,W.tr.mem_trans hi V.prop⟩
      let w : W.X := ⟨_,W.tr.mem_trans hj v.prop⟩
      obtain ⟨x,_,a⟩ := (hV v).mp hi
      obtain ⟨y,hy,_,b⟩ := (W.indexed_read eq pred x v a w).mp hj
      exact (hV w).mpr ⟨y,hy,b⟩
    · intro i hi
      let v : W.X := ⟨_,W.tr.mem_trans hi V.prop⟩
      obtain ⟨x,_,a⟩ := (hV v).mp hi
      exact W.indexed_transitive eq pred x v a
  refine ⟨_,W.rank_lt V ord,_,F.prop,?_⟩
  unfold Lists
  rw [ord.toZFSet_rank_eq]
  constructor
  · intro i hi
    let v : W.X := ⟨_,W.tr.mem_trans hi V.prop⟩
    obtain ⟨x,hx,a⟩ := (hV v).mp hi
    refine ⟨⟨x.val,hx⟩,(hF x v).mpr ⟨hx,a⟩,?_⟩
    intro p hp
    let y : W.X := ⟨_,W.tr.mem_trans p.prop hc⟩
    have b := ((hF y v).mp hp).2
    have same := W.indexed_inj (D := D) eq pred y x v p.prop hx b a
    exact Subtype.ext (congrArg (fun z : W.X => z.val) same)
  · intro p
    let x : W.X := ⟨_,W.tr.mem_trans p.prop hc⟩
    obtain ⟨i,a⟩ := W.indexed_total eq pred D x
    exact ⟨i.val,(hV i).mpr ⟨x,p.prop,a⟩,(hF x i).mpr ⟨p.prop,a⟩⟩

end World
end Inner

open CutTemplate

theorem ground_lists {θ δ : Ordinal.{u}} {B M : ZFSet.{u}} {C : ZFSet.{u} → Prop}
    (P : InternalForcing M) (o : Height θ) (h : Points θ B C)
    (hδ : δ < θ) (hB : B ⊆ δ.toZFSet) (hc : P.carrier ∈ levels B θ) :
    ∃ d < θ, ∃ e ∈ levels B θ, Lists P d e :=
  (relativeWorld o h).list_carrier rfl (predicate_mem o hδ hB) P hc

end IU.CardinalFoundation.Survival
