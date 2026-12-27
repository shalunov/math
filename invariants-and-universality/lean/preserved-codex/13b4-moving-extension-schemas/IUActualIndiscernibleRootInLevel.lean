import IUActualRelativeTrackWidth

/-!
# The original rooted ordinal track inside its own relative level

A local certificate for a row of the collapse need not be total. Requiring
both directions of the predecessor equation with witnesses makes the
condition stable under unions. Collection and separation in the actual
upper structure then give a certificate at each index. Membership induction
identifies its value with the original set, including at the marked root.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Inside Mark Presentation
universe u
attribute [local instance] structureOnX

namespace World
variable (W : World.{u})

def Rows (R g : ZFSet.{u}) : Prop :=
  ∀ i y : W.X, ZFSet.pair i.val y.val ∈ g →
    (∀ j : W.X, ZFSet.pair j.val i.val ∈ R →
      ∃ z : W.X, ZFSet.pair j.val z.val ∈ g ∧ z.val ∈ y.val) ∧
    (∀ z : W.X, z.val ∈ y.val →
      ∃ j : W.X, ZFSet.pair j.val i.val ∈ R ∧ ZFSet.pair j.val z.val ∈ g)

def RowAt (R i y : ZFSet.{u}) : Prop :=
  ∃ g : W.X, W.Rows R g.val ∧ ZFSet.pair i y ∈ g.val

end World

namespace DP
variable {I : Type} {R g i y : Fn.{u} I}

theorem rows (hr : DF R) (hg : DF g) :
    DP (I := I) (fun W v => W.Rows (R W v) (g W v)) := by
  have a := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have c := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have d := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have fwd := (((c.pair a.up.up).mem hr.up.up.up).imp
    ((((c.up.pair d).mem hg.up.up.up.up).and (d.mem b.up.up)).ex)).all
  have rev := ((c.mem b.up).imp ((((d.pair a.up.up.up).mem hr.up.up.up.up).and
    ((d.pair c.up).mem hg.up.up.up.up)).ex)).all
  exact (((a.up.pair b).mem hg.up.up).imp (fwd.and rev)).all.all

theorem rowAt (hr : DF R) (hi : DF i) (hy : DF y) :
    DP (I := I) (fun W v => W.RowAt (R W v) (i W v) (y W v)) := by
  have a := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((rows hr.up a).and ((hi.up.pair hy.up).mem a)).ex

end DP

namespace World
variable (W : World.{u})

private theorem second_bound {a b g : ZFSet.{u}} (h : ZFSet.pair a b ∈ g) :
    b ∈ ZFSet.sUnion (ZFSet.sUnion g) := by
  have p : ({a,b} : ZFSet) ∈ ZFSet.pair a b := ZFSet.mem_pair.mpr (.inr rfl)
  exact ZFSet.mem_sUnion.mpr ⟨_,ZFSet.mem_sUnion.mpr ⟨_,h,p⟩,ZFSet.mem_pair.mpr (.inr rfl)⟩

/-- One actual set of certificates suffices for all predecessors, also
when there are no predecessors. -/
theorem gatherRows (R d i : W.X)
    (domain : ∀ j : W.X, ZFSet.pair j.val i.val ∈ R.val → j.val ∈ d.val)
    (prior : ∀ j : W.X, ZFSet.pair j.val i.val ∈ R.val → ∃ z : W.X, W.RowAt R.val j.val z.val) :
    ∃ g : W.X, W.Rows R.val g.val ∧ ∀ j : W.X, ZFSet.pair j.val i.val ∈ R.val →
      ∃ z : W.X, ZFSet.pair j.val z.val ∈ g.val := by
  have a := DF.var.{u} (I := Fin 4) 0
  have b := DF.var.{u} (I := Fin 4) 1
  have c := DF.var.{u} (I := Fin 4) 2
  have u := DF.var.{u} (I := Fin 4) 3
  have z := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inr 0)
  obtain ⟨φ,hφ⟩ := (DP.rows c a).and (((b.pair u).mem c).imp
    (((b.up.pair z).mem a.up).ex))
  have spec (g j : W.X) : φ.Realize (Fin.cons g (Fin.cons j ![R,i])) ↔
      W.Rows R.val g.val ∧ (ZFSet.pair j.val i.val ∈ R.val →
        ∃ z : W.X, ZFSet.pair j.val z.val ∈ g.val) := hφ W _
  have total (j : W.X) (_ : j.val ∈ d.val) :
      ∃ g : W.X, φ.Realize (Fin.cons g (Fin.cons j ![R,i])) := by
    by_cases e : ZFSet.pair j.val i.val ∈ R.val
    · obtain ⟨z,g,hg,t⟩ := prior j e
      exact ⟨g,(spec g j).mpr ⟨hg,fun _ => ⟨z,t⟩⟩⟩
    · exact ⟨⟨∅,W.empty⟩,(spec _ j).mpr
        ⟨fun _ _ h => (ZFSet.notMem_empty _ h).elim,fun he => (e he).elim⟩⟩
  obtain ⟨_,_,s,hs,cover⟩ :=
    W.H.bounded_collection W.inc W.good W.bound W.small d ![R,i] φ total
  refine ⟨⟨_,W.big s.property⟩,?_,?_⟩
  · intro k y hk
    obtain ⟨g,hg,h⟩ := ZFSet.mem_sUnion.mp hk
    let v : W.X := ⟨g,W.tr.mem_trans hg s.property⟩
    obtain ⟨j,_,hj⟩ := ((hs v).mp hg).2
    obtain ⟨l,r⟩ := ((spec v j).mp hj).1 k y h
    constructor
    · intro j e
      obtain ⟨z,t,hz⟩ := l j e
      exact ⟨z,ZFSet.mem_sUnion.mpr ⟨g,hg,t⟩,hz⟩
    · intro z hz
      obtain ⟨j,e,t⟩ := r z hz
      exact ⟨j,e,ZFSet.mem_sUnion.mpr ⟨g,hg,t⟩⟩
  · intro j e
    obtain ⟨g,hg,t⟩ := cover j (domain j e)
    obtain ⟨z,hz⟩ := ((spec g j).mp t).2 e
    exact ⟨z,ZFSet.mem_sUnion.mpr ⟨g.val,hg,hz⟩⟩

theorem extendRows (R d i : W.X)
    (domain : ∀ j : W.X, ZFSet.pair j.val i.val ∈ R.val → j.val ∈ d.val)
    (prior : ∀ j : W.X, ZFSet.pair j.val i.val ∈ R.val → ∃ z : W.X, W.RowAt R.val j.val z.val) :
    ∃ y : W.X, W.RowAt R.val i.val y.val := by
  obtain ⟨g,hg,cover⟩ := W.gatherRows R d i domain prior
  have j := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inr 0)
  have var := fun k => DF.var.{u} (I := Fin 4) k
  obtain ⟨φ,hφ⟩ := ((((j.pair (var 2).up).mem (var 1).up).and
    ((j.pair (var 0).up).mem (var 3).up)).ex)
  obtain ⟨y,hy⟩ := W.H.separation W.inc W.good W.bound W.small
    ⟨_,W.big (W.big g.property)⟩ ![R,i,g] φ
  have spec (z : W.X) : z.val ∈ y.val ↔
      ∃ j : W.X, ZFSet.pair j.val i.val ∈ R.val ∧ ZFSet.pair j.val z.val ∈ g.val := by
    refine (hy z).trans ((and_congr_right fun _ => hφ W (Fin.cons z ![R,i,g])).trans ?_)
    exact and_iff_right_of_imp fun ⟨_,_,h⟩ => second_bound h
  refine ⟨y,⟨_,W.ins (W.pair i.property y.property) g.property⟩,?_,ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
  intro k w h
  rcases ZFSet.mem_insert_iff.mp h with e|e
  · obtain ⟨hk,hw⟩ := ZFSet.pair_inj.mp e
    have ek := Subtype.ext hk
    have ew := Subtype.ext hw
    subst k w
    constructor
    · intro l edge
      obtain ⟨z,hz⟩ := cover l edge
      exact ⟨z,ZFSet.mem_insert_iff.mpr (.inr hz),(spec z).mpr ⟨l,edge,hz⟩⟩
    · intro z hz
      obtain ⟨l,edge,hz⟩ := (spec z).mp hz
      exact ⟨l,edge,ZFSet.mem_insert_iff.mpr (.inr hz)⟩
  · obtain ⟨l,r⟩ := hg k w e
    constructor
    · intro j edge
      obtain ⟨z,hz,t⟩ := l j edge
      exact ⟨z,ZFSet.mem_insert_iff.mpr (.inr hz),t⟩
    · intro z hz
      obtain ⟨j,edge,hz⟩ := r z hz
      exact ⟨j,edge,ZFSet.mem_insert_iff.mpr (.inr hz)⟩

variable {γ : Ordinal.{u}} {T : ZFSet.{u}}
  (e : γ.ToType ≃ ↥T) (D : γ.ToType → γ.ToType → Prop)
  (ht : T.IsTransitive) (he : ∀ i j, D i j ↔ (e i).val ∈ (e j).val)

include ht he in
theorem rows_truth (hd : γ.toZFSet ∈ W.X) (hR : ordRelation D ∈ W.X) (i : γ.ToType) :
    (e i).val ∈ W.X ∧ ∀ y : W.X,
      W.RowAt (ordRelation D) (i : Ordinal).toZFSet y.val ↔ y.val = (e i).val := by
  let R : W.X := ⟨_,hR⟩
  let a (k : γ.ToType) : W.X :=
    ⟨_,W.tr.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr k.toOrd.property) hd⟩
  have wf := InvImage.wf (fun k : γ.ToType => (e k).val) ZFSet.mem_wf
  induction i using wf.induction with
  | h i ih =>
    have dom (j : W.X) (t : ZFSet.pair j.val (a i).val ∈ R.val) : j.val ∈ γ.toZFSet :=
      (ZFSet.pair_mem_prod.mp (ordRelation_subset D t)).1
    have get (j : W.X) (t : ZFSet.pair j.val (a i).val ∈ R.val) :
        ∃ k : γ.ToType, j = a k ∧ (e k).val ∈ (e i).val := by
      obtain ⟨k,hk⟩ := ZFSet.mem_range.mp
        (show j.val ∈ ZFSet.range (fun k : γ.ToType => (k : Ordinal).toZFSet) by
          rw [ord_domain]; exact dom j t)
      have eq : j = a k := Subtype.ext hk.symm
      subst j
      exact ⟨k,rfl,(he k i).mp ((pair_mem_ordRelation D k i).mp t)⟩
    have sound (y : W.X) (hy : W.RowAt R.val (a i).val y.val) : y.val = (e i).val := by
      obtain ⟨g,hg,t⟩ := hy
      obtain ⟨l,r⟩ := hg (a i) y t
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        let w : W.X := ⟨z,W.tr.mem_trans hz y.property⟩
        obtain ⟨j,tj,hj⟩ := r w hz
        obtain ⟨k,rfl,hk⟩ := get j tj
        have eq : z = (e k).val := ((ih k hk).2 w).mp ⟨g,hg,hj⟩
        exact eq.symm ▸ hk
      · intro hz
        obtain ⟨k,hk⟩ := e.surjective ⟨z,ht.mem_trans hz (e i).property⟩
        have ek : (e k).val = z := congrArg Subtype.val hk
        have tz : (e k).val ∈ (e i).val := ek.symm ▸ hz
        obtain ⟨w,hw,hwy⟩ := l (a k) ((pair_mem_ordRelation D k i).mpr ((he k i).mpr tz))
        have eq := (((ih k tz).2 w).mp ⟨g,hg,hw⟩).trans ek
        exact eq ▸ hwy
    obtain ⟨y,hy⟩ := W.extendRows R ⟨_,hd⟩ (a i) dom (by
      intro j t
      obtain ⟨k,rfl,hk⟩ := get j t
      exact ⟨⟨_,(ih k hk).1⟩,((ih k hk).2 _).mpr rfl⟩)
    have eq := sound y hy
    exact ⟨eq ▸ y.property,fun z => ⟨sound z,fun hz =>
      (show z = y from Subtype.ext (hz.trans eq.symm)).symm ▸ hy⟩⟩

end World

/-- The single predicate determines a graph and a root address.
Read one locally certified value at that address. -/
def RootRead : Pr.{u} (Fin 1) := fun W v =>
  ∃ t R i : W.X, t.val = W.A ∧ singleTrackFormula.{u}.Realize ![t,R,i] ∧
    W.RowAt R.val i.val (v 0).val

theorem rootRead_def : DP RootRead.{u} := by
  let I := ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1
  let t : I := .inl (.inl (.inr 0))
  let R : I := .inl (.inr 0)
  let i : I := .inr 0
  let y : I := .inl (.inl (.inl 0))
  have read : DP.{u} (I := I) (fun _ v =>
      singleTrackFormula.{u}.Realize ![v t,v R,v i]) := by
    refine ⟨singleTrackFormula.{u}.relabel ![t,R,i],fun W v => ?_⟩
    rw [Formula.realize_relabel]
    have eq : v ∘ ![t,R,i] = ![v t,v R,v i] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl
    rw [eq]
  have f := DF.var.{u} (I := I)
  exact (((f t).eq DF.pred).and (read.and (DP.rowAt (f R) (f i) (f y)))).ex.ex.ex

def readRoot : language.Formula (Fin 1) := rootRead_def.{u}.choose

/-- Definability uses no ordinal parameters. The object named at the
distinguished index is the actual set, with its full transitive closure. -/
theorem World.rootInLevel (W : World.{u}) {γ : Ordinal.{u}} {T : ZFSet.{u}}
    (e : γ.ToType ≃ ↥T) (D : γ.ToType → γ.ToType → Prop) (r : γ.ToType)
    (ht : T.IsTransitive) (he : ∀ i j, D i j ↔ (e i).val ∈ (e j).val)
    (hA : W.A = ordinalTrack D r) :
    (∀ i, (e i).val ∈ W.X) ∧
    ∀ y : W.X, readRoot.{u}.Realize ![y] ↔ y.val = (e r).val := by
  let t : W.X := ⟨_,W.pred⟩
  obtain ⟨_,hd,hR,hi,_,_,spec,_⟩ := W.read_singleTrack D r (t := t) hA
  have rows := W.rows_truth e D ht he hd hR
  refine ⟨fun i => (rows i).1,fun y => (rootRead_def.{u}.choose_spec W ![y]).trans ?_⟩
  constructor
  · rintro ⟨b,R,i,hb,h,hrow⟩
    have eq : b = t := Subtype.ext hb
    subst b
    obtain ⟨eR,ei⟩ := (spec R i).mp h
    rw [eR,ei] at hrow
    exact ((rows r).2 y).mp hrow
  · intro hy
    exact ⟨t,⟨_,hR⟩,⟨_,hi⟩,rfl,(spec _ _).mpr ⟨rfl,rfl⟩,((rows r).2 y).mpr hy⟩

end IU.CardinalFoundation.Relative.Internal
