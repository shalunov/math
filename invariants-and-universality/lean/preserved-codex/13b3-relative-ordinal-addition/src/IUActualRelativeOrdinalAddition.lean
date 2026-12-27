import IUActualRelativeCoherentOrder

/-!
# Ordinal addition within one relative level

The external graph below specifies the required literal pairs. Its membership
in X is a conclusion of Replacement in X. The formulas use only the original
two-relation language, with no arithmetic operations in the signature.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal

open FirstOrder FirstOrder.Language
universe u
attribute [local instance] structureOnX

/-- The domain excludes d, even at successor cuts. -/
def addRows (a d : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio d => ZFSet.pair i.val.toZFSet (a + i.val).toZFSet

theorem mem_addRows {a d : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ addRows a d ↔ ∃ i < d, p = ZFSet.pair i.toZFSet (a+i).toZFSet := by
  rw [addRows,ZFSet.mem_range]
  exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.prop,h.symm⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h.symm⟩⟩

theorem pair_mem_addRows {a d i : Ordinal.{u}} {y : ZFSet.{u}} :
    ZFSet.pair i.toZFSet y ∈ addRows a d ↔ i < d ∧ y = (a+i).toZFSet := by
  rw [mem_addRows]
  constructor
  · rintro ⟨j,hj,e⟩
    obtain ⟨u,v⟩ := ZFSet.pair_inj.mp e
    obtain rfl := Ordinal.toZFSet_injective u
    exact ⟨hj,v⟩
  · rintro ⟨hi,rfl⟩
    exact ⟨_,hi,rfl⟩

theorem addRows_zero (a : Ordinal.{u}) : addRows a 0 = ∅ := by
  apply ZFSet.ext
  intro p
  simp only [mem_addRows,ZFSet.notMem_empty,iff_false]
  exact fun ⟨_,h,_⟩ => (not_lt_of_ge bot_le h)

theorem addRows_succ (a d : Ordinal.{u}) :
    addRows a (d+1) = insert (ZFSet.pair d.toZFSet (a+d).toZFSet) (addRows a d) := by
  apply ZFSet.ext
  intro p
  rw [ZFSet.mem_insert_iff,mem_addRows,mem_addRows]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (Order.lt_succ_iff.mp hi).eq_or_lt with rfl | t
    · exact .inl rfl
    · exact .inr ⟨i,t,rfl⟩
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact ⟨d,Order.lt_succ _,rfl⟩
    · exact ⟨i,hi.trans (Order.lt_succ d),rfl⟩

/-- The limit here is a limit of values, not a union of graphs. -/
theorem add_limit_mem {a i : Ordinal.{u}} (hl : Order.IsSuccLimit i) (z : ZFSet.{u}) :
    z ∈ (a+i).toZFSet ↔ ∃ j < i, z ∈ (a+j).toZFSet := by
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨j,hj,h⟩ := (Ordinal.lt_add_iff_of_isSuccLimit hl).mp hu
    exact ⟨j,hj,Ordinal.toZFSet_mem_toZFSet_iff.mpr h⟩
  · rintro ⟨j,hj,hz⟩
    obtain ⟨u,hu,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.lt_add_iff_of_isSuccLimit hl).mpr ⟨j,hj,hu⟩)

namespace World
variable (W : World.{u})

def addStep (h a i y : ZFSet.{u}) : Prop :=
  (i = ∅ ∧ y = a) ∨
  (∃ j v : W.X, j.val ∈ i ∧ i = insert j.val j.val ∧
    ZFSet.pair j.val v.val ∈ h ∧ y = insert v.val v.val) ∨
  (W.limitGuard i ∧ ∀ z : W.X, z.val ∈ y ↔
    ∃ j v : W.X, j.val ∈ i ∧ ZFSet.pair j.val v.val ∈ h ∧ z.val ∈ v.val)

/-- The first universal excludes junk and off-domain pairs. The second
requires exactly the solutions to the recursion at each index. -/
def addHistory (h a d : ZFSet.{u}) : Prop :=
  a.IsOrdinal ∧ d.IsOrdinal ∧
  (∀ p : W.X, p.val ∈ h → ∃ i y : W.X, i.val ∈ d ∧ p.val = ZFSet.pair i.val y.val) ∧
  ∀ i : W.X, i.val ∈ d → ∀ y : W.X,
    ZFSet.pair i.val y.val ∈ h ↔ W.addStep h a i.val y.val

/-- Read the last row of a successor history. The explicit right-input
guard is checked even when a malformed object is supplied. -/
def adds (y a b : ZFSet.{u}) : Prop :=
  b.IsOrdinal ∧ ∃ h : W.X, W.addHistory h.val a (insert b b) ∧ ZFSet.pair b y ∈ h.val

/-- Formula predicate for the Replacement output at index i. -/
def sumPair (p i a : ZFSet.{u}) : Prop :=
  ∃ y : W.X, p = ZFSet.pair i y.val ∧ W.adds y.val a i

end World

namespace DP
variable {I : Type} {h a d i y : Fn.{u} I}

theorem addStep (hh : DF h) (ha : DF a) (hi : DF i) (hy : DF y) :
    DP (I := I) (fun W v => W.addStep (h W v) (a W v) (i W v) (y W v)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have v := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have w := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have zero := (hi.eq DF.zero).and (hy.eq ha)
  have suc := ((x.up.mem hi.up.up).and ((hi.up.up.eq (x.up.ins x.up)).and
    (((x.up.pair v).mem hh.up.up).and (hy.up.up.eq (v.ins v))))).ex.ex
  have member := ((v.up.mem hi.up.up.up).and
    (((v.up.pair w).mem hh.up.up.up).and (x.up.up.mem w))).ex.ex
  have lim := (limitGuard hi).and (((x.mem hy.up).iff member).all)
  exact zero.or (suc.or lim)

theorem addHistory (hh : DF h) (ha : DF a) (hd : DF d) :
    DP (I := I) (fun W v => W.addHistory (h W v) (a W v) (d W v)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have v := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have w := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have pairs := ((x.mem hh.up).imp
    ((v.up.mem hd.up.up.up).and (x.up.up.eq (v.up.pair w))).ex.ex).all
  have rule := (((x.up.pair v).mem hh.up.up).iff (addStep hh.up.up ha.up.up x.up v)).all
  exact (ordinal ha).and ((ordinal hd).and (pairs.and ((x.mem hd.up).imp rule).all))

theorem adds (hy : DF y) (ha : DF a) (hb : DF i) :
    DP (I := I) (fun W v => W.adds (y W v) (a W v) (i W v)) := by
  have g := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (ordinal hb).and ((addHistory g ha.up (hb.ins hb).up).and ((hb.pair hy).up.mem g)).ex

theorem sumPair (hp : DF y) (hi : DF i) (ha : DF a) :
    DP (I := I) (fun W v => W.sumPair (y W v) (i W v) (a W v)) := by
  have v := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((hp.up.eq (hi.up.pair v)).and (adds v ha.up hi.up)).ex

end DP

/-- Arguments in order graph, left summand, exclusive domain. -/
def addHistoryFormula : language.Formula (Fin 3) :=
  (DP.addHistory (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

/-- Arguments in order output, left summand, right summand. -/
def addFormula : language.Formula (Fin 3) :=
  (DP.adds (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

/-- Replacement order is output pair, input index, fixed left summand. -/
def sumPairFormula : language.Formula (Fin 3) :=
  (DP.sumPair (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

namespace World
variable (W : World.{u}) {a b d i : Ordinal.{u}} {h : ZFSet.{u}}

theorem realize_addHistory (g x t : W.X) :
    addHistoryFormula.{u}.Realize ![g,x,t] ↔ W.addHistory g.val x.val t.val :=
  (DP.addHistory (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec W ![g,x,t]

theorem realize_add (y x z : W.X) :
    addFormula.{u}.Realize ![y,x,z] ↔ W.adds y.val x.val z.val :=
  (DP.adds (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec W ![y,x,z]

theorem realize_sumPair (p i x : W.X) :
    sumPairFormula.{u}.Realize (Fin.cons p (Fin.cons i ![x])) ↔ W.sumPair p.val i.val x.val :=
  (DP.sumPair (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec W
    (Fin.cons p (Fin.cons i ![x]))

theorem add_lt (ha : a < W.κ.ord) (hb : b < W.κ.ord) : a+b < W.κ.ord := by
  rw [Cardinal.lt_ord,Ordinal.card_add]
  exact Cardinal.add_lt_of_lt W.inc.aleph0_lt.le (Cardinal.lt_ord.mp ha) (Cardinal.lt_ord.mp hb)

theorem sum_mem (ha : a < W.κ.ord) (hb : b < W.κ.ord) : (a+b).toZFSet ∈ W.X :=
  W.index_mem (W.add_lt ha hb)

/-- The only information used about h is its earlier values, as seen in X. -/
theorem addStep_iff (ha : a < W.κ.ord) (hi : i < W.κ.ord)
    (prev : ∀ j < i, ∀ v : W.X, ZFSet.pair j.toZFSet v.val ∈ h ↔ v.val = (a+j).toZFSet)
    (y : W.X) :
    W.addStep h a.toZFSet i.toZFSet y.val ↔ y.val = (a+i).toZFSet := by
  have lim (hl : Order.IsSuccLimit i) (z : W.X) :
      (∃ j v : W.X, j.val ∈ i.toZFSet ∧ ZFSet.pair j.val v.val ∈ h ∧ z.val ∈ v.val) ↔
        z.val ∈ (a+i).toZFSet := by
    rw [add_limit_mem hl]
    constructor
    · rintro ⟨j,v,hj,p,t⟩
      obtain ⟨k,hk,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← e] at p
      exact ⟨k,hk,(prev k hk v).mp p ▸ t⟩
    · rintro ⟨k,hk,t⟩
      have lt := hk.trans hi
      exact ⟨⟨_,W.index_mem lt⟩,⟨_,W.sum_mem ha lt⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hk,
        (prev k hk _).mpr rfl,t⟩
  constructor
  · rintro (⟨hz,hy⟩ | ⟨j,v,hj,e,p,t⟩ | ⟨hl,u⟩)
    · have e : i = 0 := Ordinal.toZFSet_injective (hz.trans Ordinal.toZFSet_zero.symm)
      rwa [e,add_zero]
    · obtain ⟨k,hk,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r,← Ordinal.toZFSet_add_one] at e
      rw [← r] at p
      rw [t,(prev k hk v).mp p,Ordinal.toZFSet_injective e,← add_assoc,Ordinal.toZFSet_add_one]
    · exact W.ext_in_X y.prop (W.sum_mem ha hi) fun z =>
        (u z).trans (lim ((W.limitGuard_iff hi).mp hl) z)
  · intro e
    rw [e]
    rcases stage_cases i with rfl | ⟨k,rfl⟩ | hl
    · exact .inl ⟨Ordinal.toZFSet_zero,by rw [add_zero]⟩
    · have l : k < k+1 := Order.lt_succ k
      have lt := l.trans hi
      let v : W.X := ⟨_,W.sum_mem ha lt⟩
      refine .inr (.inl ⟨⟨_,W.index_mem lt⟩,v,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,
        Ordinal.toZFSet_add_one k,(prev k l v).mpr rfl,?_⟩)
      rw [← add_assoc]
      exact Ordinal.toZFSet_add_one _
    · exact .inr (.inr ⟨(W.limitGuard_iff hi).mpr hl,fun z => (lim hl z).symm⟩)

/-- Well-founded induction is used to verify the formula, without
introducing an external graph as a parameter of that formula. -/
theorem addHistory_row (ha : a < W.κ.ord) (hd : d < W.κ.ord)
    (t : W.addHistory h a.toZFSet d.toZFSet) :
    ∀ i < d, ∀ y : W.X, ZFSet.pair i.toZFSet y.val ∈ h ↔ y.val = (a+i).toZFSet := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi y
    have lt := hi.trans hd
    have f := t.2.2.2 ⟨_,W.index_mem lt⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi) y
    exact f.trans (W.addStep_iff ha lt (fun j hj => ih j hj (hj.trans hi)) y)

/-- The shape check and transitivity of X make this actual set equality,
including the cases of empty domain and non-pair junk. -/
theorem addHistory_iff (hh : h ∈ W.X) (ha : a < W.κ.ord) (hd : d < W.κ.ord) :
    W.addHistory h a.toZFSet d.toZFSet ↔ h = addRows a d := by
  constructor
  · intro t
    have rows := W.addHistory_row ha hd t
    apply ZFSet.ext
    intro p
    rw [mem_addRows]
    constructor
    · intro hp
      obtain ⟨i,y,hi,e⟩ := t.2.2.1 ⟨_,W.tr.mem_trans hp hh⟩ hp
      change p = ZFSet.pair i.val y.val at e
      obtain ⟨j,hj,r⟩ := Ordinal.mem_toZFSet_iff.mp hi
      rw [← r] at e
      have u := (rows j hj y).mp (e ▸ hp)
      exact ⟨j,hj,e.trans (congrArg (ZFSet.pair j.toZFSet) u)⟩
    · rintro ⟨j,hj,rfl⟩
      exact (rows j hj ⟨_,W.sum_mem ha (hj.trans hd)⟩).mpr rfl
  · rintro rfl
    refine ⟨ZFSet.isOrdinal_toZFSet _,ZFSet.isOrdinal_toZFSet _,?_,?_⟩
    · intro p hp
      obtain ⟨i,hi,e⟩ := mem_addRows.mp hp
      have lt := hi.trans hd
      exact ⟨⟨_,W.index_mem lt⟩,⟨_,W.sum_mem ha lt⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,e⟩
    · intro i hi y
      obtain ⟨k,hk,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
      rw [← e]
      have rows (j : Ordinal.{u}) (hj : j < d) (v : W.X) :
          ZFSet.pair j.toZFSet v.val ∈ addRows a d ↔ v.val = (a+j).toZFSet :=
        pair_mem_addRows.trans (and_iff_right hj)
      exact (rows _ hk y).trans
        (W.addStep_iff ha (hk.trans hd) (fun j hj => rows j (hj.trans hk)) y).symm

theorem addHistoryFormula_iff (g x t : W.X) :
    addHistoryFormula.{u}.Realize ![g,x,t] ↔
      x.val.IsOrdinal ∧ t.val.IsOrdinal ∧ g.val = addRows x.val.rank t.val.rank := by
  rw [W.realize_addHistory]
  have test (hx : x.val.IsOrdinal) (ht : t.val.IsOrdinal) :
      W.addHistory g.val x.val t.val ↔ g.val = addRows x.val.rank t.val.rank := by
    have f := W.addHistory_iff g.prop (W.rank_lt x hx) (W.rank_lt t ht)
    rwa [hx.toZFSet_rank_eq,ht.toZFSet_rank_eq] at f
  exact ⟨fun h => ⟨h.1,h.2.1,(test h.1 h.2.1).mp h⟩,
    fun ⟨hx,ht,e⟩ => (test hx ht).mpr e⟩

/-- Even external keys and values are read literally. -/
theorem addHistoryFormula_rows (g x t : W.X)
    (e : addHistoryFormula.{u}.Realize ![g,x,t]) (p : ZFSet.{u}) :
    p ∈ g.val ↔ ∃ i < t.val.rank, p = ZFSet.pair i.toZFSet (x.val.rank+i).toZFSet := by
  rw [((W.addHistoryFormula_iff g x t).mp e).2.2,mem_addRows]

/-- For bounded ordinal inputs, realization is precisely the external
membership biconditional for every set, without restricting p to X. -/
theorem addHistoryFormula_toZFSet (ha : a < W.κ.ord) (hd : d < W.κ.ord) (g : W.X) :
    addHistoryFormula.{u}.Realize ![g,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hd⟩] ↔
      ∀ p : ZFSet.{u}, p ∈ g.val ↔ ∃ j < d, p = ZFSet.pair j.toZFSet (a+j).toZFSet := by
  refine ((W.realize_addHistory _ _ _).trans (W.addHistory_iff g.prop ha hd)).trans ?_
  constructor
  · intro e p
    rw [e,mem_addRows]
  · intro u
    exact ZFSet.ext fun p => (u p).trans mem_addRows.symm

/-- An internal short history is sufficient for the one-index readout.
The extra row is built with the actual pair and insertion operations of X. -/
theorem adds_of_prior (ha : a < W.κ.ord) (hb : b < W.κ.ord) (prior : addRows a b ∈ W.X) :
    W.adds (a+b).toZFSet a.toZFSet b.toZFSet := by
  have hg : addRows a (b+1) ∈ W.X := by
    rw [addRows_succ]
    exact W.ins (W.pair (W.index_mem hb) (W.sum_mem ha hb)) prior
  refine ⟨ZFSet.isOrdinal_toZFSet _,⟨_,hg⟩,?_,pair_mem_addRows.mpr ⟨Order.lt_succ _,rfl⟩⟩
  rw [← Ordinal.toZFSet_add_one]
  exact (W.addHistory_iff hg ha (W.below_succ hb)).mpr rfl

theorem adds_sound (ha : a < W.κ.ord) (hb : b < W.κ.ord) {y : ZFSet.{u}}
    (h : W.adds y a.toZFSet b.toZFSet) : y = (a+b).toZFSet := by
  obtain ⟨_,g,t,p⟩ := h
  rw [← Ordinal.toZFSet_add_one] at t
  rw [(W.addHistory_iff g.prop ha (W.below_succ hb)).mp t] at p
  exact (pair_mem_addRows.mp p).2

/-- Transfinite induction supplies only shorter histories. Replacement,
with the left summand as its sole parameter, collects the precise pairs. -/
theorem addRows_mem (ha : a < W.κ.ord) (hd : d < W.κ.ord) : addRows a d ∈ W.X := by
  let x : W.X := ⟨_,W.index_mem ha⟩
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    let t : W.X := ⟨_,W.index_mem hd⟩
    have total (i : W.X) (hi : i.val ∈ t.val) :
        ∃! p : W.X, sumPairFormula.{u}.Realize (Fin.cons p (Fin.cons i ![x])) := by
      obtain ⟨j,hj,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
      have lt := hj.trans hd
      have prev := ih j hj lt
      let v : W.X := ⟨_,W.sum_mem ha lt⟩
      refine ⟨⟨_,W.pair i.prop v.prop⟩,(W.realize_sumPair _ i x).mpr ⟨v,rfl,?_⟩,?_⟩
      · rw [← e]
        exact W.adds_of_prior ha lt prev
      · intro p hp
        obtain ⟨y,hy,u⟩ := (W.realize_sumPair p i x).mp hp
        rw [← e] at u
        exact Subtype.ext (hy.trans (congrArg (ZFSet.pair i.val) (W.adds_sound ha lt u)))
    obtain ⟨s,hs⟩ := W.H.functional_replacement W.inc W.good W.bound W.small t
      (m := 1) ![x] sumPairFormula.{u} total
    have eq : s.val = addRows a d := by
      apply ZFSet.ext
      intro p
      rw [mem_addRows]
      constructor
      · intro hp
        let z : W.X := ⟨_,W.tr.mem_trans hp s.prop⟩
        obtain ⟨i,hi,g⟩ := (hs z).mp hp
        obtain ⟨j,hj,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
        obtain ⟨v,hv,u⟩ := (W.realize_sumPair z i x).mp g
        rw [← e] at hv u
        exact ⟨j,hj,hv.trans (congrArg (ZFSet.pair j.toZFSet) (W.adds_sound ha (hj.trans hd) u))⟩
      · rintro ⟨j,hj,rfl⟩
        have lt := hj.trans hd
        let i : W.X := ⟨_,W.index_mem lt⟩
        let v : W.X := ⟨_,W.sum_mem ha lt⟩
        let z : W.X := ⟨_,W.pair i.prop v.prop⟩
        exact (hs z).mpr ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,
          (W.realize_sumPair z i x).mpr ⟨v,rfl,W.adds_of_prior ha lt (ih j hj lt)⟩⟩
    exact eq ▸ s.prop

/-- On arbitrary objects, existence and uniqueness are equivalent to
the two input guards. The empty history is allowed when the cut is zero. -/
theorem unique_addHistory (x t : W.X) :
    (∃! g : W.X, addHistoryFormula.{u}.Realize ![g,x,t]) ↔
      x.val.IsOrdinal ∧ t.val.IsOrdinal := by
  constructor
  · rintro ⟨g,h,_⟩
    obtain ⟨hx,ht,_⟩ := (W.addHistoryFormula_iff g x t).mp h
    exact ⟨hx,ht⟩
  · rintro ⟨hx,ht⟩
    have mem := W.addRows_mem (W.rank_lt x hx) (W.rank_lt t ht)
    exact ⟨⟨_,mem⟩,(W.addHistoryFormula_iff _ x t).mpr ⟨hx,ht,rfl⟩,
      fun g h => Subtype.ext ((W.addHistoryFormula_iff g x t).mp h).2.2⟩

theorem bounded_addHistory (ha : a < W.κ.ord) (hd : d < W.κ.ord) :
    ∃! g : W.X, addHistoryFormula.{u}.Realize
      ![g,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hd⟩] ∧
      ∀ p : ZFSet.{u}, p ∈ g.val ↔ ∃ j < d, p = ZFSet.pair j.toZFSet (a+j).toZFSet := by
  have m := W.addRows_mem ha hd
  refine ⟨⟨_,m⟩,⟨(W.addHistoryFormula_toZFSet ha hd _).mpr (fun _ => mem_addRows),
    fun _ => mem_addRows⟩,?_⟩
  rintro g ⟨_,t⟩
  exact Subtype.ext (ZFSet.ext fun p => (t p).trans mem_addRows.symm)

theorem adds_iff (ha : a < W.κ.ord) (hb : b < W.κ.ord) (y : ZFSet.{u}) :
    W.adds y a.toZFSet b.toZFSet ↔ y = (a+b).toZFSet := by
  refine ⟨W.adds_sound ha hb,?_⟩
  rintro rfl
  exact W.adds_of_prior ha hb (W.addRows_mem ha hb)

/-- Output-first definition of ordinal addition in the original structure.
Both inputs are tested for ordinality, and the output is forced exactly. -/
theorem addFormula_iff (y x z : W.X) :
    addFormula.{u}.Realize ![y,x,z] ↔
      x.val.IsOrdinal ∧ z.val.IsOrdinal ∧ y.val = (x.val.rank + z.val.rank).toZFSet := by
  rw [W.realize_add]
  have test (hx : x.val.IsOrdinal) (hz : z.val.IsOrdinal) :
      W.adds y.val x.val z.val ↔ y.val = (x.val.rank + z.val.rank).toZFSet := by
    have f := W.adds_iff (W.rank_lt x hx) (W.rank_lt z hz) y.val
    rwa [hx.toZFSet_rank_eq,hz.toZFSet_rank_eq] at f
  constructor
  · intro h
    obtain ⟨_,g,_⟩ := h.2
    exact ⟨g.1,h.1,(test g.1 h.1).mp h⟩
  · rintro ⟨hx,hz,e⟩
    exact (test hx hz).mpr e

theorem addFormula_toZFSet (ha : a < W.κ.ord) (hb : b < W.κ.ord) (y : W.X) :
    addFormula.{u}.Realize ![y,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hb⟩] ↔
      y.val = (a+b).toZFSet :=
  (W.realize_add _ _ _).trans (W.adds_iff ha hb y.val)

theorem unique_add (x z : W.X) :
    (∃! y : W.X, addFormula.{u}.Realize ![y,x,z]) ↔ x.val.IsOrdinal ∧ z.val.IsOrdinal := by
  constructor
  · rintro ⟨y,t,_⟩
    obtain ⟨hx,hz,_⟩ := (W.addFormula_iff y x z).mp t
    exact ⟨hx,hz⟩
  · rintro ⟨hx,hz⟩
    have m := W.sum_mem (W.rank_lt x hx) (W.rank_lt z hz)
    exact ⟨⟨_,m⟩,(W.addFormula_iff _ x z).mpr ⟨hx,hz,rfl⟩,
      fun y t => Subtype.ext ((W.addFormula_iff y x z).mp t).2.2⟩

end World
end IU.CardinalFoundation.Relative.Internal
