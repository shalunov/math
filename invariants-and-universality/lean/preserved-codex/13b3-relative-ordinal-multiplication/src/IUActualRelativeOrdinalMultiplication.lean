import IUActualRelativeOrdinalAddition

/-!
# Bounded ordinal multiplication on the relative level

Every successor clause calls the retained addition formula on the same
structure, in the order (new value, previous value, fixed left factor).
The bounded graph uses all ordinals strictly below its specified cut.
All histories used by the readout are sets of the single ambient X.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal

open FirstOrder FirstOrder.Language
universe u
attribute [local instance] structureOnX

/-- The domain excludes d, even at successor cuts. -/
def mulRows (a d : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio d => ZFSet.pair i.val.toZFSet (a * i.val).toZFSet

theorem mem_mulRows {a d : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ mulRows a d ↔ ∃ i < d, p = ZFSet.pair i.toZFSet (a*i).toZFSet := by
  rw [mulRows,ZFSet.mem_range]
  exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.prop,h.symm⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h.symm⟩⟩

theorem pair_mem_mulRows {a d i : Ordinal.{u}} {y : ZFSet.{u}} :
    ZFSet.pair i.toZFSet y ∈ mulRows a d ↔ i < d ∧ y = (a*i).toZFSet := by
  rw [mem_mulRows]
  constructor
  · rintro ⟨j,hj,e⟩
    obtain ⟨u,v⟩ := ZFSet.pair_inj.mp e
    obtain rfl := Ordinal.toZFSet_injective u
    exact ⟨hj,v⟩
  · rintro ⟨hi,rfl⟩
    exact ⟨_,hi,rfl⟩

/-- Every nonempty domain has the zero index with the empty value. -/
theorem mulRows_first (a : Ordinal.{u}) {d : Ordinal.{u}} (hd : 0 < d) (y : ZFSet.{u}) :
    ZFSet.pair ∅ y ∈ mulRows a d ↔ y = ∅ := by
  have h := (pair_mem_mulRows (a := a) (d := d) (i := 0) (y := y)).trans (and_iff_right hd)
  rwa [mul_zero,Ordinal.toZFSet_zero] at h

theorem mulRows_zero (a : Ordinal.{u}) : mulRows a 0 = ∅ := by
  apply ZFSet.ext
  intro p
  simp only [mem_mulRows,ZFSet.notMem_empty,iff_false]
  exact fun ⟨_,h,_⟩ => (not_lt_of_ge bot_le h)

theorem mulRows_succ (a d : Ordinal.{u}) :
    mulRows a (d+1) = insert (ZFSet.pair d.toZFSet (a*d).toZFSet) (mulRows a d) := by
  apply ZFSet.ext
  intro p
  rw [ZFSet.mem_insert_iff,mem_mulRows,mem_mulRows]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (Order.lt_succ_iff.mp hi).eq_or_lt with rfl | t
    · exact .inl rfl
    · exact .inr ⟨i,t,rfl⟩
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact ⟨d,Order.lt_succ _,rfl⟩
    · exact ⟨i,hi.trans (Order.lt_succ d),rfl⟩

/-- At nonzero limits the output is the union of the values, including when a = 0. -/
theorem mul_limit_mem {a i : Ordinal.{u}} (hl : Order.IsSuccLimit i) (z : ZFSet.{u}) :
    z ∈ (a*i).toZFSet ↔ ∃ j < i, z ∈ (a*j).toZFSet := by
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨j,hj,h⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit hl).mp hu
    exact ⟨j,hj,Ordinal.toZFSet_mem_toZFSet_iff.mpr h⟩
  · rintro ⟨j,hj,hz⟩
    obtain ⟨u,hu,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.lt_mul_iff_of_isSuccLimit hl).mpr ⟨j,hj,hu⟩)

namespace World
variable (W : World.{u})

/-- The witness supplies the three actual arguments of the fixed addition
formula. Equality ties each argument to the corresponding recursive datum. -/
def productNext (y v a : ZFSet.{u}) : Prop :=
  ∃ w : Fin 3 → ↥W.X, (w 0).val = y ∧ (w 1).val = v ∧ (w 2).val = a ∧
    addFormula.{u}.Realize w

def mulStep (h a i y : ZFSet.{u}) : Prop :=
  (i = ∅ ∧ y = ∅) ∨
  (∃ j v : W.X, j.val ∈ i ∧ i = insert j.val j.val ∧
    ZFSet.pair j.val v.val ∈ h ∧ W.productNext y v.val a) ∨
  (W.limitGuard i ∧ ∀ z : W.X, z.val ∈ y ↔
    ∃ j v : W.X, j.val ∈ i ∧ ZFSet.pair j.val v.val ∈ h ∧ z.val ∈ v.val)

/-- The first universal excludes junk and off-domain pairs. The second
requires exactly the solutions to the recursion at each index. -/
def mulHistory (h a d : ZFSet.{u}) : Prop :=
  a.IsOrdinal ∧ d.IsOrdinal ∧
  (∀ p : W.X, p.val ∈ h → ∃ i y : W.X, i.val ∈ d ∧ p.val = ZFSet.pair i.val y.val) ∧
  ∀ i : W.X, i.val ∈ d → ∀ y : W.X,
    ZFSet.pair i.val y.val ∈ h ↔ W.mulStep h a i.val y.val

/-- Read the last row of a successor history. The explicit right-input
guard is checked even when a malformed object is supplied. -/
def multiplies (y a b : ZFSet.{u}) : Prop :=
  b.IsOrdinal ∧ ∃ h : W.X, W.mulHistory h.val a (insert b b) ∧ ZFSet.pair b y ∈ h.val

/-- Formula predicate for the Replacement output at index i. -/
def productPair (p i a : ZFSet.{u}) : Prop :=
  ∃ y : W.X, p = ZFSet.pair i y.val ∧ W.multiplies y.val a i

end World

namespace DP
variable {I : Type} {h a d i y : Fn.{u} I}

/-- Capture-free insertion of the actual retained formula, with the
three arguments bound together in the extended context. -/
theorem productNext (hy : DF y) (hv : DF i) (ha : DF a) :
    DP (I := I) (fun W v => W.productNext (y W v) (i W v) (a W v)) := by
  have call : DP.{u} (I := I ⊕ Fin 3) (fun _ v => addFormula.{u}.Realize (v ∘ Sum.inr)) := by
    refine ⟨addFormula.{u}.relabel Sum.inr,fun W v => ?_⟩
    rw [Formula.realize_relabel]
  have z (n : Fin 3) := DF.var.{u} (I := I ⊕ Fin 3) (.inr n)
  have p := (z 0).eq (hy.re (Sum.inl (β := Fin 3)))
  have q := (z 1).eq (hv.re (Sum.inl (β := Fin 3)))
  have r := (z 2).eq (ha.re (Sum.inl (β := Fin 3)))
  exact (p.and (q.and (r.and call))).exs

theorem mulStep (hh : DF h) (ha : DF a) (hi : DF i) (hy : DF y) :
    DP (I := I) (fun W v => W.mulStep (h W v) (a W v) (i W v) (y W v)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have v := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have w := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have zero := (hi.eq DF.zero).and (hy.eq DF.zero)
  have suc := ((x.up.mem hi.up.up).and ((hi.up.up.eq (x.up.ins x.up)).and
    (((x.up.pair v).mem hh.up.up).and (productNext hy.up.up v ha.up.up)))).ex.ex
  have member := ((v.up.mem hi.up.up.up).and
    (((v.up.pair w).mem hh.up.up.up).and (x.up.up.mem w))).ex.ex
  have lim := (limitGuard hi).and (((x.mem hy.up).iff member).all)
  exact zero.or (suc.or lim)

theorem mulHistory (hh : DF h) (ha : DF a) (hd : DF d) :
    DP (I := I) (fun W v => W.mulHistory (h W v) (a W v) (d W v)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have v := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have w := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have pairs := ((x.mem hh.up).imp
    ((v.up.mem hd.up.up.up).and (x.up.up.eq (v.up.pair w))).ex.ex).all
  have rule := (((x.up.pair v).mem hh.up.up).iff (mulStep hh.up.up ha.up.up x.up v)).all
  exact (ordinal ha).and ((ordinal hd).and (pairs.and ((x.mem hd.up).imp rule).all))

theorem multiplies (hy : DF y) (ha : DF a) (hb : DF i) :
    DP (I := I) (fun W v => W.multiplies (y W v) (a W v) (i W v)) := by
  have g := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (ordinal hb).and ((mulHistory g ha.up (hb.ins hb).up).and ((hb.pair hy).up.mem g)).ex

theorem productPair (hp : DF y) (hi : DF i) (ha : DF a) :
    DP (I := I) (fun W v => W.productPair (y W v) (i W v) (a W v)) := by
  have v := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((hp.up.eq (hi.up.pair v)).and (multiplies v ha.up hi.up)).ex

end DP

/-- Arguments in order graph, left factor, exclusive domain. -/
def mulHistoryFormula : language.Formula (Fin 3) :=
  (DP.mulHistory (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

/-- Arguments in order output, left factor, right factor. -/
def mulFormula : language.Formula (Fin 3) :=
  (DP.multiplies (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

/-- Replacement order is output pair, input index, fixed left factor. -/
def productPairFormula : language.Formula (Fin 3) :=
  (DP.productPair (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

namespace World
variable (W : World.{u}) {a b d i : Ordinal.{u}} {h : ZFSet.{u}}

theorem realize_mulHistory (g x t : W.X) :
    mulHistoryFormula.{u}.Realize ![g,x,t] ↔ W.mulHistory g.val x.val t.val :=
  (DP.mulHistory (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec W ![g,x,t]

theorem realize_mul (y x z : W.X) :
    mulFormula.{u}.Realize ![y,x,z] ↔ W.multiplies y.val x.val z.val :=
  (DP.multiplies (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec W ![y,x,z]

theorem realize_productPair (p i x : W.X) :
    productPairFormula.{u}.Realize (Fin.cons p (Fin.cons i ![x])) ↔ W.productPair p.val i.val x.val :=
  (DP.productPair (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec W
    (Fin.cons p (Fin.cons i ![x]))

theorem mul_lt (ha : a < W.κ.ord) (hb : b < W.κ.ord) : a*b < W.κ.ord := by
  rw [Cardinal.lt_ord,Ordinal.card_mul]
  exact Cardinal.mul_lt_of_lt W.inc.aleph0_lt.le (Cardinal.lt_ord.mp ha) (Cardinal.lt_ord.mp hb)

theorem product_mem (ha : a < W.κ.ord) (hb : b < W.κ.ord) : (a*b).toZFSet ∈ W.X :=
  W.index_mem (W.mul_lt ha hb)

/-- The successor test is the original addition interpreter on X.
The order of summands matters for ordinals. -/
theorem productNext_iff (ha : a < W.κ.ord) (hj : i < W.κ.ord) (y : W.X) :
    W.productNext y.val (a*i).toZFSet a.toZFSet ↔ y.val = (a*(i+1)).toZFSet := by
  have test (z v x : W.X) (hv : v.val = (a*i).toZFSet) (hx : x.val = a.toZFSet) :
      addFormula.{u}.Realize ![z,v,x] ↔ z.val = (a*(i+1)).toZFSet := by
    rw [W.addFormula_iff,hv,hx,Ordinal.rank_toZFSet,Ordinal.rank_toZFSet,
      and_iff_right (ZFSet.isOrdinal_toZFSet _),and_iff_right (ZFSet.isOrdinal_toZFSet _),
      mul_add_one]
  constructor
  · rintro ⟨w,e,hv,hx,t⟩
    have eq : w = ![w 0,w 1,w 2] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl
    exact e.symm.trans ((test (w 0) (w 1) (w 2) hv hx).mp (by rw [← eq]; exact t))
  · intro e
    let v : W.X := ⟨_,W.product_mem ha hj⟩
    let x : W.X := ⟨_,W.index_mem ha⟩
    exact ⟨![y,v,x],rfl,rfl,rfl,(test y v x rfl rfl).mpr e⟩

/-- The only information used about h is its earlier values, as seen in X. -/
theorem mulStep_iff (ha : a < W.κ.ord) (hi : i < W.κ.ord)
    (prev : ∀ j < i, ∀ v : W.X, ZFSet.pair j.toZFSet v.val ∈ h ↔ v.val = (a*j).toZFSet)
    (y : W.X) :
    W.mulStep h a.toZFSet i.toZFSet y.val ↔ y.val = (a*i).toZFSet := by
  have lim (hl : Order.IsSuccLimit i) (z : W.X) :
      (∃ j v : W.X, j.val ∈ i.toZFSet ∧ ZFSet.pair j.val v.val ∈ h ∧ z.val ∈ v.val) ↔
        z.val ∈ (a*i).toZFSet := by
    rw [mul_limit_mem hl]
    constructor
    · rintro ⟨j,v,hj,p,t⟩
      obtain ⟨k,hk,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← e] at p
      exact ⟨k,hk,(prev k hk v).mp p ▸ t⟩
    · rintro ⟨k,hk,t⟩
      have lt := hk.trans hi
      exact ⟨⟨_,W.index_mem lt⟩,⟨_,W.product_mem ha lt⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hk,
        (prev k hk _).mpr rfl,t⟩
  constructor
  · rintro (⟨hz,hy⟩ | ⟨j,v,hj,e,p,t⟩ | ⟨hl,u⟩)
    · have e : i = 0 := Ordinal.toZFSet_injective (hz.trans Ordinal.toZFSet_zero.symm)
      rw [e,mul_zero,Ordinal.toZFSet_zero,hy]
    · obtain ⟨k,hk,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r,← Ordinal.toZFSet_add_one] at e
      rw [← r] at p
      rw [(prev k hk v).mp p] at t
      rw [Ordinal.toZFSet_injective e]
      exact (W.productNext_iff ha (hk.trans hi) y).mp t
    · exact W.ext_in_X y.prop (W.product_mem ha hi) fun z =>
        (u z).trans (lim ((W.limitGuard_iff hi).mp hl) z)
  · intro e
    rw [e]
    rcases stage_cases i with rfl | ⟨k,rfl⟩ | hl
    · exact .inl ⟨Ordinal.toZFSet_zero,by rw [mul_zero,Ordinal.toZFSet_zero]⟩
    · have l : k < k+1 := Order.lt_succ k
      have lt := l.trans hi
      let v : W.X := ⟨_,W.product_mem ha lt⟩
      refine .inr (.inl ⟨⟨_,W.index_mem lt⟩,v,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,
        Ordinal.toZFSet_add_one k,(prev k l v).mpr rfl,?_⟩)
      exact (W.productNext_iff ha lt ⟨_,W.product_mem ha hi⟩).mpr rfl
    · exact .inr (.inr ⟨(W.limitGuard_iff hi).mpr hl,fun z => (lim hl z).symm⟩)

/-- Well-founded induction is used to verify the formula, without
introducing an external graph as a parameter of that formula. -/
theorem mulHistory_row (ha : a < W.κ.ord) (hd : d < W.κ.ord)
    (t : W.mulHistory h a.toZFSet d.toZFSet) :
    ∀ i < d, ∀ y : W.X, ZFSet.pair i.toZFSet y.val ∈ h ↔ y.val = (a*i).toZFSet := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi y
    have lt := hi.trans hd
    have f := t.2.2.2 ⟨_,W.index_mem lt⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi) y
    exact f.trans (W.mulStep_iff ha lt (fun j hj => ih j hj (hj.trans hi)) y)

/-- The shape check and transitivity of X make this actual set equality,
including the cases of empty domain and non-pair junk. -/
theorem mulHistory_iff (hh : h ∈ W.X) (ha : a < W.κ.ord) (hd : d < W.κ.ord) :
    W.mulHistory h a.toZFSet d.toZFSet ↔ h = mulRows a d := by
  constructor
  · intro t
    have rows := W.mulHistory_row ha hd t
    apply ZFSet.ext
    intro p
    rw [mem_mulRows]
    constructor
    · intro hp
      obtain ⟨i,y,hi,e⟩ := t.2.2.1 ⟨_,W.tr.mem_trans hp hh⟩ hp
      change p = ZFSet.pair i.val y.val at e
      obtain ⟨j,hj,r⟩ := Ordinal.mem_toZFSet_iff.mp hi
      rw [← r] at e
      have u := (rows j hj y).mp (e ▸ hp)
      exact ⟨j,hj,e.trans (congrArg (ZFSet.pair j.toZFSet) u)⟩
    · rintro ⟨j,hj,rfl⟩
      exact (rows j hj ⟨_,W.product_mem ha (hj.trans hd)⟩).mpr rfl
  · rintro rfl
    refine ⟨ZFSet.isOrdinal_toZFSet _,ZFSet.isOrdinal_toZFSet _,?_,?_⟩
    · intro p hp
      obtain ⟨i,hi,e⟩ := mem_mulRows.mp hp
      have lt := hi.trans hd
      exact ⟨⟨_,W.index_mem lt⟩,⟨_,W.product_mem ha lt⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,e⟩
    · intro i hi y
      obtain ⟨k,hk,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
      rw [← e]
      have rows (j : Ordinal.{u}) (hj : j < d) (v : W.X) :
          ZFSet.pair j.toZFSet v.val ∈ mulRows a d ↔ v.val = (a*j).toZFSet :=
        pair_mem_mulRows.trans (and_iff_right hj)
      exact (rows _ hk y).trans
        (W.mulStep_iff ha (hk.trans hd) (fun j hj => rows j (hj.trans hk)) y).symm

theorem mulHistoryFormula_iff (g x t : W.X) :
    mulHistoryFormula.{u}.Realize ![g,x,t] ↔
      x.val.IsOrdinal ∧ t.val.IsOrdinal ∧ g.val = mulRows x.val.rank t.val.rank := by
  rw [W.realize_mulHistory]
  have test (hx : x.val.IsOrdinal) (ht : t.val.IsOrdinal) :
      W.mulHistory g.val x.val t.val ↔ g.val = mulRows x.val.rank t.val.rank := by
    have f := W.mulHistory_iff g.prop (W.rank_lt x hx) (W.rank_lt t ht)
    rwa [hx.toZFSet_rank_eq,ht.toZFSet_rank_eq] at f
  exact ⟨fun h => ⟨h.1,h.2.1,(test h.1 h.2.1).mp h⟩,
    fun ⟨hx,ht,e⟩ => (test hx ht).mpr e⟩

/-- Even external keys and values are read literally. -/
theorem mulHistoryFormula_rows (g x t : W.X)
    (e : mulHistoryFormula.{u}.Realize ![g,x,t]) (p : ZFSet.{u}) :
    p ∈ g.val ↔ ∃ i < t.val.rank, p = ZFSet.pair i.toZFSet (x.val.rank*i).toZFSet := by
  rw [((W.mulHistoryFormula_iff g x t).mp e).2.2,mem_mulRows]

/-- For bounded ordinal inputs, realization is precisely the external
membership biconditional for every set, without restricting p to X. -/
theorem mulHistoryFormula_toZFSet (ha : a < W.κ.ord) (hd : d < W.κ.ord) (g : W.X) :
    mulHistoryFormula.{u}.Realize ![g,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hd⟩] ↔
      ∀ p : ZFSet.{u}, p ∈ g.val ↔ ∃ j < d, p = ZFSet.pair j.toZFSet (a*j).toZFSet := by
  refine ((W.realize_mulHistory _ _ _).trans (W.mulHistory_iff g.prop ha hd)).trans ?_
  constructor
  · intro e p
    rw [e,mem_mulRows]
  · intro u
    exact ZFSet.ext fun p => (u p).trans mem_mulRows.symm

/-- Unrestricted pair readback under one fixed realized history. -/
theorem mulHistoryFormula_pair (ha : a < W.κ.ord) (hd : d < W.κ.ord) (g : W.X)
    (t : mulHistoryFormula.{u}.Realize ![g,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hd⟩])
    (i : Ordinal.{u}) (y : ZFSet.{u}) :
    ZFSet.pair i.toZFSet y ∈ g.val ↔ i < d ∧ y = (a*i).toZFSet := by
  have e := (W.mulHistory_iff g.prop ha hd).mp ((W.realize_mulHistory _ _ _).mp t)
  rw [e,pair_mem_mulRows]

theorem mulHistoryFormula_empty (ha : a < W.κ.ord) (g : W.X) :
    mulHistoryFormula.{u}.Realize ![g,⟨_,W.index_mem ha⟩,⟨∅,W.empty⟩] ↔ g.val = ∅ := by
  have h0 : (0 : Ordinal.{u}) < W.κ.ord := lt_of_le_of_lt bot_le W.small
  have e := W.mulHistory_iff g.prop ha h0
  rw [Ordinal.toZFSet_zero,mulRows_zero] at e
  exact (W.realize_mulHistory _ _ _).trans e

theorem mulHistoryFormula_first (ha : a < W.κ.ord) (hd : d < W.κ.ord) (g : W.X)
    (t : mulHistoryFormula.{u}.Realize ![g,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hd⟩])
    (pos : 0 < d) (y : ZFSet.{u}) : ZFSet.pair ∅ y ∈ g.val ↔ y = ∅ := by
  have e := (W.mulHistory_iff g.prop ha hd).mp ((W.realize_mulHistory _ _ _).mp t)
  rw [e,mulRows_first a pos]

/-- The next row reads addition in its ordinal order, previous product
first, fixed factor second. -/
theorem mulHistoryFormula_succ (ha : a < W.κ.ord) (hd : d < W.κ.ord) (g : W.X)
    (t : mulHistoryFormula.{u}.Realize ![g,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hd⟩])
    (hi : i+1 < d) (v y : W.X) (hv : ZFSet.pair i.toZFSet v.val ∈ g.val) :
    ZFSet.pair (i+1).toZFSet y.val ∈ g.val ↔
      addFormula.{u}.Realize ![y,v,⟨_,W.index_mem ha⟩] := by
  have e := ((W.mulHistoryFormula_pair ha hd g t i v.val).mp hv).2
  have hp := W.mul_lt ha (((Order.lt_succ i).trans hi).trans hd)
  have ev : v = (⟨_,W.index_mem hp⟩ : W.X) :=
    Subtype.ext e
  rw [W.mulHistoryFormula_pair ha hd g t,and_iff_right hi,ev,
    W.addFormula_toZFSet hp ha,mul_add_one]

/-- Limit readback uses the actual values of rows below i. The test is
extensional over all z and does not require a positive left factor. -/
theorem mulHistoryFormula_limit (ha : a < W.κ.ord) (hd : d < W.κ.ord) (g : W.X)
    (t : mulHistoryFormula.{u}.Realize ![g,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hd⟩])
    (hi : i < d) (hl : Order.IsSuccLimit i) (y : ZFSet.{u}) :
    ZFSet.pair i.toZFSet y ∈ g.val ↔
      ∀ z : ZFSet.{u}, z ∈ y ↔ ∃ j < i, ∃ v : W.X, ZFSet.pair j.toZFSet v.val ∈ g.val ∧ z ∈ v.val := by
  have row := W.mulHistoryFormula_pair ha hd g t
  have eq (z : ZFSet.{u}) : z ∈ (a*i).toZFSet ↔
      ∃ j < i, ∃ v : W.X, ZFSet.pair j.toZFSet v.val ∈ g.val ∧ z ∈ v.val := by
    rw [mul_limit_mem hl]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    have h := hj.trans hi
    constructor
    · exact fun hz => ⟨⟨_,W.product_mem ha (h.trans hd)⟩,(row _ _).mpr ⟨h,rfl⟩,hz⟩
    · rintro ⟨v,hv,hz⟩
      exact ((row _ _).mp hv).2 ▸ hz
  rw [row,and_iff_right hi]
  exact ⟨fun e z => by rw [e,eq z],fun f => ZFSet.ext fun z => (f z).trans (eq z).symm⟩

/-- An internal short history is sufficient for the one-index readout.
The extra row is built with the actual pair and insertion operations of X. -/
theorem multiplies_of_prior (ha : a < W.κ.ord) (hb : b < W.κ.ord) (prior : mulRows a b ∈ W.X) :
    W.multiplies (a*b).toZFSet a.toZFSet b.toZFSet := by
  have hg : mulRows a (b+1) ∈ W.X := by
    rw [mulRows_succ]
    exact W.ins (W.pair (W.index_mem hb) (W.product_mem ha hb)) prior
  refine ⟨ZFSet.isOrdinal_toZFSet _,⟨_,hg⟩,?_,pair_mem_mulRows.mpr ⟨Order.lt_succ _,rfl⟩⟩
  rw [← Ordinal.toZFSet_add_one]
  exact (W.mulHistory_iff hg ha (W.below_succ hb)).mpr rfl

theorem multiplies_sound (ha : a < W.κ.ord) (hb : b < W.κ.ord) {y : ZFSet.{u}}
    (h : W.multiplies y a.toZFSet b.toZFSet) : y = (a*b).toZFSet := by
  obtain ⟨_,g,t,p⟩ := h
  rw [← Ordinal.toZFSet_add_one] at t
  rw [(W.mulHistory_iff g.prop ha (W.below_succ hb)).mp t] at p
  exact (pair_mem_mulRows.mp p).2

/-- Transfinite induction supplies only shorter histories. Replacement,
with the left factor as its sole parameter, collects the precise pairs. -/
theorem mulRows_mem (ha : a < W.κ.ord) (hd : d < W.κ.ord) : mulRows a d ∈ W.X := by
  let x : W.X := ⟨_,W.index_mem ha⟩
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    let t : W.X := ⟨_,W.index_mem hd⟩
    have total (i : W.X) (hi : i.val ∈ t.val) :
        ∃! p : W.X, productPairFormula.{u}.Realize (Fin.cons p (Fin.cons i ![x])) := by
      obtain ⟨j,hj,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
      have lt := hj.trans hd
      have prev := ih j hj lt
      let v : W.X := ⟨_,W.product_mem ha lt⟩
      refine ⟨⟨_,W.pair i.prop v.prop⟩,(W.realize_productPair _ i x).mpr ⟨v,rfl,?_⟩,?_⟩
      · rw [← e]
        exact W.multiplies_of_prior ha lt prev
      · intro p hp
        obtain ⟨y,hy,u⟩ := (W.realize_productPair p i x).mp hp
        rw [← e] at u
        exact Subtype.ext (hy.trans (congrArg (ZFSet.pair i.val) (W.multiplies_sound ha lt u)))
    obtain ⟨s,hs⟩ := W.H.functional_replacement W.inc W.good W.bound W.small t
      (m := 1) ![x] productPairFormula.{u} total
    have eq : s.val = mulRows a d := by
      apply ZFSet.ext
      intro p
      rw [mem_mulRows]
      constructor
      · intro hp
        let z : W.X := ⟨_,W.tr.mem_trans hp s.prop⟩
        obtain ⟨i,hi,g⟩ := (hs z).mp hp
        obtain ⟨j,hj,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
        obtain ⟨v,hv,u⟩ := (W.realize_productPair z i x).mp g
        rw [← e] at hv u
        exact ⟨j,hj,hv.trans (congrArg (ZFSet.pair j.toZFSet) (W.multiplies_sound ha (hj.trans hd) u))⟩
      · rintro ⟨j,hj,rfl⟩
        have lt := hj.trans hd
        let i : W.X := ⟨_,W.index_mem lt⟩
        let v : W.X := ⟨_,W.product_mem ha lt⟩
        let z : W.X := ⟨_,W.pair i.prop v.prop⟩
        exact (hs z).mpr ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,
          (W.realize_productPair z i x).mpr ⟨v,rfl,W.multiplies_of_prior ha lt (ih j hj lt)⟩⟩
    exact eq ▸ s.prop

/-- On arbitrary objects, existence and uniqueness are equivalent to
the two input guards. The empty history is allowed when the cut is zero. -/
theorem unique_mulHistory (x t : W.X) :
    (∃! g : W.X, mulHistoryFormula.{u}.Realize ![g,x,t]) ↔
      x.val.IsOrdinal ∧ t.val.IsOrdinal := by
  constructor
  · rintro ⟨g,h,_⟩
    obtain ⟨hx,ht,_⟩ := (W.mulHistoryFormula_iff g x t).mp h
    exact ⟨hx,ht⟩
  · rintro ⟨hx,ht⟩
    have mem := W.mulRows_mem (W.rank_lt x hx) (W.rank_lt t ht)
    exact ⟨⟨_,mem⟩,(W.mulHistoryFormula_iff _ x t).mpr ⟨hx,ht,rfl⟩,
      fun g h => Subtype.ext ((W.mulHistoryFormula_iff g x t).mp h).2.2⟩

theorem bounded_mulHistory (ha : a < W.κ.ord) (hd : d < W.κ.ord) :
    ∃! g : W.X, mulHistoryFormula.{u}.Realize
      ![g,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hd⟩] ∧
      ∀ p : ZFSet.{u}, p ∈ g.val ↔ ∃ j < d, p = ZFSet.pair j.toZFSet (a*j).toZFSet := by
  have m := W.mulRows_mem ha hd
  refine ⟨⟨_,m⟩,⟨(W.mulHistoryFormula_toZFSet ha hd _).mpr (fun _ => mem_mulRows),
    fun _ => mem_mulRows⟩,?_⟩
  rintro g ⟨_,t⟩
  exact Subtype.ext (ZFSet.ext fun p => (t p).trans mem_mulRows.symm)

theorem multiplies_iff (ha : a < W.κ.ord) (hb : b < W.κ.ord) (y : ZFSet.{u}) :
    W.multiplies y a.toZFSet b.toZFSet ↔ y = (a*b).toZFSet := by
  refine ⟨W.multiplies_sound ha hb,?_⟩
  rintro rfl
  exact W.multiplies_of_prior ha hb (W.mulRows_mem ha hb)

/-- Output-first definition of ordinal multiplication in the original structure.
Both inputs are tested for ordinality, and the output is forced exactly. -/
theorem mulFormula_iff (y x z : W.X) :
    mulFormula.{u}.Realize ![y,x,z] ↔
      x.val.IsOrdinal ∧ z.val.IsOrdinal ∧ y.val = (x.val.rank * z.val.rank).toZFSet := by
  rw [W.realize_mul]
  have test (hx : x.val.IsOrdinal) (hz : z.val.IsOrdinal) :
      W.multiplies y.val x.val z.val ↔ y.val = (x.val.rank * z.val.rank).toZFSet := by
    have f := W.multiplies_iff (W.rank_lt x hx) (W.rank_lt z hz) y.val
    rwa [hx.toZFSet_rank_eq,hz.toZFSet_rank_eq] at f
  constructor
  · intro h
    obtain ⟨_,g,_⟩ := h.2
    exact ⟨g.1,h.1,(test g.1 h.1).mp h⟩
  · rintro ⟨hx,hz,e⟩
    exact (test hx hz).mpr e

theorem mulFormula_toZFSet (ha : a < W.κ.ord) (hb : b < W.κ.ord) (y : W.X) :
    mulFormula.{u}.Realize ![y,⟨_,W.index_mem ha⟩,⟨_,W.index_mem hb⟩] ↔
      y.val = (a*b).toZFSet :=
  (W.realize_mul _ _ _).trans (W.multiplies_iff ha hb y.val)

theorem unique_mul (x z : W.X) :
    (∃! y : W.X, mulFormula.{u}.Realize ![y,x,z]) ↔ x.val.IsOrdinal ∧ z.val.IsOrdinal := by
  constructor
  · rintro ⟨y,t,_⟩
    obtain ⟨hx,hz,_⟩ := (W.mulFormula_iff y x z).mp t
    exact ⟨hx,hz⟩
  · rintro ⟨hx,hz⟩
    have m := W.product_mem (W.rank_lt x hx) (W.rank_lt z hz)
    exact ⟨⟨_,m⟩,(W.mulFormula_iff _ x z).mpr ⟨hx,hz,rfl⟩,
      fun y t => Subtype.ext ((W.mulFormula_iff y x z).mp t).2.2⟩

end World
end IU.CardinalFoundation.Relative.Internal
