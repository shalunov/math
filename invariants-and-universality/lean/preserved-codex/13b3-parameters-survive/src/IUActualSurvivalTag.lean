import IUActualSurvivalHistory
import IUActualRelativeOrdinalAddition

/-!
# Shifted ordinal tracks in a transitive model

The ordinal addition graph is exactly Relative.Internal.addRows.
The original finite recursion test is generalized to an arbitrary
ordinal height closed under addition. The shifted track and the
inverse image each use one separation with this internal graph.
-/
noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Inner
open FirstOrder FirstOrder.Language Relative
open Relative.Internal (addRows mem_addRows pair_mem_addRows addRows_succ add_limit_mem)
universe u
attribute [local instance] structureOnX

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

/-- Replacement order is output pair, input index, fixed left summand. -/
def sumPairFormula : language.Formula (Fin 3) :=
  (DP.sumPair (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

namespace World
variable (W : World.{u})

theorem realize_sumPair (p i x : W.X) :
    sumPairFormula.{u}.Realize (Fin.cons p (Fin.cons i ![x])) ↔ W.sumPair p.val i.val x.val :=
  (DP.sumPair (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec W
    (Fin.cons p (Fin.cons i ![x]))

theorem ext_in_X {x y : ZFSet.{u}} (hx : x ∈ W.X) (hy : y ∈ W.X)
    (t : ∀ z : W.X, z.val ∈ x ↔ z.val ∈ y) : x = y := by
  apply ZFSet.ext
  intro z
  exact ⟨fun h => (t ⟨_,W.tr.mem_trans h hx⟩).mp h,
    fun h => (t ⟨_,W.tr.mem_trans h hy⟩).mpr h⟩

variable (add : ∀ a < W.θ, ∀ b < W.θ, a+b < W.θ) {a b d i : Ordinal.{u}} {h : ZFSet.{u}}
include add

theorem sum_mem (ha : a < W.θ) (hb : b < W.θ) : (a+b).toZFSet ∈ W.X :=
  W.index_mem (add _ ha _ hb)

/-- The only information used about h is its earlier values, as seen in X. -/
theorem addStep_iff (ha : a < W.θ) (hi : i < W.θ)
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
      exact ⟨⟨_,W.index_mem lt⟩,⟨_,W.sum_mem add ha lt⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hk,
        (prev k hk _).mpr rfl,t⟩
  constructor
  · rintro (⟨hz,hy⟩ | ⟨j,v,hj,e,p,t⟩ | ⟨hl,u⟩)
    · have e : i = 0 := Ordinal.toZFSet_injective (hz.trans Ordinal.toZFSet_zero.symm)
      rwa [e,add_zero]
    · obtain ⟨k,hk,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r,← Ordinal.toZFSet_add_one] at e
      rw [← r] at p
      rw [t,(prev k hk v).mp p,Ordinal.toZFSet_injective e,← add_assoc,Ordinal.toZFSet_add_one]
    · exact W.ext_in_X y.prop (W.sum_mem add ha hi) fun z =>
        (u z).trans (lim ((W.limitGuard_iff hi).mp hl) z)
  · intro e
    rw [e]
    rcases Relative.Internal.World.stage_cases i with rfl | ⟨k,rfl⟩ | hl
    · exact .inl ⟨Ordinal.toZFSet_zero,by rw [add_zero]⟩
    · have l : k < k+1 := Order.lt_succ k
      have lt := l.trans hi
      let v : W.X := ⟨_,W.sum_mem add ha lt⟩
      refine .inr (.inl ⟨⟨_,W.index_mem lt⟩,v,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,
        Ordinal.toZFSet_add_one k,(prev k l v).mpr rfl,?_⟩)
      rw [← add_assoc]
      exact Ordinal.toZFSet_add_one _
    · exact .inr (.inr ⟨(W.limitGuard_iff hi).mpr hl,fun z => (lim hl z).symm⟩)

/-- Well-founded induction is used to verify the formula, without
introducing an external graph as a parameter of that formula. -/
theorem addHistory_row (ha : a < W.θ) (hd : d < W.θ)
    (t : W.addHistory h a.toZFSet d.toZFSet) :
    ∀ i < d, ∀ y : W.X, ZFSet.pair i.toZFSet y.val ∈ h ↔ y.val = (a+i).toZFSet := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi y
    have lt := hi.trans hd
    have f := t.2.2.2 ⟨_,W.index_mem lt⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi) y
    exact f.trans (W.addStep_iff add ha lt (fun j hj => ih j hj (hj.trans hi)) y)

/-- The shape check and transitivity of X make this actual set equality,
including the cases of empty domain and non-pair junk. -/
theorem addHistory_iff (hh : h ∈ W.X) (ha : a < W.θ) (hd : d < W.θ) :
    W.addHistory h a.toZFSet d.toZFSet ↔ h = addRows a d := by
  constructor
  · intro t
    have rows := W.addHistory_row add ha hd t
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
      exact (rows j hj ⟨_,W.sum_mem add ha (hj.trans hd)⟩).mpr rfl
  · rintro rfl
    refine ⟨ZFSet.isOrdinal_toZFSet _,ZFSet.isOrdinal_toZFSet _,?_,?_⟩
    · intro p hp
      obtain ⟨i,hi,e⟩ := mem_addRows.mp hp
      have lt := hi.trans hd
      exact ⟨⟨_,W.index_mem lt⟩,⟨_,W.sum_mem add ha lt⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,e⟩
    · intro i hi y
      obtain ⟨k,hk,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
      rw [← e]
      have rows (j : Ordinal.{u}) (hj : j < d) (v : W.X) :
          ZFSet.pair j.toZFSet v.val ∈ addRows a d ↔ v.val = (a+j).toZFSet :=
        pair_mem_addRows.trans (and_iff_right hj)
      exact (rows _ hk y).trans
        (W.addStep_iff add ha (hk.trans hd) (fun j hj => rows j (hj.trans hk)) y).symm

/-- An internal short history is sufficient for the one-index readout.
The extra row is built with the actual pair and insertion operations of X. -/
theorem adds_of_prior (ha : a < W.θ) (hb : b < W.θ) (prior : addRows a b ∈ W.X) :
    W.adds (a+b).toZFSet a.toZFSet b.toZFSet := by
  have hg : addRows a (b+1) ∈ W.X := by
    rw [addRows_succ]
    exact W.ins (W.pair (W.index_mem hb) (W.sum_mem add ha hb)) prior
  refine ⟨ZFSet.isOrdinal_toZFSet _,⟨_,hg⟩,?_,pair_mem_addRows.mpr ⟨Order.lt_succ _,rfl⟩⟩
  rw [← Ordinal.toZFSet_add_one]
  exact (W.addHistory_iff add hg ha (W.below_succ hb)).mpr rfl

theorem adds_sound (ha : a < W.θ) (hb : b < W.θ) {y : ZFSet.{u}}
    (h : W.adds y a.toZFSet b.toZFSet) : y = (a+b).toZFSet := by
  obtain ⟨_,g,t,p⟩ := h
  rw [← Ordinal.toZFSet_add_one] at t
  rw [(W.addHistory_iff add g.prop ha (W.below_succ hb)).mp t] at p
  exact (pair_mem_addRows.mp p).2

/-- Transfinite induction supplies only shorter histories. Replacement,
with the left summand as its sole parameter, collects the precise pairs. -/
theorem addRows_mem (ha : a < W.θ) (hd : d < W.θ) : addRows a d ∈ W.X := by
  let x : W.X := ⟨_,W.index_mem ha⟩
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    let t : W.X := ⟨_,W.index_mem hd⟩
    have total (i : W.X) (hi : i.val ∈ t.val) :
        ∃! p : W.X, sumPairFormula.{u}.Realize (Fin.cons p (Fin.cons i ![x])) := by
      obtain ⟨j,hj,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
      have lt := hj.trans hd
      have prev := ih j hj lt
      let v : W.X := ⟨_,W.sum_mem add ha lt⟩
      refine ⟨⟨_,W.pair i.prop v.prop⟩,(W.realize_sumPair _ i x).mpr ⟨v,rfl,?_⟩,?_⟩
      · rw [← e]
        exact W.adds_of_prior add ha lt prev
      · intro p hp
        obtain ⟨y,hy,u⟩ := (W.realize_sumPair p i x).mp hp
        rw [← e] at u
        exact Subtype.ext (hy.trans (congrArg (ZFSet.pair i.val) (W.adds_sound add ha lt u)))
    obtain ⟨s,hs⟩ := W.functional_replacement t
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
        exact ⟨j,hj,hv.trans (congrArg (ZFSet.pair j.toZFSet) (W.adds_sound add ha (hj.trans hd) u))⟩
      · rintro ⟨j,hj,rfl⟩
        have lt := hj.trans hd
        let i : W.X := ⟨_,W.index_mem lt⟩
        let v : W.X := ⟨_,W.sum_mem add ha lt⟩
        let z : W.X := ⟨_,W.pair i.prop v.prop⟩
        exact (hs z).mpr ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,
          (W.realize_sumPair z i x).mpr ⟨v,rfl,W.adds_of_prior add ha lt (ih j hj lt)⟩⟩
    exact eq ▸ s.prop

end World

/-- Place exactly the coordinates of T below d in the interval [δ,δ+d). -/
def suffix (δ d : Ordinal.{u}) (T : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ i < d, i.toZFSet ∈ T ∧ z = (δ+i).toZFSet) (δ+d).toZFSet

theorem mem_suffix {δ d : Ordinal.{u}} {T z : ZFSet.{u}} :
    z ∈ suffix δ d T ↔ ∃ i < d, i.toZFSet ∈ T ∧ z = (δ+i).toZFSet := by
  rw [suffix,ZFSet.mem_sep]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,hi,_,rfl⟩ := h
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((add_lt_add_iff_left δ).mpr hi)

theorem suffix_read {δ d i : Ordinal.{u}} {T : ZFSet.{u}} :
    (δ+i).toZFSet ∈ suffix δ d T ↔ i < d ∧ i.toZFSet ∈ T := by
  rw [mem_suffix]
  constructor
  · rintro ⟨j,hj,h,e⟩
    obtain rfl := add_left_cancel (Ordinal.toZFSet_injective e)
    exact ⟨hj,h⟩
  · rintro ⟨hi,h⟩
    exact ⟨i,hi,h,rfl⟩

theorem suffix_disjoint {δ d : Ordinal.{u}} {T z : ZFSet.{u}} (h : z ∈ suffix δ d T) :
    z ∉ δ.toZFSet := by
  obtain ⟨i,_,_,rfl⟩ := mem_suffix.mp h
  exact fun g => (not_lt_of_ge le_self_add) (Ordinal.toZFSet_mem_toZFSet_iff.mp g)

/-- The parameters for both tests are the addition graph and the set
of selected coordinates on the opposite side of the graph. -/
theorem DP.suffixTest :
    DP.{u} (I := Fin 3) (fun W v => ∃ x : W.X, x.val ∈ (v 2).val ∧
      ZFSet.pair x.val (v 0).val ∈ (v 1).val) := by
  have x := DF.var.{u} (I := Fin 3 ⊕ Fin 1) (.inr 0)
  exact ((x.mem (DF.var 2).up).and ((x.pair (DF.var 0).up).mem (DF.var 1).up)).ex

theorem DP.unsuffixTest :
    DP.{u} (I := Fin 3) (fun W v => ∃ x : W.X, x.val ∈ (v 2).val ∧
      ZFSet.pair (v 0).val x.val ∈ (v 1).val) := by
  have x := DF.var.{u} (I := Fin 3 ⊕ Fin 1) (.inr 0)
  exact ((x.mem (DF.var 2).up).and (((DF.var 0).up.pair x).mem (DF.var 1).up)).ex

namespace World
variable (W : World.{u}) (add : ∀ a < W.θ, ∀ b < W.θ, a+b < W.θ)
  {δ d : Ordinal.{u}} {T Y : ZFSet.{u}}
include add

/-- No support assumption on T is needed to encode its restriction to d. -/
theorem suffix_mem (hδ : δ < W.θ) (hd : d < W.θ) (hT : T ∈ W.X) :
    suffix δ d T ∈ W.X := by
  let g : W.X := ⟨_,W.addRows_mem add hδ hd⟩
  let t : W.X := ⟨_,hT⟩
  obtain ⟨φ,test⟩ := DP.suffixTest.{u}
  obtain ⟨s,hs⟩ := W.separation ⟨_,W.sum_mem add hδ hd⟩ (m := 2) ![g,t] φ
  have eq : s.val = suffix δ d T := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let v : W.X := ⟨_,W.tr.mem_trans hz s.prop⟩
      obtain ⟨x,hx,q⟩ := (test W ![v,g,t]).mp ((hs v).mp hz).2
      obtain ⟨i,hi,e⟩ := mem_addRows.mp (show ZFSet.pair x.val z ∈ addRows δ d from q)
      obtain ⟨l,r⟩ := ZFSet.pair_inj.mp e
      exact mem_suffix.mpr ⟨i,hi,l ▸ (show x.val ∈ T from hx),r⟩
    · intro hz
      obtain ⟨i,hi,hx,rfl⟩ := mem_suffix.mp hz
      let v : W.X := ⟨_,W.sum_mem add hδ (hi.trans hd)⟩
      refine (hs v).mpr ⟨(ZFSet.mem_sep.mp hz).1,(test W ![v,g,t]).mpr ?_⟩
      exact ⟨⟨_,W.tr.mem_trans hx hT⟩,hx,pair_mem_addRows.mpr ⟨hi,rfl⟩⟩
  exact eq ▸ s.prop

/-- The bits of Y outside the indicated interval are unrestricted. -/
theorem unsuffix_mem (hδ : δ < W.θ) (hd : d < W.θ) (hY : Y ∈ W.X)
    (hT : T ⊆ d.toZFSet)
    (read : ∀ i < d, (δ+i).toZFSet ∈ Y ↔ i.toZFSet ∈ T) : T ∈ W.X := by
  let g : W.X := ⟨_,W.addRows_mem add hδ hd⟩
  let y : W.X := ⟨_,hY⟩
  obtain ⟨φ,test⟩ := DP.unsuffixTest.{u}
  obtain ⟨s,hs⟩ := W.separation ⟨_,W.index_mem hd⟩ (m := 2) ![g,y] φ
  have eq : s.val = T := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let v : W.X := ⟨_,W.tr.mem_trans hz s.prop⟩
      obtain ⟨x,hx,q⟩ := (test W ![v,g,y]).mp ((hs v).mp hz).2
      obtain ⟨i,hi,e⟩ := mem_addRows.mp (show ZFSet.pair z x.val ∈ addRows δ d from q)
      obtain ⟨l,r⟩ := ZFSet.pair_inj.mp e
      rw [l]
      exact (read i hi).mp (r ▸ (show x.val ∈ Y from hx))
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hT hz)
      let v : W.X := ⟨_,W.index_mem (hi.trans hd)⟩
      have hx := (read i hi).mpr hz
      refine (hs v).mpr ⟨hT hz,(test W ![v,g,y]).mpr ?_⟩
      exact ⟨⟨_,W.tr.mem_trans hx hY⟩,hx,pair_mem_addRows.mpr ⟨hi,rfl⟩⟩
  exact eq ▸ s.prop

end World
end Inner
end IU.CardinalFoundation.Survival
