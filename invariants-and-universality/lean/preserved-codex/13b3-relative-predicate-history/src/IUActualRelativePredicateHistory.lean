import IUActualRelativeDefFamily

/-!
# Bounded histories for an independent predicate

The interpreting model remains W.X with predicate W.A. The parameter P
is an arbitrary element of W.X. The history on d lists exactly the rows
with index in d. Soundness uses the supplied graph for all smaller values.
Existence uses Replacement for terminal pairs and Separation for the range.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language
universe u
attribute [local instance] structureOnX

namespace World
variable (W : World.{u})

/-- The successor test is the three-variable Def family formula in X.
At a limit the quantifier over indices is restricted to the current cut. -/
def stepFor (h i : ZFSet.{u}) (y P : W.X) : Prop :=
  (i = ∅ ∧ y.val = ∅) ∨
  (∃ j v : W.X, j.val ∈ i ∧ i = insert j.val j.val ∧
    ZFSet.pair j.val v.val ∈ h ∧ relativeDefFamilyFormula.{u}.Realize ![y,v,P]) ∨
  (W.limitGuard i ∧ ∀ z : W.X, z.val ∈ y.val ↔
    ∃ j v : W.X, j.val ∈ i ∧ ZFSet.pair j.val v.val ∈ h ∧ z.val ∈ v.val)

/-- The first clause on entries excludes junk and off-domain rows.
The second requires a single value at every index, even at limit cuts. -/
def certificateFor (h d : ZFSet.{u}) (P : W.X) : Prop :=
  d.IsOrdinal ∧
  (∀ r : W.X, r.val ∈ h → ∃ i y : W.X, i.val ∈ d ∧ r.val = ZFSet.pair i.val y.val) ∧
  ∀ i : W.X, i.val ∈ d → ∃ y : W.X,
    (∀ z : W.X, ZFSet.pair i.val z.val ∈ h ↔ z.val = y.val) ∧ W.stepFor h i.val y P

def terminalCertFor (p i : ZFSet.{u}) (P : W.X) : Prop :=
  i.IsOrdinal ∧ ∃ g y : W.X, W.certificateFor g.val (insert i i) P ∧
    p = ZFSet.pair i y.val ∧ p ∈ g.val

end World

namespace DP
variable {I : Type} {h d i : Fn.{u} I}

theorem stepFor (hh : DF h) (hi : DF i) (y p : I) :
    DP (I := I) (fun W v => W.stepFor (h W v) (i W v) (v y) (v p)) := by
  have hy := DF.var.{u} y
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have a := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have b := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  let args : Fin 3 → (I ⊕ Fin 1) ⊕ Fin 1 :=
    ![.inl (.inl y),.inr 0,.inl (.inl p)]
  have family : DP.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (fun _ v =>
      relativeDefFamilyFormula.{u}.Realize ![v (.inl (.inl y)),v (.inr 0),v (.inl (.inl p))]) := by
    refine ⟨relativeDefFamilyFormula.{u}.relabel args,fun W v => ?_⟩
    have e : v ∘ args = ![v (.inl (.inl y)),v (.inr 0),v (.inl (.inl p))] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl
    rw [Formula.realize_relabel,e]
  have zero := (hi.eq DF.zero).and (hy.eq DF.zero)
  have row := (x.up.pair a).mem hh.up.up
  have suc := ((x.up.mem hi.up.up).and
    ((hi.up.up.eq (x.up.ins x.up)).and (row.and family))).ex.ex
  have member := ((a.up.mem hi.up.up.up).and
    (((a.up.pair b).mem hh.up.up.up).and (x.up.up.mem b))).ex.ex
  have lim := (limitGuard hi).and (((x.mem hy.up).iff member).all)
  exact zero.or (suc.or lim)

theorem certificateFor (hh : DF h) (hd : DF d) (p : I) :
    DP (I := I) (fun W v => W.certificateFor (h W v) (d W v) (v p)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have pairs := ((x.mem hh.up).imp
    (((y.up.mem hd.up.up.up).and (x.up.up.eq (y.up.pair z))).ex.ex)).all
  have single := (((x.up.up.pair z).mem hh.up.up.up).iff (z.eq y.up)).all
  have rule := stepFor hh.up.up x.up (.inr 0) (.inl (.inl p))
  have total := ((x.mem hd.up).imp ((single.and rule).ex)).all
  exact (ordinal hd).and (pairs.and total)

theorem terminalCertFor (hr : DF h) (hi : DF i) (p : I) :
    DP (I := I) (fun W v => W.terminalCertFor (h W v) (i W v) (v p)) := by
  have g := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have y := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have cert := certificateFor g (hi.ins hi).up.up (.inl (.inl p))
  exact (ordinal hi).and ((cert.and
    ((hr.up.up.eq (hi.up.up.pair y)).and (hr.up.up.mem g))).ex.ex)

end DP

/-- Arguments are graph, exclusive ordinal cut and predicate. -/
def historyFor : language.Formula (Fin 3) :=
  (DP.certificateFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) 2).choose

/-- Arguments are output pair, final index and predicate. -/
def terminalFor : language.Formula (Fin 3) :=
  (DP.terminalCertFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) 2).choose

namespace World
variable (W : World.{u}) (P : W.X) {a b : Ordinal.{u}} {h : ZFSet.{u}}

theorem realize_historyFor (g d : W.X) :
    historyFor.{u}.Realize ![g,d,P] ↔ W.certificateFor g.val d.val P :=
  (DP.certificateFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) 2).choose_spec W ![g,d,P]

theorem realize_terminalFor (p i : W.X) :
    terminalFor.{u}.Realize ![p,i,P] ↔ W.terminalCertFor p.val i.val P :=
  (DP.terminalCertFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) 2).choose_spec W ![p,i,P]

/-- An external specification over all sets, including non-pairs. -/
def rowsFor (g : ZFSet.{u}) (d : Ordinal.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ g ↔ ∃ i < d, p = ZFSet.pair i.toZFSet (W.level P.val i)

theorem rowsFor_pair (e : W.rowsFor P h a) (j : Ordinal.{u}) (y : ZFSet.{u}) :
    ZFSet.pair j.toZFSet y ∈ h ↔ j < a ∧ y = W.level P.val j := by
  rw [e]
  constructor
  · rintro ⟨i,hi,t⟩
    obtain ⟨u,v⟩ := ZFSet.pair_inj.mp t
    obtain rfl := Ordinal.toZFSet_injective u
    exact ⟨hi,v⟩
  · rintro ⟨hj,rfl⟩
    exact ⟨_,hj,rfl⟩

/-- Earlier rows give actual witnesses inside X by transitivity. At the
current index neither membership of the target stage in X nor existence
of a candidate value is needed for the comparison. -/
theorem stepFor_iff (g : W.X) (ha : a < W.κ.ord)
    (prev : ∀ j < a, ∀ v : ZFSet.{u},
      ZFSet.pair j.toZFSet v ∈ g.val ↔ v = W.level P.val j) (y : W.X) :
    W.stepFor g.val a.toZFSet y P ↔ y.val = W.level P.val a := by
  have earlier {j : Ordinal.{u}} (hj : j < a) : W.level P.val j ∈ W.X :=
    (W.coords (W.tr.mem_trans ((prev j hj _).mpr rfl) g.property)).2
  have lim (hl : Order.IsSuccLimit a) (z : ZFSet.{u}) :
      (∃ j v : W.X, j.val ∈ a.toZFSet ∧ ZFSet.pair j.val v.val ∈ g.val ∧ z ∈ v.val) ↔
        z ∈ W.level P.val a := by
    rw [W.H.limit_iff P.val hl]
    constructor
    · rintro ⟨j,v,hj,hv,hz⟩
      obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← e] at hv
      exact ⟨b,hb,(prev b hb _).mp hv ▸ hz⟩
    · rintro ⟨b,hb,hz⟩
      exact ⟨⟨_,W.index_mem (hb.trans ha)⟩,⟨_,earlier hb⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,(prev b hb _).mpr rfl,hz⟩
  constructor
  · rintro (⟨hz,hy⟩ | ⟨j,v,hj,e,hv,hf⟩ | ⟨hl,t⟩)
    · have eq : a = 0 := Ordinal.toZFSet_injective (hz.trans Ordinal.toZFSet_zero.symm)
      rw [eq,W.H.zero,hy]
    · obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r,← Ordinal.toZFSet_add_one] at e
      rw [← r] at hv
      have family := (W.realize_relativeDefFamilyFormula y v P).mp hf
      apply ZFSet.ext
      intro z
      rw [family z,(prev b hb _).mp hv,Ordinal.toZFSet_injective e,W.H.succ]
    · have eq := lim ((W.limitGuard_iff ha).mp hl)
      apply ZFSet.ext
      intro z
      rw [← eq z]
      constructor
      · intro hm
        exact (t ⟨_,W.tr.mem_trans hm y.property⟩).mp hm
      · rintro ⟨j,v,hj,hv,hm⟩
        exact (t ⟨_,W.tr.mem_trans hm v.property⟩).mpr ⟨j,v,hj,hv,hm⟩
  · intro hy
    rcases stage_cases a with rfl | ⟨b,rfl⟩ | hl
    · exact .inl ⟨Ordinal.toZFSet_zero,hy.trans (W.H.zero _)⟩
    · have hb : b < b+1 := Order.lt_succ b
      let v : W.X := ⟨_,earlier hb⟩
      refine .inr (.inl ⟨⟨_,W.index_mem (hb.trans ha)⟩,v,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,Ordinal.toZFSet_add_one b,
        (prev b hb _).mpr rfl,(W.realize_relativeDefFamilyFormula y v P).mpr ?_⟩)
      intro z
      rw [hy]
      exact W.H.succ P.val b z
    · refine .inr (.inr ⟨(W.limitGuard_iff ha).mpr hl,?_⟩)
      intro z
      rw [hy,lim hl]

/-- Soundness at a row, before constructing a single certificate. An
arbitrary proposed external value is internal as soon as its pair occurs. -/
theorem certificateFor_at (g : W.X) (ha : a < W.κ.ord)
    (t : W.certificateFor g.val a.toZFSet P) :
    ∀ b < a, ∀ y : ZFSet.{u}, ZFSet.pair b.toZFSet y ∈ g.val ↔ y = W.level P.val b := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb y
    have h' := hb.trans ha
    obtain ⟨v,f,r⟩ := t.2.2 ⟨_,W.index_mem h'⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    have e := (W.stepFor_iff P g h' (fun j hj => ih j hj (hj.trans hb)) v).mp r
    constructor
    · intro hy
      have hw := (W.coords (W.tr.mem_trans hy g.property)).2
      exact ((f ⟨_,hw⟩).mp hy).trans e
    · intro hy
      rw [hy,← e]
      exact (f v).mpr rfl

theorem certificateFor_iff (g : W.X) (ha : a < W.κ.ord) :
    W.certificateFor g.val a.toZFSet P ↔ W.rowsFor P g.val a := by
  constructor
  · intro t p
    have f := W.certificateFor_at P g ha t
    constructor
    · intro hp
      obtain ⟨j,y,hj,e⟩ := t.2.1 ⟨_,W.tr.mem_trans hp g.property⟩ hp
      change p = ZFSet.pair j.val y.val at e
      obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r] at e
      have eq := (f b hb y.val).mp (e ▸ hp)
      exact ⟨b,hb,e.trans (congrArg (ZFSet.pair b.toZFSet) eq)⟩
    · rintro ⟨b,hb,rfl⟩
      exact (f b hb _).mpr rfl
  · intro e
    have val {b : Ordinal.{u}} (hb : b < a) : W.level P.val b ∈ W.X :=
      (W.coords (W.tr.mem_trans ((e _).mpr ⟨b,hb,rfl⟩) g.property)).2
    have f (j : Ordinal.{u}) (hj : j < a) (z : ZFSet.{u}) :=
      (W.rowsFor_pair P e j z).trans (and_iff_right hj)
    refine ⟨ZFSet.isOrdinal_toZFSet a,?_,?_⟩
    · intro r hr
      obtain ⟨b,hb,hp⟩ := (e r.val).mp hr
      exact ⟨⟨_,W.index_mem (hb.trans ha)⟩,⟨_,val hb⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,hp⟩
    · intro i hi
      obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hi
      rw [← r]
      let y : W.X := ⟨_,val hb⟩
      exact ⟨y,fun z => f b hb z.val,
        (W.stepFor_iff P g (hb.trans ha) (fun j hj => f j (hj.trans hb)) y).mpr rfl⟩

theorem historyFor_iff (g d : W.X) :
    historyFor.{u}.Realize ![g,d,P] ↔
      ∃ a < W.κ.ord, d.val = a.toZFSet ∧ W.rowsFor P g.val a := by
  rw [W.realize_historyFor]
  constructor
  · intro t
    have eq := t.1.toZFSet_rank_eq
    have ha : d.val.rank < W.κ.ord :=
      (W.H.toZFSet_mem_iff W.A).mp (eq.symm ▸ d.property)
    exact ⟨_,ha,eq.symm,(W.certificateFor_iff P g ha).mp (eq.symm ▸ t)⟩
  · rintro ⟨a,ha,eq,h⟩
    rw [eq]
    exact (W.certificateFor_iff P g ha).mpr h

theorem historyFor_unique {g t d : W.X}
    (hg : historyFor.{u}.Realize ![g,d,P]) (ht : historyFor.{u}.Realize ![t,d,P]) :
    g = t := by
  obtain ⟨a,_,ha,s⟩ := (W.historyFor_iff P _ _).mp hg
  obtain ⟨b,_,hb,u⟩ := (W.historyFor_iff P _ _).mp ht
  obtain rfl := Ordinal.toZFSet_injective (ha.symm.trans hb)
  exact Subtype.ext (ZFSet.ext fun p => (s p).trans (u p).symm)

/-- Terminal-pair soundness does not use any existence theorem. -/
theorem terminalFor_sound (ha : a < W.κ.ord) {p : ZFSet.{u}}
    (hp : W.terminalCertFor p a.toZFSet P) :
    p = ZFSet.pair a.toZFSet (W.level P.val a) := by
  obtain ⟨_,g,y,t,rfl,r⟩ := hp
  rw [← Ordinal.toZFSet_add_one] at t
  have e := W.certificateFor_at P g (W.below_succ ha) t a (Order.lt_succ a) y.val
  exact congrArg (ZFSet.pair a.toZFSet) (e.mp r)

/-- A history through a contains its terminal pair. This yields both
an actual internal output and uniqueness against all other histories. -/
theorem terminalFor_unique_of_rows (ha : a < W.κ.ord) (g : W.X)
    (e : W.rowsFor P g.val (a+1)) (i : W.X) (hi : a.toZFSet = i.val) :
    ∃! p : W.X, terminalFor.{u}.Realize ![p,i,P] := by
  have row := (e (ZFSet.pair a.toZFSet (W.level P.val a))).mpr ⟨a,Order.lt_succ _,rfl⟩
  have hp := W.tr.mem_trans row g.property
  refine ⟨⟨_,hp⟩,?_,?_⟩
  · apply (W.realize_terminalFor P _ i).mpr
    rw [← hi]
    refine ⟨ZFSet.isOrdinal_toZFSet a,g,⟨_,(W.coords hp).2⟩,?_,rfl,row⟩
    rw [← Ordinal.toZFSet_add_one]
    exact (W.certificateFor_iff P g (W.below_succ ha)).mpr e
  · intro p t
    have c := (W.realize_terminalFor P p i).mp t
    rw [← hi] at c
    exact Subtype.ext (W.terminalFor_sound P ha c)

/-- Apply actual functional Replacement on a with the single parameter P.
Each input is covered by a shorter through-history. -/
theorem collectFor (ha : a < W.κ.ord)
    (prior : ∀ b < a, ∃ g : W.X, W.rowsFor P g.val (b+1)) :
    ∃ g : W.X, W.rowsFor P g.val a := by
  let d : W.X := ⟨_,W.index_mem ha⟩
  have total (i : W.X) (hi : i.val ∈ d.val) :
      ∃! p : W.X, terminalFor.{u}.Realize ![p,i,P] := by
    obtain ⟨b,hb,hbi⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain ⟨g,t⟩ := prior b hb
    exact W.terminalFor_unique_of_rows P (hb.trans ha) g t i hbi
  obtain ⟨s,hs⟩ := W.H.functional_replacement W.inc W.good W.bound W.small d
    (m := 1) ![P] terminalFor.{u} total
  refine ⟨s,fun p => ?_⟩
  constructor
  · intro hp
    let z : W.X := ⟨p,W.tr.mem_trans hp s.property⟩
    obtain ⟨i,hi,ht⟩ := (hs z).mp hp
    obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
    have t := (W.realize_terminalFor P z i).mp ht
    rw [← e] at t
    exact ⟨b,hb,W.terminalFor_sound P (hb.trans ha) t⟩
  · rintro ⟨b,hb,rfl⟩
    let i : W.X := ⟨_,W.index_mem (hb.trans ha)⟩
    have hi : i.val ∈ d.val := Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
    obtain ⟨q,hq,_⟩ := total i hi
    have eq := W.terminalFor_sound P (hb.trans ha) ((W.realize_terminalFor P q i).mp hq)
    rw [← eq]
    exact (hs q).mpr ⟨i,hi,hq⟩

end World

/-- The second coordinate of an entry, with arguments value and graph. -/
theorem rangeEntry_def : DP.{u} (I := Fin 2) (fun W v =>
    ∃ j : W.X, ZFSet.pair j.val (v 0).val ∈ (v 1).val) := by
  have j := DF.var.{u} (I := Fin 2 ⊕ Fin 1) (.inr 0)
  exact ((j.pair (DF.var 0).up).mem (DF.var 1).up).ex

namespace World
variable (W : World.{u}) (P : W.X) {a b : Ordinal.{u}} {h : ZFSet.{u}}

/-- Every value lies in the double union of the Kuratowski graph.
Separate there and recover the range over all external sets. -/
theorem historyRange (g : W.X) :
    ∃ r : W.X, ∀ y : ZFSet.{u}, y ∈ r.val ↔ ∃ j : ZFSet.{u}, ZFSet.pair j y ∈ g.val := by
  have bound := W.big (W.big g.property)
  obtain ⟨φ,test⟩ := rangeEntry_def.{u}
  obtain ⟨r,hr⟩ := W.H.separation W.inc W.good W.bound W.small
    ⟨_,bound⟩ (m := 1) ![g] φ
  refine ⟨r,fun y => ?_⟩
  constructor
  · intro hy
    let v : W.X := ⟨_,W.tr.mem_trans hy r.property⟩
    obtain ⟨j,hj⟩ := (test W ![v,g]).mp ((hr v).mp hy).2
    exact ⟨j.val,hj⟩
  · rintro ⟨j,hj⟩
    have hy : y ∈ ZFSet.sUnion (ZFSet.sUnion g.val) := by
      refine ZFSet.mem_sUnion.mpr ⟨({j,y} : ZFSet),?_,ZFSet.mem_pair.mpr (.inr rfl)⟩
      exact ZFSet.mem_sUnion.mpr ⟨_,hj,ZFSet.mem_pair.mpr (.inr rfl)⟩
    let v : W.X := ⟨_,W.tr.mem_trans hy bound⟩
    have h := W.coords (W.tr.mem_trans hj g.property)
    exact (hr v).mpr ⟨hy,(test W ![v,g]).mpr ⟨⟨_,h.1⟩,hj⟩⟩

/-- Construct the next value from an internal graph strictly below a.
At a successor, use the actual whole family for the previous row.
At a limit, take the union of the separated range. -/
theorem nextFor_mem (g : W.X) (e : W.rowsFor P g.val a) :
    W.level P.val a ∈ W.X := by
  rcases stage_cases a with rfl | ⟨b,rfl⟩ | hl
  · rw [W.H.zero]
    exact W.empty
  · have row := (e (ZFSet.pair b.toZFSet (W.level P.val b))).mpr ⟨b,Order.lt_succ _,rfl⟩
    let D : W.X := ⟨_,(W.coords (W.tr.mem_trans row g.property)).2⟩
    obtain ⟨s,hs,_⟩ := W.relativeDefFamily D P
    have eq : s.val = W.level P.val (b+1) :=
      ZFSet.ext fun z => (hs z).trans (W.H.succ P.val b z).symm
    exact eq ▸ s.property
  · obtain ⟨r,hr⟩ := W.historyRange g
    have eq : ZFSet.sUnion r.val = W.level P.val a := by
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_sUnion,W.H.limit_iff P.val hl]
      constructor
      · rintro ⟨v,hv,hz⟩
        obtain ⟨j,hj⟩ := (hr v).mp hv
        obtain ⟨b,hb,t⟩ := (e _).mp hj
        exact ⟨b,hb,(ZFSet.pair_inj.mp t).2 ▸ hz⟩
      · rintro ⟨b,hb,hz⟩
        exact ⟨_,(hr _).mpr ⟨_,(e _).mpr ⟨b,hb,rfl⟩⟩,hz⟩
    exact eq ▸ W.big r.property

theorem rowsFor_append (e : W.rowsFor P h a) :
    W.rowsFor P (insert (ZFSet.pair a.toZFSet (W.level P.val a)) h) (a+1) := by
  intro p
  rw [ZFSet.mem_insert_iff,e p]
  constructor
  · rintro (rfl | ⟨b,hb,rfl⟩)
    · exact ⟨a,Order.lt_succ _,rfl⟩
    · exact ⟨b,hb.trans (Order.lt_succ _),rfl⟩
  · rintro ⟨b,hb,rfl⟩
    rcases (Order.lt_succ_iff.mp hb).eq_or_lt with rfl | t
    · exact .inl rfl
    · exact .inr ⟨b,t,rfl⟩

/-- Simultaneously build the strict prefix, its next value and the graph
through the new index. Only shorter through-graphs enter Replacement. -/
theorem boundedFor (ha : a < W.κ.ord) :
    (∃ g : W.X, W.rowsFor P g.val a) ∧ W.level P.val a ∈ W.X ∧
      ∃ t : W.X, W.rowsFor P t.val (a+1) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨g,e⟩ := W.collectFor P ha fun b hb => (ih b hb (hb.trans ha)).2.2
    have value := W.nextFor_mem P g e
    have term := W.pair (W.index_mem ha) value
    exact ⟨⟨g,e⟩,value,⟨_,W.ins term g.property⟩,W.rowsFor_append P e⟩

/-- The domain is exactly the supplied ordinal. A nonordinal admits no
certificate, and the empty ordinal forces the empty graph. -/
theorem historyFor_exists_unique (d : W.X) :
    (∃! g : W.X, historyFor.{u}.Realize ![g,d,P]) ↔ d.val.IsOrdinal := by
  constructor
  · rintro ⟨g,hg,_⟩
    exact ((W.realize_historyFor P _ _).mp hg).1
  · intro ho
    have eq := ho.toZFSet_rank_eq
    have hd : d.val.rank < W.κ.ord :=
      (W.H.toZFSet_mem_iff W.A).mp (eq.symm ▸ d.property)
    obtain ⟨g,t⟩ := (W.boundedFor P hd).1
    have h := (W.historyFor_iff P g d).mpr ⟨_,hd,eq.symm,t⟩
    exact ⟨g,h,fun _ u => W.historyFor_unique P u h⟩

theorem historyFor_empty (g : W.X) :
    historyFor.{u}.Realize ![g,⟨_,W.empty⟩,P] ↔ g.val = ∅ := by
  rw [W.realize_historyFor]
  change W.certificateFor g.val ∅ P ↔ _
  rw [← Ordinal.toZFSet_zero,W.certificateFor_iff P g (a := 0) (bot_le.trans_lt W.small)]
  simp [rowsFor,ZFSet.eq_empty]

theorem terminalFor_iff (p i : W.X) :
    terminalFor.{u}.Realize ![p,i,P] ↔ ∃ a < W.κ.ord, i.val = a.toZFSet ∧
      p.val = ZFSet.pair a.toZFSet (W.level P.val a) := by
  constructor
  · intro hp
    have t := (W.realize_terminalFor P p i).mp hp
    have eq := t.1.toZFSet_rank_eq
    have hi : i.val.rank < W.κ.ord :=
      (W.H.toZFSet_mem_iff W.A).mp (eq.symm ▸ i.property)
    exact ⟨_,hi,eq.symm,W.terminalFor_sound P hi (eq.symm ▸ t)⟩
  · rintro ⟨a,ha,hi,hp⟩
    obtain ⟨g,e⟩ := (W.boundedFor P ha).2.2
    obtain ⟨q,t,_⟩ := W.terminalFor_unique_of_rows P ha g e i hi.symm
    have h := (W.realize_terminalFor P q i).mp t
    rw [hi] at h
    have eq : p = q := Subtype.ext (hp.trans (W.terminalFor_sound P ha h).symm)
    exact eq.symm ▸ t

/-- External row readback on the exclusive domain. In particular the cut
itself has no row, even when its value happens to be internal. -/
theorem historyFor_below (ha : a < W.κ.ord) :
    ∃ g : W.X, historyFor.{u}.Realize ![g,⟨_,W.index_mem ha⟩,P] ∧
      ∀ (b : Ordinal.{u}) (y : ZFSet.{u}), ZFSet.pair b.toZFSet y ∈ g.val ↔
        b < a ∧ y = W.level P.val b := by
  obtain ⟨g,e⟩ := (W.boundedFor P ha).1
  exact ⟨g,(W.historyFor_iff P _ _).mpr ⟨_,ha,rfl,e⟩,W.rowsFor_pair P e⟩

/-- The successor cut includes a and remains strictly below κ.ord. -/
theorem historyFor_through (ha : a < W.κ.ord) :
    ∃ g : W.X, historyFor.{u}.Realize ![g,⟨_,W.index_mem (W.below_succ ha)⟩,P] ∧
      ∀ (b : Ordinal.{u}) (y : ZFSet.{u}), ZFSet.pair b.toZFSet y ∈ g.val ↔
        b ≤ a ∧ y = W.level P.val b := by
  obtain ⟨g,e⟩ := (W.boundedFor P ha).2.2
  refine ⟨g,(W.historyFor_iff P _ _).mpr ⟨_,W.below_succ ha,rfl,e⟩,fun b y => ?_⟩
  exact (W.rowsFor_pair P e b y).trans (and_congr_left fun _ => Order.lt_succ_iff)

/-- Any two certified graphs for P agree on the shorter domain, including
when the latter is empty. -/
theorem historyFor_restrict {g t : W.X} (ha : a < W.κ.ord) (hb : b < W.κ.ord)
    (hab : a ≤ b)
    (hg : historyFor.{u}.Realize ![g,⟨_,W.index_mem ha⟩,P])
    (ht : historyFor.{u}.Realize ![t,⟨_,W.index_mem hb⟩,P]) :
    ∀ p : ZFSet.{u}, p ∈ g.val ↔ p ∈ t.val ∧
      ∃ i ∈ a.toZFSet, ∃ y : ZFSet.{u}, p = ZFSet.pair i y := by
  have eg := (W.certificateFor_iff P g ha).mp ((W.realize_historyFor P _ _).mp hg)
  have et := (W.certificateFor_iff P t hb).mp ((W.realize_historyFor P _ _).mp ht)
  intro p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := (eg p).mp hp
    exact ⟨(et _).mpr ⟨_,hi.trans_le hab,rfl⟩,
      _,Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,_,rfl⟩
  · rintro ⟨hp,i,hi,y,rfl⟩
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact (W.rowsFor_pair P eg _ _).mpr ⟨hj,((W.rowsFor_pair P et _ _).mp hp).2⟩

/-- When the ambient predicate is the marked pack, its recovered fifth
output supplies the same independent predicate for every bounded history. -/
theorem decodedHistoryFor {d γ : Ordinal.{u}} {A : ZFSet.{u}}
    (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    ∃ Q : W.X, Q.val = A ∧
      (∀ v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v → v 4 = Q) ∧
      ∀ (a : Ordinal.{u}) (ha : a < W.κ.ord), W.level A a ∈ W.X ∧
        ∃ g : W.X, historyFor.{u}.Realize ![g,⟨_,W.index_mem (W.below_succ ha)⟩,Q] ∧
          ∀ (b : Ordinal.{u}) (y : ZFSet.{u}), ZFSet.pair b.toZFSet y ∈ g.val ↔
            b ≤ a ∧ y = W.level A b := by
  obtain ⟨Q,hq,unique,_⟩ := W.decodedDefFamily E r hA hB
  refine ⟨Q,hq,unique,?_⟩
  intro a ha
  rw [← hq]
  exact ⟨(W.boundedFor Q ha).2.1,W.historyFor_through Q ha⟩

end World
end IU.CardinalFoundation.Relative.Internal
