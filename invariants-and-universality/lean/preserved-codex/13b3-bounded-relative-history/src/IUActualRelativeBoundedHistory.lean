import IUActualRelativeInternalDef

/-!
# Bounded ordinal histories of the relative hierarchy

The ambient domain stays X throughout. A history has only two free
arguments, its graph and its ordinal domain. The auxiliary terminal-pair
test is the formula used for Replacement in X.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal

open FirstOrder FirstOrder.Language
universe u

attribute [local instance] structureOnX

namespace World
variable (W : World.{u})

/-- The limit guard checks nonemptiness and closure under successor.
It is applied only to elements of the ordinal domain. -/
def limitGuard (i : ZFSet.{u}) : Prop :=
  i ≠ ∅ ∧ ∀ j : W.X, j.val ∈ i → insert j.val j.val ∈ i

/-- Recursion at one index. The successor predicate is interpreted in X
even when the earlier row value is empty. -/
def stageRule (h i y : ZFSet.{u}) : Prop :=
  (i = ∅ ∧ y = ∅) ∨
  (∃ j p : W.X, j.val ∈ i ∧ i = insert j.val j.val ∧ ZFSet.pair j.val p.val ∈ h ∧
    ∀ z : W.X, z.val ∈ y ↔ W.defines z.val p.val) ∨
  (W.limitGuard i ∧ ∀ z : W.X, z.val ∈ y ↔
    ∃ j p : W.X, j.val ∈ i ∧ ZFSet.pair j.val p.val ∈ h ∧ z.val ∈ p.val)

/-- The shape clause excludes junk even if the domain has no elements.
The biconditional in the last clause gives both totality and uniqueness. -/
def history (h d : ZFSet.{u}) : Prop :=
  d.IsOrdinal ∧
  (∀ r : W.X, r.val ∈ h → ∃ i y : W.X, i.val ∈ d ∧ r.val = ZFSet.pair i.val y.val) ∧
  ∀ i : W.X, i.val ∈ d → ∃ y : W.X,
    (∀ z : W.X, ZFSet.pair i.val z.val ∈ h ↔ z.val = y.val) ∧ W.stageRule h i.val y.val

/-- Witness that a pair is the last entry of some actual internal history. -/
def terminal (p i : ZFSet.{u}) : Prop :=
  ∃ h y : W.X, W.history h.val (insert i i) ∧ p = ZFSet.pair i y.val ∧ p ∈ h.val

end World

namespace DP
variable {I : Type} {h d i y : Fn.{u} I}

theorem ordinal (hd : DF d) : DP (I := I) (fun W v => (d W v).IsOrdinal) := by
  apply DF.combine hd hd (fun _ _ x _ => x.IsOrdinal)
    (ordinalFormula.relabel (fun _ => .inr 0))
  intro W v w
  rw [Formula.realize_relabel]
  have e : (Sum.elim v w) ∘ (fun _ : Fin 1 => Sum.inr 0) = Fin.cons (w 0) Fin.elim0 := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  rw [e]
  exact realize_ordinalFormula W.A W.X W.tr (w 0)

theorem limitGuard (hi : DF i) : DP (I := I) (fun W v => W.limitGuard (i W v)) := by
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (hi.eq DF.zero).neg.and (((j.mem hi.up).imp ((j.ins j).mem hi.up)).all)

theorem stageRule (hh : DF h) (hi : DF i) (hy : DF y) :
    DP (I := I) (fun W v => W.stageRule (h W v) (i W v) (y W v)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have a := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have b := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := (hi.eq DF.zero).and (hy.eq DF.zero)
  have row := (x.up.pair a).mem hh.up.up
  have step := ((b.mem hy.up.up.up).iff (DP.defines b a.up)).all
  have suc := ((x.up.mem hi.up.up).and
    ((hi.up.up.eq (x.up.ins x.up)).and (row.and step))).ex.ex
  have member := ((a.up.mem hi.up.up.up).and
    (((a.up.pair b).mem hh.up.up.up).and (x.up.up.mem b))).ex.ex
  have lim := (limitGuard hi).and (((x.mem hy.up).iff member).all)
  exact z.or (suc.or lim)

theorem history (hh : DF h) (hd : DF d) :
    DP (I := I) (fun W v => W.history (h W v) (d W v)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have pairs := ((x.mem hh.up).imp
    (((y.up.mem hd.up.up.up).and (x.up.up.eq (y.up.pair z))).ex.ex)).all
  have single := (((x.up.up.pair z).mem hh.up.up.up).iff (z.eq y.up)).all
  have total := ((x.mem hd.up).imp ((single.and (stageRule hh.up.up x.up y)).ex)).all
  exact (ordinal hd).and (pairs.and total)

theorem terminal (hp : DF h) (hi : DF i) :
    DP (I := I) (fun W v => W.terminal (h W v) (i W v)) := by
  have g := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have y := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((history g (hi.ins hi).up.up).and
    ((hp.up.up.eq (hi.up.up.pair y)).and (hp.up.up.mem g))).ex.ex

end DP

/-- Free coordinates in order h,d. -/
def historyFormula : language.Formula (Fin 2) :=
  (DP.history (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose

/-- Free coordinates in order output pair, input ordinal. -/
def terminalFormula : language.Formula (Fin 2) :=
  (DP.terminal (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose

namespace World
variable (W : World.{u}) {a b : Ordinal.{u}} {h : ZFSet.{u}}

theorem realize_history (g d : W.X) :
    historyFormula.{u}.Realize ![g,d] ↔ W.history g.val d.val :=
  (DP.history (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W ![g,d]

theorem realize_terminal (p i : W.X) :
    terminalFormula.{u}.Realize (Fin.cons p (Fin.cons i Fin.elim0)) ↔ W.terminal p.val i.val :=
  (DP.terminal (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W
    (Fin.cons p (Fin.cons i Fin.elim0))

theorem below_succ (ha : a < W.κ.ord) : a + 1 < W.κ.ord :=
  (Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le).add_one_lt ha

theorem index_mem (ha : a < W.κ.ord) : a.toZFSet ∈ W.X :=
  (W.H.toZFSet_mem_iff W.A).mpr ha

theorem stage_mem (ha : a < W.κ.ord) : W.level W.A a ∈ W.X :=
  W.H.monotone W.A (W.below_succ ha).le (W.H.mem_succ W.A a)

theorem limitGuard_iff (ha : a < W.κ.ord) :
    W.limitGuard a.toZFSet ↔ Order.IsSuccLimit a := by
  rw [limitGuard, Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  have e : a.toZFSet = ∅ ↔ a = 0 := by
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_injective.eq_iff]
  refine and_congr (not_congr e) ?_
  constructor
  · intro f j hj
    have g := f ⟨_,W.index_mem (hj.trans ha)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)
    change insert j.toZFSet j.toZFSet ∈ a.toZFSet at g
    rw [← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff] at g
    exact g
  · intro f j hj
    obtain ⟨t,ht,et⟩ := Ordinal.mem_toZFSet_iff.mp hj
    rw [← et,← Ordinal.toZFSet_add_one,Ordinal.toZFSet_mem_toZFSet_iff]
    exact f t ht

/-- The semantic successor test is exactly the retained two-variable
formula evaluated by X, with the earlier value as its second argument. -/
theorem successor_test (z p : W.X) :
    W.defines z.val p.val ↔ defMember.{u}.Realize ![z,p] :=
  (W.defines_iff z p).trans
    (W.H.realize_defMember W.inc W.good W.bound W.small z p).symm

/-- Exact external description, including all entries, with no hidden
non-pair elements. -/
def exactRows (h : ZFSet.{u}) (a : Ordinal.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ h ↔ ∃ b < a, p = ZFSet.pair b.toZFSet (W.level W.A b)

theorem rows_pair (e : W.exactRows h a) (b : Ordinal.{u}) (y : ZFSet.{u}) :
    ZFSet.pair b.toZFSet y ∈ h ↔ b < a ∧ y = W.level W.A b := by
  rw [e]
  constructor
  · rintro ⟨j,hj,t⟩
    obtain ⟨r,s⟩ := ZFSet.pair_inj.mp t
    obtain rfl := Ordinal.toZFSet_injective r
    exact ⟨hj,s⟩
  · rintro ⟨hb,rfl⟩
    exact ⟨b,hb,rfl⟩

theorem ext_in_X {x y : ZFSet.{u}} (hx : x ∈ W.X) (hy : y ∈ W.X)
    (t : ∀ z : W.X, z.val ∈ x ↔ z.val ∈ y) : x = y := by
  apply ZFSet.ext
  intro z
  exact ⟨fun h => (t ⟨_,W.tr.mem_trans h hx⟩).mp h,
    fun h => (t ⟨_,W.tr.mem_trans h hy⟩).mpr h⟩

theorem stage_cases (a : Ordinal.{u}) :
    a = 0 ∨ (∃ b, a = b + 1) ∨ Order.IsSuccLimit a := by
  induction a using Ordinal.limitRecOn with
  | zero => exact .inl rfl
  | add_one b _ => exact .inr (.inl ⟨b,rfl⟩)
  | limit b hb _ => exact .inr (.inr hb)

/-- Correct earlier graph values suffice to read a single recursive clause.
No assumption on the theory of an earlier value occurs. -/
theorem rule_iff (ha : a < W.κ.ord)
    (prev : ∀ b < a, ∀ p : W.X,
      ZFSet.pair b.toZFSet p.val ∈ h ↔ p.val = W.level W.A b) (y : W.X) :
    W.stageRule h a.toZFSet y.val ↔ y.val = W.level W.A a := by
  have lim (hl : Order.IsSuccLimit a) (z : W.X) :
      (∃ j p : W.X, j.val ∈ a.toZFSet ∧ ZFSet.pair j.val p.val ∈ h ∧ z.val ∈ p.val) ↔
        z.val ∈ W.level W.A a := by
    rw [W.H.limit_iff W.A hl]
    constructor
    · rintro ⟨j,p,hj,hp,t⟩
      obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← e] at hp
      exact ⟨b,hb,(prev b hb p).mp hp ▸ t⟩
    · rintro ⟨b,hb,t⟩
      have h' := hb.trans ha
      exact ⟨⟨_,W.index_mem h'⟩,⟨_,W.stage_mem h'⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,
        (prev b hb _).mpr rfl,t⟩
  constructor
  · rintro (⟨hz,hy⟩ | ⟨j,p,hj,e,hp,g⟩ | ⟨hl,t⟩)
    · have eq : a = 0 := Ordinal.toZFSet_injective (hz.trans Ordinal.toZFSet_zero.symm)
      rw [eq,W.H.zero,hy]
    · obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r, ← Ordinal.toZFSet_add_one] at e
      rw [← r] at hp
      have val := (prev b hb p).mp hp
      apply W.ext_in_X y.property (W.stage_mem ha)
      intro z
      rw [g, W.defines_iff z p, val, Ordinal.toZFSet_injective e, W.H.succ]
    · exact W.ext_in_X y.property (W.stage_mem ha) fun z =>
        (t z).trans (lim ((W.limitGuard_iff ha).mp hl) z)
  · intro hy
    rw [hy]
    rcases stage_cases a with rfl | ⟨b,rfl⟩ | hl
    · exact .inl ⟨Ordinal.toZFSet_zero,W.H.zero W.A⟩
    · have hlt : b < b + 1 := Order.lt_succ b
      have h' := hlt.trans ha
      let p : W.X := ⟨_,W.stage_mem h'⟩
      exact .inr (.inl ⟨⟨_,W.index_mem h'⟩,p,Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt,
        Ordinal.toZFSet_add_one b,(prev b hlt p).mpr rfl,
        fun z => (W.H.succ W.A b z.val).trans (W.defines_iff z p).symm⟩)
    · exact .inr (.inr ⟨(W.limitGuard_iff ha).mpr hl,fun z => (lim hl z).symm⟩)

theorem history_at (ha : a < W.κ.ord) (t : W.history h a.toZFSet) :
    ∀ b < a, ∀ y : W.X,
      ZFSet.pair b.toZFSet y.val ∈ h ↔ y.val = W.level W.A b := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb y
    have h' := hb.trans ha
    obtain ⟨v,f,r⟩ := t.2.2 ⟨_,W.index_mem h'⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    have e := (W.rule_iff (h := h) h' (fun j hj => ih j hj (hj.trans hb)) v).mp r
    exact (f y).trans (by rw [e])

/-- Unrestricted readback uses transitivity twice, first to expose the
ordered pair and then to recover its actual value inside X. -/
theorem history_at_external (hh : h ∈ W.X) (ha : a < W.κ.ord)
    (t : W.history h a.toZFSet) (hb : b < a) (y : ZFSet.{u}) :
    ZFSet.pair b.toZFSet y ∈ h ↔ y = W.level W.A b := by
  have f := W.history_at ha t b hb
  constructor
  · intro hy
    have hw := (W.coords (W.tr.mem_trans hy hh)).2
    exact (f ⟨_,hw⟩).mp hy
  · rintro rfl
    exact (f ⟨_,W.stage_mem (hb.trans ha)⟩).mpr rfl

theorem history_iff (hh : h ∈ W.X) (ha : a < W.κ.ord) :
    W.history h a.toZFSet ↔ W.exactRows h a := by
  constructor
  · intro t p
    have f {j : Ordinal.{u}} (hj : j < a) := W.history_at_external hh ha t hj
    constructor
    · intro hp
      obtain ⟨j,y,hj,e⟩ := t.2.1 ⟨_,W.tr.mem_trans hp hh⟩ hp
      change p = ZFSet.pair j.val y.val at e
      obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← r] at e
      have eq := (f hb y.val).mp (e ▸ hp)
      exact ⟨b,hb,e.trans (congrArg (ZFSet.pair b.toZFSet) eq)⟩
    · rintro ⟨b,hb,rfl⟩
      exact (f hb _).mpr rfl
  · intro e
    refine ⟨ZFSet.isOrdinal_toZFSet a,?_,?_⟩
    · intro r hr
      obtain ⟨b,hb,hp⟩ := (e r.val).mp hr
      have h' := hb.trans ha
      exact ⟨⟨_,W.index_mem h'⟩,⟨_,W.stage_mem h'⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,hp⟩
    · intro i hi
      obtain ⟨b,hb,r⟩ := Ordinal.mem_toZFSet_iff.mp hi
      rw [← r]
      have h' := hb.trans ha
      have f (j : Ordinal.{u}) (hj : j < a) (z : W.X) :=
        (W.rows_pair e j z.val).trans (and_iff_right hj)
      let y : W.X := ⟨_,W.stage_mem h'⟩
      exact ⟨y,f b hb,(W.rule_iff h' (fun j hj => f j (hj.trans hb)) y).mpr rfl⟩

/-- Exact semantics on arbitrary input objects, including the ordinal guard. -/
theorem historyFormula_iff (g d : W.X) :
    historyFormula.{u}.Realize ![g,d] ↔
      ∃ a < W.κ.ord, d.val = a.toZFSet ∧ W.exactRows g.val a := by
  rw [W.realize_history]
  constructor
  · intro t
    have eq := t.1.toZFSet_rank_eq
    have ha : d.val.rank < W.κ.ord :=
      (W.H.toZFSet_mem_iff W.A).mp (eq.symm ▸ d.property)
    exact ⟨_,ha,eq.symm,(W.history_iff g.property ha).mp (eq.symm ▸ t)⟩
  · rintro ⟨a,ha,eq,h⟩
    rw [eq]
    exact (W.history_iff g.property ha).mpr h

/-- Reading two actual consecutive entries reproduces Def-successor
membership directly in the ambient structure. -/
theorem history_successor (g d : W.X) (t : historyFormula.{u}.Realize ![g,d])
    (p q z : W.X) (hp : ZFSet.pair b.toZFSet p.val ∈ g.val)
    (hq : ZFSet.pair (b+1).toZFSet q.val ∈ g.val) :
    z.val ∈ q.val ↔ defMember.{u}.Realize ![z,p] := by
  obtain ⟨a,_,_,e⟩ := (W.historyFormula_iff _ _).mp t
  rw [← W.successor_test z p,W.defines_iff z p, ((W.rows_pair e b _).mp hp).2,
    ((W.rows_pair e (b+1) _).mp hq).2, W.H.succ]

theorem history_unique {g t d : W.X}
    (hg : historyFormula.{u}.Realize ![g,d]) (ht : historyFormula.{u}.Realize ![t,d]) :
    g = t := by
  obtain ⟨a,_,ha,s⟩ := (W.historyFormula_iff _ _).mp hg
  obtain ⟨b,_,hb,u⟩ := (W.historyFormula_iff _ _).mp ht
  obtain rfl := Ordinal.toZFSet_injective (ha.symm.trans hb)
  exact Subtype.ext (ZFSet.ext fun p => (s p).trans (u p).symm)

theorem history_empty (g : W.X) :
    historyFormula.{u}.Realize ![g,⟨_,W.empty⟩] ↔ g.val = ∅ := by
  rw [W.realize_history]
  change W.history g.val ∅ ↔ _
  rw [← Ordinal.toZFSet_zero, W.history_iff (a := 0) g.property (bot_le.trans_lt W.small)]
  simp [exactRows,ZFSet.eq_empty]

theorem history_singleton (g : W.X) :
    historyFormula.{u}.Realize ![g,⟨_,W.singleton W.empty⟩] ↔
      g.val = ({ZFSet.pair ∅ ∅} : ZFSet) := by
  have z : (0 : Ordinal.{u}) < W.κ.ord := bot_le.trans_lt W.small
  have one : (0 + 1 : Ordinal.{u}).toZFSet = ({∅} : ZFSet) := by
    rw [Ordinal.toZFSet_add_one,Ordinal.toZFSet_zero]; rfl
  rw [W.realize_history]
  change W.history g.val ({∅} : ZFSet) ↔ _
  rw [← one,W.history_iff g.property (W.below_succ z)]
  have e (p : ZFSet.{u}) :
      (∃ b < (0 + 1 : Ordinal.{u}), p = ZFSet.pair b.toZFSet (W.level W.A b)) ↔
        p ∈ ({ZFSet.pair ∅ ∅} : ZFSet) := by
    rw [ZFSet.mem_singleton]
    constructor
    · rintro ⟨b,hb,r⟩
      have eq : b = 0 := le_bot_iff.mp (Order.lt_succ_iff.mp hb)
      rwa [eq,Ordinal.toZFSet_zero,W.H.zero] at r
    · intro h
      exact ⟨0,Order.lt_succ _,by rwa [Ordinal.toZFSet_zero,W.H.zero]⟩
  exact ⟨fun h => ZFSet.ext (fun p => (h p).trans (e p)),
    fun h p => by rw [h]; exact (e p).symm⟩

/-- Append one actual pair. No assumption that the graph is a set of
X is needed for the external equality. -/
theorem append_exact (t : W.exactRows h a) :
    W.exactRows (insert (ZFSet.pair a.toZFSet (W.level W.A a)) h) (a+1) := by
  intro p
  rw [ZFSet.mem_insert_iff,t p]
  constructor
  · rintro (rfl | ⟨b,hb,rfl⟩)
    · exact ⟨a,Order.lt_succ a,rfl⟩
    · exact ⟨b,hb.trans (Order.lt_succ a),rfl⟩
  · rintro ⟨b,hb,rfl⟩
    rcases (Order.lt_succ_iff.mp hb).eq_or_lt with rfl | hba
    · exact .inl rfl
    · exact .inr ⟨b,hba,rfl⟩

theorem append_mem (ha : a < W.κ.ord) (hh : h ∈ W.X) :
    insert (ZFSet.pair a.toZFSet (W.level W.A a)) h ∈ W.X :=
  W.ins (W.pair (W.index_mem ha) (W.stage_mem ha)) hh

/-- Soundness of the first-order relation used for Replacement. -/
theorem terminal_sound (ha : a < W.κ.ord) {p : ZFSet.{u}} (hp : W.terminal p a.toZFSet) :
    p = ZFSet.pair a.toZFSet (W.level W.A a) := by
  obtain ⟨g,y,t,rfl,r⟩ := hp
  rw [← Ordinal.toZFSet_add_one] at t
  have e := W.history_iff g.property (W.below_succ ha) |>.mp t
  exact congrArg (ZFSet.pair a.toZFSet) ((W.rows_pair e _ _).mp r).2

/-- Only the shorter internal graph is needed to certify the terminal pair. -/
theorem terminal_complete (ha : a < W.κ.ord) (g : W.X) (t : W.exactRows g.val a) :
    W.terminal (ZFSet.pair a.toZFSet (W.level W.A a)) a.toZFSet := by
  have u := W.append_exact t
  refine ⟨⟨_,W.append_mem ha g.property⟩,⟨_,W.stage_mem ha⟩,?_,rfl,
    ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
  rw [← Ordinal.toZFSet_add_one]
  exact (W.history_iff (W.append_mem ha g.property) (W.below_succ ha)).mpr u

/-- Build the graph strictly below a. Each input b < a is assigned the
unique terminal pair certified by its own history through b. Replacement
in X collects exactly those pairs, also at nonzero limit domains. -/
theorem prior_pairs (ha : a < W.κ.ord) : ∃ g : W.X, W.exactRows g.val a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let d : W.X := ⟨_,W.index_mem ha⟩
    have total (i : W.X) (hi : i.val ∈ d.val) :
        ∃! p : W.X, terminalFormula.{u}.Realize (Fin.cons p (Fin.cons i Fin.elim0)) := by
      obtain ⟨b,hb,hbi⟩ := Ordinal.mem_toZFSet_iff.mp hi
      have h' := hb.trans ha
      obtain ⟨g,t⟩ := ih b hb h'
      refine ⟨⟨_,W.pair (W.index_mem h') (W.stage_mem h')⟩,?_,?_⟩
      · apply (W.realize_terminal _ i).mpr
        rw [← hbi]
        exact W.terminal_complete h' g t
      · intro p hp
        have e := (W.realize_terminal p i).mp hp
        rw [← hbi] at e
        exact Subtype.ext (W.terminal_sound h' e)
    obtain ⟨s,hs⟩ := W.H.functional_replacement W.inc W.good W.bound W.small d
      (m := 0) Fin.elim0 terminalFormula.{u} total
    refine ⟨s,fun p => ?_⟩
    constructor
    · intro hp
      let z : W.X := ⟨p,W.tr.mem_trans hp s.property⟩
      obtain ⟨i,hi,ht⟩ := (hs z).mp hp
      obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
      have t := (W.realize_terminal z i).mp ht
      rw [← e] at t
      exact ⟨b,hb,W.terminal_sound (hb.trans ha) t⟩
    · rintro ⟨b,hb,rfl⟩
      have h' := hb.trans ha
      let i : W.X := ⟨_,W.index_mem h'⟩
      let z : W.X := ⟨_,W.pair (W.index_mem h') (W.stage_mem h')⟩
      obtain ⟨g,t⟩ := ih b hb h'
      exact (hs z).mpr ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,
        (W.realize_terminal z i).mpr (W.terminal_complete h' g t)⟩

/-- Every ordinal object of X has one and only one history on it. -/
theorem history_exists_unique (d : W.X) :
    (∃! g : W.X, historyFormula.{u}.Realize ![g,d]) ↔ d.val.IsOrdinal := by
  constructor
  · rintro ⟨g,hg,_⟩
    exact ((W.realize_history _ _).mp hg).1
  · intro ho
    have e := ho.toZFSet_rank_eq
    have hd : d.val.rank < W.κ.ord :=
      (W.H.toZFSet_mem_iff W.A).mp (e.symm ▸ d.property)
    obtain ⟨g,t⟩ := W.prior_pairs hd
    have h := (W.historyFormula_iff g d).mpr ⟨_,hd,e.symm,t⟩
    exact ⟨g,h,fun _ u => W.history_unique u h⟩

/-- The requested history through a, literally a member of X. The
biconditional reads arbitrary external ordinals and sets, not just
parameters already in X. -/
theorem history_through (ha : a < W.κ.ord) :
    ∃ g : W.X, historyFormula.{u}.Realize ![g,⟨_,W.index_mem (W.below_succ ha)⟩] ∧
      ∀ (b : Ordinal.{u}) (y : ZFSet.{u}), ZFSet.pair b.toZFSet y ∈ g.val ↔
        b ≤ a ∧ y = W.level W.A b := by
  obtain ⟨t,ht⟩ := W.prior_pairs ha
  let g : W.X := ⟨_,W.append_mem ha t.property⟩
  have e : W.exactRows g.val (a+1) := W.append_exact ht
  refine ⟨g,(W.historyFormula_iff _ _).mpr ⟨_,W.below_succ ha,rfl,e⟩,fun b y => ?_⟩
  exact (W.rows_pair e b y).trans (and_congr_left fun _ => Order.lt_succ_iff)

/-- Restricting to a shorter ordinal keeps exactly the earlier entries. -/
theorem history_restrict {g t : W.X} (ha : a < W.κ.ord) (hb : b < W.κ.ord)
    (hab : a ≤ b)
    (hg : historyFormula.{u}.Realize ![g,⟨_,W.index_mem ha⟩])
    (ht : historyFormula.{u}.Realize ![t,⟨_,W.index_mem hb⟩]) :
    ∀ p : ZFSet.{u}, p ∈ g.val ↔ p ∈ t.val ∧
      ∃ i ∈ a.toZFSet, ∃ y : ZFSet.{u}, p = ZFSet.pair i y := by
  have eg := (W.history_iff g.property ha).mp ((W.realize_history _ _).mp hg)
  have et := (W.history_iff t.property hb).mp ((W.realize_history _ _).mp ht)
  intro p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := (eg p).mp hp
    exact ⟨(et _).mpr ⟨_,hi.trans_le hab,rfl⟩,
      _,Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,_,rfl⟩
  · rintro ⟨hp,i,hi,y,rfl⟩
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact (W.rows_pair eg _ _).mpr ⟨hj,((W.rows_pair et _ _).mp hp).2⟩

end World

/-- Read a row from a history on the supplied domain. The variables
are the domain, the index and the proposed value. -/
theorem boundedRead_def : DP.{u} (I := Fin 3) (fun W v =>
    ∃ g : W.X, historyFormula.{u}.Realize ![g,v 0] ∧
      ZFSet.pair (v 1).val (v 2).val ∈ g.val) := by
  have g := DF.var.{u} (I := Fin 3 ⊕ Fin 1) (.inr 0)
  have f (i : Fin 3) := (DF.var.{u} i).up
  apply ((DP.history g (f 0)).and (((f 1).pair (f 2)).mem g)).ex.congr
  intro W v
  exact exists_congr fun t => and_congr_left fun _ => (W.realize_history t (v 0)).symm

def boundedRead : language.Formula (Fin 3) := boundedRead_def.{u}.choose

theorem World.boundedRead_iff (W : World.{u}) {a : Ordinal.{u}} (ha : a < W.κ.ord)
    (i y : W.X) :
    boundedRead.{u}.Realize ![(⟨_,W.index_mem ha⟩ : W.X),i,y] ↔
      ∃ b < a, i.val = b.toZFSet ∧ y.val = W.level W.A b := by
  let d : W.X := ⟨_,W.index_mem ha⟩
  refine (boundedRead_def.{u}.choose_spec W ![d,i,y]).trans ?_
  change (∃ g : W.X, historyFormula.{u}.Realize ![g,d] ∧ ZFSet.pair i.val y.val ∈ g.val) ↔ _
  constructor
  · rintro ⟨g,hg,r⟩
    have t := (W.history_iff g.property ha).mp ((W.realize_history _ _).mp hg)
    obtain ⟨b,hb,e⟩ := (t _).mp r
    exact ⟨b,hb,ZFSet.pair_inj.mp e⟩
  · rintro ⟨b,hb,hi,hy⟩
    obtain ⟨g,t⟩ := W.prior_pairs ha
    exact ⟨g,(W.historyFormula_iff _ _).mpr ⟨a,ha,rfl,t⟩,
      (t _).mpr ⟨b,hb,ZFSet.pair_inj.mpr ⟨hi,hy⟩⟩⟩

end IU.CardinalFoundation.Relative.Internal
