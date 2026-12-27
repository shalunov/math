import IUActualSurvivalClass

/-!
# Parameter-free selectors in a relative universe of limit height

The ordinal history and finite truth tables here live in a transitive
world with elementary covers. The natural syntax enumeration and strict
block order are the generic results of IUActualRelativeSyntaxNumbers and
IUActualRelativeLeastDescriptions. The stage certificates adapt
IUActualRelativeOrderCuts and IUActualRelativeCoherentOrder to this
world. Only the final use of the comparison on the entire carrier
requires that the carrier itself be the intended relative level.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Inner
open FirstOrder FirstOrder.Language Relative Inside
open scoped Ordinal
open Relative.Internal (next_num mem_nat mem_ω tuple tailAddr tail_inj StrictOn OnSet
  earlier tupleOrder tupleLt map_three)
open Relative.Internal.World (stage_cases tupleRead)
universe u
attribute [local instance] structureOnX

namespace World
variable (W : World.{u})

theorem ext_in_X {x y : ZFSet.{u}} (hx : x ∈ W.X) (hy : y ∈ W.X)
    (t : ∀ z : W.X, z.val ∈ x ↔ z.val ∈ y) : x = y := by
  apply ZFSet.ext
  intro z
  exact ⟨fun h => (t ⟨_,W.tr.mem_trans h hx⟩).mp h,
    fun h => (t ⟨_,W.tr.mem_trans h hy⟩).mpr h⟩

def traces (a : ZFSet.{u}) := ∀ z : W.X, z.val ∈ a ↔ z.val ∈ W.A

/-- Make the test total over all worlds for the formula construction.
If there is no set representing the predicate, use the empty set. -/
def marker : W.X := by
  classical
  exact if h : ∃ p : W.X, W.traces p.val then h.choose else ⟨_,W.empty⟩

theorem marker_test (p : W.X) :
    W.traces p.val ∨ ((¬ ∃ x : W.X, W.traces x.val) ∧ p.val = ∅) ↔ p.val = W.marker.val := by
  classical
  unfold marker
  split
  · rename_i h
    rw [or_iff_left fun e => e.1 h]
    have t : W.traces h.choose.val := h.choose_spec
    exact ⟨fun g => W.ext_in_X p.prop h.choose.prop fun z => (g z).trans (t z).symm,
      fun eq => eq.symm ▸ t⟩
  · rename_i h
    rw [or_iff_right fun g => h ⟨p,g⟩,and_iff_right h]

theorem marker_eq (pred : W.A ∈ W.X) : W.marker.val = W.A :=
  ((W.marker_test ⟨W.A,pred⟩).mp (.inl fun _ => Iff.rfl)).symm

end World

theorem DP.traces {I : Type} {p : Fn.{u} I} (hp : DF p) :
    DP (I := I) (fun W v => W.traces (p W v)) := by
  have t : DP.{u} (I := I ⊕ Fin 1) (fun W v => (v (.inr 0)).val ∈ W.A) := by
    refine ⟨Relations.formula₁ Rel.pred (.var (.inr 0)),fun W v => ?_⟩
    rw [Formula.realize_rel₁]
    rfl
  exact (((DF.var (I := I ⊕ Fin 1) (.inr 0)).mem hp.up).iff t).all

theorem DF.marker {I : Type} : DF.{u} (I := I) (fun W _ => W.marker.val) := by
  have p := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have t := DP.traces p
  refine ⟨fun W _ => W.marker.prop, ?_⟩
  have tt := DP.traces (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0))
  exact (t.or (tt.ex.neg.and (p.eq DF.zero))).congr
    fun W v => W.marker_test (v (.inr 0))

/-- The two slots are the proposed set and ordinal, respectively. -/
def levelFormula : language.Formula (Fin 2) :=
  let args : Fin 3 → Fin 2 ⊕ Fin 1 := ![.inl 0,.inl 1,.inr 0]
  ((DF.marker.{u} (I := Fin 2)).2.choose ⊓ stageValueFor.{u}.relabel args).iExs (Fin 1)

namespace World
variable (W : World.{u})

theorem rank_lt (x : W.X) (ho : x.val.IsOrdinal) : x.val.rank < W.θ :=
  (W.ord _).mp (by rw [ho.toZFSet_rank_eq]; exact x.prop)

abbrev L (a : Ordinal.{u}) := W.level W.marker.val a

theorem stage_mem {a : Ordinal.{u}} (ha : a < W.θ) : W.L a ∈ W.X :=
  (W.boundedFor W.marker ha).2.1

theorem readLevel (x : W.X) (ho : x.val.IsOrdinal) (y : W.X) :
    levelFormula.{u}.Realize ![y,x] ↔ y.val = W.L x.val.rank := by
  have t : levelFormula.{u}.Realize ![y,x] ↔
      stageValueFor.{u}.Realize ![y,x,W.marker] := by
    rw [levelFormula,Formula.realize_iExs]
    simp only [Formula.realize_inf,Formula.realize_relabel,map_three,
      (DF.marker.{u} (I := Fin 2)).2.choose_spec]
    constructor
    · rintro ⟨v,h,k⟩
      have e : v 0 = W.marker := Subtype.ext h
      change stageValueFor.{u}.Realize ![y,x,v 0] at k
      rwa [e] at k
    · exact fun h => ⟨fun _ => W.marker,rfl,h⟩
  rw [t,W.stageValueFor_iff]
  constructor
  · rintro ⟨b,_,e,g⟩
    rw [e,Ordinal.rank_toZFSet]
    exact g
  · exact fun h => ⟨_,W.rank_lt x ho,ho.toZFSet_rank_eq.symm,h⟩

theorem levelGraph (pred : W.A ∈ W.X) : LevelGraph W.level W.A W.X := by
  refine ⟨levelFormula.{u}, fun x ho y => ?_⟩
  have t := W.readLevel x ho y
  unfold L at t
  rwa [W.marker_eq pred] at t

end World

open Relative.Internal.Numbering


namespace World
variable (W : World.{u})

def project (S i x : ZFSet.{u}) := ∃ a b : W.X, key i a.val b.val x ∈ S

def output (S c d x : ZFSet.{u}) : Prop :=
  ∃ y z : W.X, W.project S c y.val ∧ W.project S d z.val ∧ x = insert y.val z.val

def recordStep (S i a b x : ZFSet.{u}) : Prop :=
  (i = ∅ ∧ a = ∅ ∧ b = ∅ ∧ x = ∅) ∨
  ∃ j c d v : W.X, i = insert j.val j.val ∧ key j.val c.val d.val v.val ∈ S ∧
    transition c.val d.val a b ∧ W.output S c.val d.val x

def computation (S : ZFSet.{u}) : Prop :=
  ∀ i a b x : W.X, key i.val a.val b.val x.val ∈ S → W.recordStep S i.val a.val b.val x.val

def enumerates (i x : ZFSet.{u}) : Prop :=
  ∃ S : W.X, W.computation S.val ∧ W.project S.val i x

def number (i x : ZFSet.{u}) : Prop :=
  i ∈ (ω : Ordinal).toZFSet ∧ W.enumerates i x ∧ ∀ j : W.X, j.val ∈ i → ¬ W.enumerates j.val x

theorem value_mem (n : ℕ) : value n ∈ W.X := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [value]; exact W.empty
    | succ n =>
      rw [value]
      exact W.ins (ih _ (Nat.lt_succ_of_le (bounds n).1)) (ih _ (Nat.lt_succ_of_le (bounds n).2))

theorem computed {S : ZFSet.{u}} (hs : W.computation S) (n : ℕ) (a b x : W.X)
    (h : key (numeral n) a.val b.val x.val ∈ S) :
    (a.val = numeral (grid n).1 ∧ b.val = numeral (grid n).2) ∧ x.val = value n := by
  induction n using Nat.strong_induction_on generalizing a b x with
  | h n ih =>
    rcases hs ⟨_,W.num n⟩ a b x h with ⟨e,ha,hb,hx⟩ | ⟨j,c,d,v,e,hj,t,y,z,hy,hz,hx⟩
    · change numeral n = (∅ : ZFSet.{u}) at e
      have z0 : numeral.{u} 0 = ∅ := by simp [numeral]
      obtain rfl := numeral_injective (e.trans z0.symm)
      rw [value,grid]
      exact ⟨⟨ha.trans z0.symm,hb.trans z0.symm⟩,hx⟩
    · change numeral n = insert j.val j.val at e
      cases n with
      | zero =>
        have h0 : j.val ∈ numeral 0 := e.symm ▸ ZFSet.mem_insert_iff.mpr (Or.inl rfl)
        simp [numeral] at h0
      | succ n =>
        rw [pred_eq e.symm] at hj
        obtain ⟨⟨hc,hd⟩,_⟩ := ih n (Nat.lt_succ_self _) c d v hj
        rw [hc,hd] at t
        rw [hc] at hy
        rw [hd] at hz
        obtain ⟨r,s,hr⟩ := hy
        obtain ⟨p,q,hp⟩ := hz
        refine ⟨(trans_iff (grid n) _ _).mp t,?_⟩
        rw [hx,(ih _ (Nat.lt_succ_of_le (bounds n).1) r s y hr).2,
          (ih _ (Nat.lt_succ_of_le (bounds n).2) p q z hp).2,value.eq_2 n]

theorem enumerates_iff (n : ℕ) (x : W.X) : W.enumerates (numeral n) x.val ↔ x.val = value n := by
  constructor
  · rintro ⟨S,hs,a,b,h⟩
    exact (W.computed hs n a b x h).2
  · intro hx
    let row (i : Fin (n+1)) : ZFSet.{u} :=
      key (numeral i) (numeral (grid i).1) (numeral (grid i).2) (value i)
    let S := ZFSet.range row
    have hs : S ∈ W.X := W.finite_graph row (fun i =>
      W.pair (W.pair (W.num _) (W.num _)) (W.pair (W.num _) (W.value_mem _)))
    have has (i : ℕ) (hi : i ≤ n) :
        key (numeral i) (numeral (grid i).1) (numeral (grid i).2) (value i) ∈ S :=
      ZFSet.mem_range.mpr ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
    have pro (i : ℕ) (hi : i ≤ n) : W.project S (numeral i) (value i) :=
      ⟨⟨_,W.num _⟩,⟨_,W.num _⟩,has i hi⟩
    refine ⟨⟨S,hs⟩,?_,hx.symm ▸ pro n le_rfl⟩
    intro i a b y h
    obtain ⟨⟨j,hj⟩,he⟩ := ZFSet.mem_range.mp h
    simp only [row,key,ZFSet.pair_inj] at he
    rw [← he.1.1,← he.1.2,← he.2.1,← he.2.2]
    cases j with
    | zero =>
      left
      simp only [grid,value,numeral,Nat.cast_zero,Ordinal.toZFSet_zero,and_self]
    | succ j =>
      have le : j ≤ n := (Nat.le_succ _).trans (Nat.le_of_lt_succ hj)
      exact .inr ⟨⟨_,W.num j⟩,⟨_,W.num _⟩,⟨_,W.num _⟩,⟨_,W.value_mem _⟩,next_num j,
        has j le,(trans_iff (grid j) _ _).mpr ⟨rfl,rfl⟩,⟨_,W.value_mem _⟩,⟨_,W.value_mem _⟩,
        pro _ ((bounds j).1.trans le),pro _ ((bounds j).2.trans le),value.eq_2 j⟩

theorem number_iff (i x : W.X) : W.number i.val x.val ↔
    ∃ n : ℕ, i.val = numeral n ∧ x.val = value n ∧ ∀ j < n, x.val ≠ value j := by
  constructor
  · rintro ⟨hi,h,l⟩
    obtain ⟨n,e⟩ := mem_ω.mp hi
    rw [e] at h l
    exact ⟨n,e,(W.enumerates_iff n x).mp h,fun j hj t =>
      l ⟨_,W.num j⟩ (mem_nat.mpr ⟨⟨j,hj⟩,rfl⟩) ((W.enumerates_iff j x).mpr t)⟩
  · rintro ⟨n,e,h,l⟩
    rw [e]
    refine ⟨numeral_mem_omega n,(W.enumerates_iff n x).mpr h,?_⟩
    intro j hj t
    obtain ⟨a,ha⟩ := mem_nat.mp hj
    rw [ha] at t
    exact l _ a.prop ((W.enumerates_iff a x).mp t)

theorem number_exists (x : W.X) (h : Covered x.val) : ∃ i : W.X, W.number i.val x.val := by
  classical
  have e : ∃ n : ℕ, x.val = value n := by obtain ⟨n,hn⟩ := h; exact ⟨n,hn.symm⟩
  exact ⟨⟨_,W.num (Nat.find e)⟩,(W.number_iff _ _).mpr
    ⟨_,rfl,Nat.find_spec e,fun _ hj => Nat.find_min e hj⟩⟩

theorem number_unique (i j x : W.X) (h : W.number i.val x.val) (g : W.number j.val x.val) :
    i = j := by
  obtain ⟨a,r,s,t⟩ := (W.number_iff i x).mp h
  obtain ⟨b,u,v,w⟩ := (W.number_iff j x).mp g
  obtain l | rfl | l := lt_trichotomy a b
  · exact (w _ l s).elim
  · exact Subtype.ext (r.trans u.symm)
  · exact (t _ l v).elim

theorem number_inj (i x y : W.X) (h : W.number i.val x.val) (g : W.number i.val y.val) :
    x = y := by
  obtain ⟨a,r,s,_⟩ := (W.number_iff i x).mp h
  obtain ⟨b,u,v,_⟩ := (W.number_iff i y).mp g
  obtain rfl := numeral_injective (r.symm.trans u)
  exact Subtype.ext (s.trans v.symm)

end World

namespace DP
variable {I : Type} {s i a b x c d : Fn.{u} I}

theorem transition (hc : DF c) (hd : DF d) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => Relative.Internal.Numbering.transition (c W v) (d W v) (a W v) (b W v)) :=
  ((hc.eq DF.zero).and ((ha.eq (hd.ins hd)).and (hb.eq DF.zero))).or
    ((hc.eq (ha.ins ha)).and (hb.eq (hd.ins hd)))

theorem project (hs : DF s) (hi : DF i) (hx : DF x) :
    DP (I := I) (fun W v => W.project (s W v) (i W v) (x W v)) := by
  have j := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have k := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((hi.up.up.key j k hx.up.up).mem hs.up.up).ex.ex

theorem output (hs : DF s) (hc : DF c) (hd : DF d) (hx : DF x) :
    DP (I := I) (fun W v => W.output (s W v) (c W v) (d W v) (x W v)) := by
  have y := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have z := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((project hs.up.up hc.up.up y).and ((project hs.up.up hd.up.up z).and
    (hx.up.up.eq (y.ins z)))).ex.ex

theorem recordStep (hs : DF s) (hi : DF i) (ha : DF a) (hb : DF b) (hx : DF x) :
    DP (I := I) (fun W v => W.recordStep (s W v) (i W v) (a W v) (b W v) (x W v)) := by
  have j := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up.up
  have r := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up.up
  have t := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have v := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have init := (hi.eq DF.zero).and ((ha.eq DF.zero).and ((hb.eq DF.zero).and (hx.eq DF.zero)))
  have recd := (j.key r t v).mem hs.up.up.up.up
  have next := transition r t ha.up.up.up.up hb.up.up.up.up
  have out := output hs.up.up.up.up r t hx.up.up.up.up
  exact init.or ((hi.up.up.up.up.eq (j.ins j)).and (recd.and (next.and out))).ex.ex.ex.ex

theorem computation (hs : DF s) : DP (I := I) (fun W v => W.computation (s W v)) := by
  have j := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up.up
  have r := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up.up
  have t := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have v := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact (((j.key r t v).mem hs.up.up.up.up).imp (recordStep hs.up.up.up.up j r t v)).all.all.all.all

theorem enumerates (hi : DF i) (hx : DF x) :
    DP (I := I) (fun W v => W.enumerates (i W v) (x W v)) := by
  have t := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((computation t).and (project t hi.up hx.up)).ex

theorem number (hi : DF i) (hx : DF x) :
    DP (I := I) (fun W v => W.number (i W v) (x W v)) := by
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (hi.mem DF.omega).and ((enumerates hi hx).and
    ((j.mem hi.up).imp (enumerates j hx.up).neg).all)

end DP

namespace World
variable (W : World.{u}) {d R : ZFSet.{u}}

/-- Descriptors retain only a natural key (including arity) and the actual
tail of the valuation. All syntax and truth tests run in X. -/
def describes (d y e : ZFSet.{u}) : Prop :=
  ∃ k n c p : W.X, e = ZFSet.pair k.val p.val ∧ W.number k.val (ZFSet.pair n.val c.val) ∧
    n.val ∈ (ω : Ordinal).toZFSet ∧ W.accepted (insert n.val n.val) (numeral 0) c.val ∧
    W.isTuple tailAddr d n.val p.val ∧
    ∀ x : W.X, x.val ∈ y ↔ x.val ∈ d ∧ W.holdsFor W.marker.val d (insert n.val n.val) (numeral 0) c.val
      (insert (ZFSet.pair (freeKey 0) x.val) p.val)

def matchesAt (p q i : ZFSet.{u}) : Prop :=
  ∀ z : W.X, ZFSet.pair (tailAddr i) z.val ∈ p ↔ ZFSet.pair (tailAddr i) z.val ∈ q

def tupleBefore (R p q : ZFSet.{u}) : Prop :=
  ∃ i x y : W.X, i.val ∈ (ω : Ordinal).toZFSet ∧
    ZFSet.pair (tailAddr i.val) x.val ∈ p ∧ ZFSet.pair (tailAddr i.val) y.val ∈ q ∧
    earlier R x.val y.val ∧ ∀ j : W.X, j.val ∈ i.val → W.matchesAt p q j.val

def before (R e f : ZFSet.{u}) : Prop :=
  ∃ k p l q : W.X, e = ZFSet.pair k.val p.val ∧ f = ZFSet.pair l.val q.val ∧
    (k.val ∈ l.val ∨ (k.val = l.val ∧ W.tupleBefore R p.val q.val))

def best (d R x e : ZFSet.{u}) : Prop :=
  W.describes d x e ∧ ∀ f : W.X, W.describes d x f.val → ¬ W.before R f.val e

def newLt (d R x y : ZFSet.{u}) : Prop :=
  ∃ e f : W.X, W.best d R x e.val ∧ W.best d R y f.val ∧ W.before R e.val f.val

theorem hasDescription (d x : W.X) (h : DefinableOver W.marker.val d.val x.val) :
    ∃ e : W.X, W.describes d.val x.val e.val := by
  obtain ⟨n,c,p,hn,hc,hp,ht⟩ := (W.definesFor_iff W.marker x d).mpr h
  have cov : Relative.Internal.Numbering.Covered (ZFSet.pair n.val c.val) := by
    obtain ⟨a,ha⟩ := mem_ω.mp hn
    rw [ha,← next_num] at hc
    obtain ⟨φ,hφ,_⟩ := W.accepted_iff.mp hc
    rw [ha,← hφ]
    exact (Relative.Internal.Numbering.num a).pair (Relative.Internal.Numbering.syntaxCovered φ)
  obtain ⟨k,hk⟩ := W.number_exists ⟨_,W.pair n.prop c.prop⟩ cov
  exact ⟨⟨_,W.pair k.prop p.prop⟩,k,n,c,p,rfl,hk,hn,hc,hp,ht⟩

theorem descriptionUnique {x y : ZFSet.{u}} (hx : x ∈ W.X) (hy : y ∈ W.X)
    {e : ZFSet.{u}} (a : W.describes d x e) (b : W.describes d y e) : x = y := by
  obtain ⟨k,n,c,p,rfl,hk,_,_,_,h⟩ := a
  obtain ⟨l,m,z,q,t,hl,_,_,_,g⟩ := b
  obtain ⟨u,v⟩ := ZFSet.pair_inj.mp t
  rw [← u] at hl
  have w := W.number_inj k ⟨_,W.pair n.prop c.prop⟩ ⟨_,W.pair m.prop z.prop⟩ hk hl
  obtain ⟨i,j⟩ := ZFSet.pair_inj.mp (congrArg Subtype.val w)
  rw [← i,← j,← v] at g
  exact W.ext_in_X hx hy fun x => (h x).trans (g x).symm

theorem tupleBefore_iff (hd : d ∈ W.X) {n : ℕ} (p q : Fin n → ↥d) :
    W.tupleBefore R (tuple tailAddr p) (tuple tailAddr q) ↔ tupleLt R p q := by
  have same (j : Fin n) :
      W.matchesAt (tuple tailAddr p) (tuple tailAddr q) (numeral j) ↔ p j = q j := by
    simp only [matchesAt,tupleRead]
    exact ⟨fun h => Subtype.ext ((h ⟨_,W.tr.mem_trans (q j).prop hd⟩).mpr rfl),
      fun e z => by rw [e]⟩
  constructor
  · rintro ⟨i,x,y,hi,hp,hq,h,t⟩
    obtain ⟨k,e⟩ := mem_ω.mp hi
    rw [e] at hp hq t
    obtain ⟨j,hj,hx⟩ := pair_mem_graph.mp hp
    obtain rfl := tail_inj hj
    refine ⟨j,fun l hl => (same _).mp
      (t ⟨_,W.num l⟩ (mem_nat.mpr ⟨⟨l,hl⟩,rfl⟩)),?_⟩
    rwa [hx,(tupleRead q j _).mp hq]
  · rintro ⟨j,t,h⟩
    refine ⟨⟨_,W.num j⟩,⟨_,W.tr.mem_trans (p j).prop hd⟩,⟨_,W.tr.mem_trans (q j).prop hd⟩,
      numeral_mem_omega j,(tupleRead p j _).mpr rfl,(tupleRead q j _).mpr rfl,h,?_⟩
    intro i hi
    obtain ⟨l,hl⟩ := mem_nat.mp hi
    rw [hl]
    exact (same ⟨l,l.prop.trans j.prop⟩).mpr (t _ l.prop)

theorem before_pair {i j : ℕ} {p q : ZFSet.{u}} (hp : p ∈ W.X) (hq : q ∈ W.X) :
    W.before R (ZFSet.pair (numeral i) p) (ZFSet.pair (numeral j) q) ↔
      i < j ∨ (i = j ∧ W.tupleBefore R p q) := by
  have lt : numeral.{u} i ∈ numeral j ↔ i < j := by
    rw [numeral,numeral,Ordinal.toZFSet_mem_toZFSet_iff,Nat.cast_lt]
  rw [← lt,← num_eq.{u}]
  constructor
  · rintro ⟨k,x,l,y,h,g,t⟩
    obtain ⟨e,f⟩ := ZFSet.pair_inj.mp h
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp g
    rwa [e,f,a,b]
  · exact fun t => ⟨⟨_,W.num i⟩,⟨_,hp⟩,⟨_,W.num j⟩,⟨_,hq⟩,rfl,rfl,t⟩

def admissible (d e : ZFSet.{u}) := e ∈ W.X ∧ ∃ x : W.X, W.describes d x.val e

def label (e : ZFSet.{u}) (i : ℕ) := ∃ p : W.X, e = ZFSet.pair (numeral i) p.val

theorem width {e : ZFSet.{u}} {i : ℕ} (h : W.admissible d e) (he : W.label e i) :
    ∃ n : ℕ, ∃ c p : W.X, W.number (numeral i) (ZFSet.pair (numeral n) c.val) ∧
      W.isTuple tailAddr d (numeral n) p.val ∧ e = ZFSet.pair (numeral i) p.val := by
  obtain ⟨_,x,k,n,c,p,rfl,hk,hn,_,hp,_⟩ := h
  obtain ⟨q,t⟩ := he
  obtain ⟨a,_⟩ := ZFSet.pair_inj.mp t
  obtain ⟨m,b⟩ := mem_ω.mp hn
  rw [a,b] at hk
  rw [b] at hp
  exact ⟨m,c,p,hk,hp,by rw [a]⟩

theorem descriptorOrder (hd : d ∈ W.X) (hr : OnSet d (earlier R)) :
    StrictOn (W.admissible d) (W.before R) := by
  apply (StrictOn.ord (fun _ : ℕ => True)).blocks W.label
  · rintro _ ⟨_,x,k,n,c,p,rfl,hk,_⟩
    obtain ⟨i,e⟩ := mem_ω.mp hk.1
    exact ⟨i,trivial,p,by rw [e]⟩
  · rintro e f i j _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ h
    rw [W.before_pair p.prop q.prop,W.before_pair q.prop p.prop]
    exact ⟨.inl h,fun g => g.elim (not_lt_of_ge h.le) (fun t => h.ne t.1.symm)⟩
  · intro i _
    by_cases ex : ∃ e, W.admissible d e ∧ W.label e i
    · obtain ⟨e,h,he⟩ := ex
      obtain ⟨n,c,_,hn,_,_⟩ := W.width h he
      apply (tupleOrder hr n).pull (fun t p => t = ZFSet.pair (numeral i) (tuple tailAddr p))
      · rintro t ⟨ht,lt⟩
        obtain ⟨m,z,q,hm,hq,rfl⟩ := W.width ht lt
        have r := W.number_inj ⟨_,W.num i⟩ ⟨_,W.pair (W.num n) c.prop⟩
          ⟨_,W.pair (W.num m) z.prop⟩ hn hm
        obtain rfl := numeral_injective (ZFSet.pair_inj.mp (congrArg Subtype.val r)).1
        obtain ⟨v,hv⟩ := (W.tuple_iff hd q.prop tail_inj).mp hq
        exact ⟨v,trivial,by rw [hv]⟩
      · exact fun _ _ a b => a.trans b.symm
      · rintro _ _ p q ht hu rfl rfl
        rw [W.before_pair (W.coords ht.1.1).2 (W.coords hu.1.1).2,W.tupleBefore_iff hd]
        simp
    · have no : ∀ e, ¬(W.admissible d e ∧ W.label e i) := fun e a => ex ⟨e,a⟩
      exact ⟨fun hx => (no _ hx).elim,fun hx => (no _ hx).elim,fun hx => (no _ hx).elim,
        fun _ ⟨_,hx,_⟩ => (no _ hx).elim⟩

theorem best_exists (hd : d ∈ W.X) (hr : OnSet d (earlier R)) (x : W.X)
    (h : DefinableOver W.marker.val d x.val) :
    ∃! e : W.X, W.best d R x.val e.val := by
  have H := W.descriptorOrder hd hr
  obtain ⟨f,hf⟩ := W.hasDescription ⟨_,hd⟩ x h
  obtain ⟨e,he,t,l⟩ := H.least (W.describes d x.val) ⟨f.val,⟨f.prop,x,hf⟩,hf⟩
  exact ⟨⟨_,he.1⟩,⟨t,fun g hg => l _ ⟨g.prop,x,hg⟩ hg⟩,fun g hg => Subtype.ext
    (H.total ⟨g.prop,x,hg.1⟩ he (l _ ⟨g.prop,x,hg.1⟩ hg.1) (hg.2 ⟨_,he.1⟩ t))⟩

theorem newOrder (hd : d ∈ W.X) (hr : OnSet d (earlier R)) {P : ZFSet.{u} → Prop}
    (hp : ∀ x, P x → x ∈ W.X ∧ DefinableOver W.marker.val d x) :
    StrictOn P (W.newLt d R) := by
  apply (W.descriptorOrder hd hr).pull (fun x e => e ∈ W.X ∧ W.best d R x e)
  · intro x hx
    obtain ⟨u,t⟩ := hp x hx
    obtain ⟨e,b,_⟩ := W.best_exists hd hr ⟨x,u⟩ t
    exact ⟨e.val,⟨e.prop,⟨x,u⟩,b.1⟩,e.prop,b⟩
  · exact fun hx hy a b => W.descriptionUnique (hp _ hx).1 (hp _ hy).1 a.2.1 b.2.1
  · rintro x y a b hx hy ⟨ha,u⟩ ⟨hb,v⟩
    refine ⟨?_,fun t => ⟨⟨_,ha⟩,⟨_,hb⟩,u,v,t⟩⟩
    rintro ⟨e,f,m,n,t⟩
    have eq (x : ZFSet.{u}) (p : P x) := W.best_exists hd hr ⟨x,(hp _ p).1⟩ (hp _ p).2
    have ea : e = (⟨_,ha⟩ : W.X) := (eq x hx).unique m u
    have fb : f = (⟨_,hb⟩ : W.X) := (eq y hy).unique n v
    rwa [ea,fb] at t

/-- Only comparisons on the previous stage enter the least-description test. -/
theorem before_congr {S e f x y : ZFSet.{u}}
    (agree : ∀ i ∈ d, ∀ j ∈ d, earlier R i j ↔ earlier S i j)
    (he : W.describes d x e) (hf : W.describes d y f) :
    W.before R e f ↔ W.before S e f := by
  obtain ⟨_,_,_,p,rfl,_,_,_,hp,_⟩ := he
  obtain ⟨_,_,_,q,rfl,_,_,_,hq,_⟩ := hf
  have read {t n : W.X} (h : W.isTuple tailAddr d n.val t.val) {i v : ZFSet.{u}}
      (hv : ZFSet.pair i v ∈ t.val) : v ∈ d := by
    obtain ⟨_,z,_,hz,b⟩ := h.2 ⟨_,W.tr.mem_trans hv t.prop⟩ hv
    exact (ZFSet.pair_inj.mp b).2.symm ▸ hz
  unfold before
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun a => and_congr_right fun b => or_congr_right (and_congr_right fun _ => ?_)
  rw [← (ZFSet.pair_inj.mp a).2,← (ZFSet.pair_inj.mp b).2]
  unfold tupleBefore
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun l => and_congr_right fun r =>
      and_congr (agree _ (read hp l) _ (read hq r)) Iff.rfl

theorem newLt_congr {S : ZFSet.{u}} (x y : ZFSet.{u})
    (agree : ∀ i ∈ d, ∀ j ∈ d, earlier R i j ↔ earlier S i j) :
    W.newLt d R x y ↔ W.newLt d S x y := by
  have h (z e : ZFSet.{u}) : W.best d R z e ↔ W.best d S z e :=
    and_congr_right fun he => forall_congr' fun _ => forall_congr' fun hf =>
      not_congr (W.before_congr agree hf he)
  unfold newLt
  refine exists_congr fun e => exists_congr fun f => ?_
  rw [← h,← h]
  exact and_congr_right fun a => and_congr_right fun b => W.before_congr agree a.1 b.1

end World

namespace DP
variable {I : Type} {d R x y e f i : Fn.{u} I}

theorem describes (hd : DF d) (hy : DF y) (he : DF e) :
    DP (I := I) (fun W v => W.describes (d W v) (y W v) (e W v)) := by
  have k := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up.up
  have n := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up.up
  have c := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have p := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have D := hd.up.up.up.up
  have a := accepted (n.ins n) (DF.num 0) c
  have b := tuple tailAddr (fun j => (DF.num 0).pair (j.ins j)) D n p
  have g := (((DF.num 0).pair (DF.num 0)).pair z).ins p.up
  have t := holdsFor D.up (n.ins n).up (DF.num 0) c.up g DF.marker
  have h := ((z.mem hy.up.up.up.up.up).iff ((z.mem D.up).and t)).all
  exact ((he.up.up.up.up.eq (k.pair p)).and ((number k (n.pair c)).and
    ((n.mem DF.omega).and (a.and (b.and h))))).ex.ex.ex.ex

theorem earlier (hr : DF R) (hx : DF x) (hy : DF y) :
    DP (I := I) (fun W v => Relative.Internal.earlier (R W v) (x W v) (y W v)) :=
  (hx.pair hy).mem hr

theorem matchesAt (he : DF e) (hf : DF f) (hi : DF i) :
    DP (I := I) (fun W v => W.matchesAt (e W v) (f W v) (i W v)) := by
  have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have r := ((DF.num 0).pair (hi.ins hi)).up.pair z
  exact ((r.mem he.up).iff (r.mem hf.up)).all

theorem tupleBefore (hr : DF R) (he : DF e) (hf : DF f) :
    DP (I := I) (fun W v => W.tupleBefore (R W v) (e W v) (f W v)) := by
  have k := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have a := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have j := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have w := (DF.num 0).pair (k.ins k)
  have same := ((j.mem k.up).imp (matchesAt he.up.up.up.up hf.up.up.up.up j)).all
  exact ((k.mem DF.omega).and (((w.pair a).mem he.up.up.up).and
    (((w.pair b).mem hf.up.up.up).and ((earlier hr.up.up.up a b).and same)))).ex.ex.ex

theorem before (hr : DF R) (he : DF e) (hf : DF f) :
    DP (I := I) (fun W v => W.before (R W v) (e W v) (f W v)) := by
  have k := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up.up
  have p := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up.up
  have l := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have q := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := (k.mem l).or ((k.eq l).and (tupleBefore hr.up.up.up.up p q))
  exact ((he.up.up.up.up.eq (k.pair p)).and ((hf.up.up.up.up.eq (l.pair q)).and t)).ex.ex.ex.ex

theorem best (hd : DF d) (hr : DF R) (hx : DF x) (he : DF e) :
    DP (I := I) (fun W v => W.best (d W v) (R W v) (x W v) (e W v)) := by
  have g := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (describes hd hx he).and
    ((describes hd.up hx.up g).imp (before hr.up g he.up).neg).all

theorem newLt (hd : DF d) (hr : DF R) (hx : DF x) (hy : DF y) :
    DP (I := I) (fun W v => W.newLt (d W v) (R W v) (x W v) (y W v)) := by
  have a := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((best hd.up.up hr.up.up hx.up.up a).and
    ((best hd.up.up hr.up.up hy.up.up b).and (before hr.up.up a b))).ex.ex

end DP

namespace World
variable (W : World.{u}) {a b : Ordinal.{u}} {R S : ZFSet.{u}}
def appendLt (d R x y : ZFSet.{u}) :=
  (x ∈ d ∧ (y ∉ d ∨ earlier R x y)) ∨
  (x ∉ d ∧ y ∉ d ∧ W.newLt d R x y)

def law (R : ZFSet.{u}) (a : Ordinal.{u}) :=
  ∀ i < a, ∀ x ∈ W.L (i+1), ∀ y ∈ W.L (i+1), earlier R x y ↔ W.appendLt (W.L i) R x y

def governs (r : ZFSet.{u} → ZFSet.{u} → Prop) (a : Ordinal.{u}) :=
  ∀ i < a, ∃ R : ZFSet.{u},
    (∀ x ∈ W.L i, ∀ y ∈ W.L i, r x y ↔ earlier R x y) ∧
    ∀ x ∈ W.L (i+1), ∀ y ∈ W.L (i+1), r x y ↔ W.appendLt (W.L i) R x y

def born (a : Ordinal.{u}) (x : ZFSet.{u}) (i : Ordinal.{u}) :=
  i < a ∧ x ∈ W.L (i+1) ∧ x ∉ W.L i

theorem birth (_ha : a ≤ W.θ) (x : ZFSet.{u}) (hx : x ∈ W.L a) : ∃ i, W.born a x i := by
  let T := {o | x ∈ W.L o}
  obtain ⟨δ, hδ, l⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min T ⟨a, hx⟩
  change x ∈ W.L δ at hδ
  have least (i) (h : x ∈ W.L i) : δ ≤ i := le_of_not_gt (l i h)
  rcases stage_cases δ with rfl|⟨i,rfl⟩|lim
  · exact (ZFSet.notMem_empty x (W.H.zero W.marker.val ▸ hδ)).elim
  · exact ⟨i,(Order.lt_succ i).trans_le (least a hx),hδ,fun h => (Order.lt_succ i).not_ge (least i h)⟩
  · obtain ⟨i,hi,h⟩ := (W.H.limit_iff W.marker.val lim x).mp hδ
    exact (hi.not_ge (least i h)).elim

theorem governedOrder (ha : a ≤ W.θ) {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (g : W.governs r a) : OnSet (W.L a) r := by
  induction a using WellFoundedLT.induction generalizing r with
  | ind a ih =>
    apply (StrictOn.ord (fun i => i < a)).blocks (W.born a)
    · intro x hx
      obtain ⟨i,h⟩ := W.birth ha x hx
      exact ⟨i,h.1,h⟩
    · rintro x y i j _ _ ⟨_,hx,_⟩ ⟨hj,hy,ny⟩ l
      obtain ⟨R,_,t⟩ := g j hj
      have old : x ∈ W.L j := W.H.monotone _ (Order.succ_le_of_lt l) hx
      have both : x ∈ W.L (j+1) := W.H.monotone _ (Order.lt_succ j).le old
      rw [t x both y hy,t y hy x both]
      exact ⟨.inl ⟨old,.inl ny⟩,fun h => h.elim (fun e => ny e.1) (fun e => e.2.1 old)⟩
    · intro i hi
      obtain ⟨R,u,t⟩ := g i hi
      have ord : OnSet (W.L i) r :=
        ih i hi (hi.le.trans ha) fun j hj => g j (hj.trans hi)
      have prior : OnSet (W.L i) (earlier R) :=
        ord.pull (fun x y => x = y) (fun _ hx => ⟨_,hx,rfl⟩)
          (fun _ _ e f => e.trans f.symm) (by rintro x y _ _ hx hy rfl rfl; exact (u _ hx _ hy).symm)
      let P := fun x => x ∈ W.L a ∧ W.born a x i
      have N : StrictOn P (W.newLt (W.L i) R) := W.newOrder (W.stage_mem (hi.trans_le ha))
        prior fun x h => ⟨W.classFor_subset W.marker (W.H.monotone _ ha h.1),(W.H.succ _ _ _).mp h.2.2.1⟩
      apply N.pull (fun x y => x = y) (fun _ hx => ⟨_,hx,rfl⟩)
        (fun _ _ e f => e.trans f.symm)
      rintro x y _ _ ⟨_,_,hx,nx⟩ ⟨_,_,hy,ny⟩ rfl rfl
      rw [t x hx y hy]
      simp only [appendLt,nx,ny,not_false_eq_true,false_and,true_and,false_or]

theorem lawOrder (ha : a ≤ W.θ) (h : W.law R a) : OnSet (W.L a) (earlier R) :=
  W.governedOrder ha fun i hi => ⟨R,fun _ _ _ _ => Iff.rfl,h i hi⟩

theorem append_congr {d : ZFSet.{u}} (x y : ZFSet.{u})
    (agree : ∀ i ∈ d, ∀ j ∈ d, earlier R i j ↔ earlier S i j) :
    W.appendLt d R x y ↔ W.appendLt d S x y := by
  unfold appendLt
  rw [W.newLt_congr x y agree]
  refine or_congr (and_congr_right fun hx => ?_) Iff.rfl
  by_cases hy : y ∈ d
  · rw [agree x hx y hy]
  · exact iff_of_true (.inl hy) (.inl hy)

theorem overlap (ha : a ≤ W.θ) (h : W.law R a) (g : W.law S a) :
    ∀ x ∈ W.L a, ∀ y ∈ W.L a, earlier R x y ↔ earlier S x y := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x hx y hy
    obtain ⟨i,hi,xi,_⟩ := W.birth ha x hx
    obtain ⟨j,hj,yj,_⟩ := W.birth ha y hy
    let k := max i j
    have hk := max_lt hi hj
    have u : x ∈ W.L (k+1) := W.H.monotone _ (Order.succ_le_succ (le_max_left i j)) xi
    have v : y ∈ W.L (k+1) := W.H.monotone _ (Order.succ_le_succ (le_max_right i j)) yj
    rw [h k hk x u y v,g k hk x u y v]
    exact W.append_congr x y (ih k hk (hk.le.trans ha) (fun l hl => h l (hl.trans hk))
      (fun l hl => g l (hl.trans hk)))

theorem law_of_agree (h : W.law R a)
    (e : ∀ x ∈ W.L a, ∀ y ∈ W.L a, earlier S x y ↔ earlier R x y) : W.law S a := by
  intro i hi x hx y hy
  have f := W.H.monotone W.marker.val (Order.succ_le_of_lt hi)
  rw [e x (f hx) y (f hy),h i hi x hx y hy]
  exact W.append_congr x y fun j hj k hk =>
    (e j (W.H.monotone _ hi.le hj) k (W.H.monotone _ hi.le hk)).symm

/-- Satisfaction of the parameter-free level test, guarded by ordinality. -/
def atLevel (i d : ZFSet.{u}) := i.IsOrdinal ∧ d = W.L i.rank

def supported (R d : ZFSet.{u}) :=
  ∀ z : W.X, z.val ∈ R → ∃ x y : W.X, x.val ∈ d ∧ y.val ∈ d ∧ z.val = ZFSet.pair x.val y.val

def checksStep (R i : ZFSet.{u}) :=
  ∃ d t : W.X, W.atLevel i d.val ∧ W.atLevel (insert i i) t.val ∧
    ∀ x y : W.X, x.val ∈ t.val → y.val ∈ t.val →
      (earlier R x.val y.val ↔ W.appendLt d.val R x.val y.val)

def certificate (R a : ZFSet.{u}) :=
  (∃ d : W.X, W.atLevel a d.val ∧ W.supported R d.val) ∧
  ∀ i : W.X, i.val ∈ a → W.checksStep R i.val

theorem atLevel_iff (i : Ordinal.{u}) (d : ZFSet.{u}) :
    W.atLevel i.toZFSet d ↔ d = W.L i := by
  rw [atLevel,Ordinal.rank_toZFSet,and_iff_right (ZFSet.isOrdinal_toZFSet i)]

theorem supported_iff (hr : R ∈ W.X) {d : ZFSet.{u}} (hd : d ∈ W.X) :
    W.supported R d ↔ R ⊆ ZFSet.prod d d := by
  constructor
  · intro h z hz
    obtain ⟨x,y,hx,hy,t⟩ := h ⟨_,W.tr.mem_trans hz hr⟩ hz
    exact ZFSet.mem_prod.mpr ⟨_,hx,_,hy,t⟩
  · intro h z hz
    obtain ⟨x,hx,y,hy,t⟩ := ZFSet.mem_prod.mp (h hz)
    exact ⟨⟨_,W.tr.mem_trans hx hd⟩,⟨_,W.tr.mem_trans hy hd⟩,hx,hy,t⟩

theorem certificate_iff (hr : R ∈ W.X) (ha : a < W.θ) :
    W.certificate R a.toZFSet ↔ R ⊆ ZFSet.prod (W.L a) (W.L a) ∧ W.law R a := by
  constructor
  · rintro ⟨⟨d,t,u⟩,h⟩
    rw [(W.atLevel_iff a _).mp t] at u
    refine ⟨(W.supported_iff hr (W.stage_mem ha)).mp u,?_⟩
    intro i hi x hx y hy
    have s := W.below_succ (hi.trans ha)
    obtain ⟨p,q,f,g,c⟩ := h ⟨_,W.index_mem (hi.trans ha)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
    change W.atLevel (insert i.toZFSet i.toZFSet) q.val at g
    rw [← Ordinal.toZFSet_add_one] at g
    rw [(W.atLevel_iff _ _).mp f,(W.atLevel_iff _ _).mp g] at c
    exact c ⟨_,W.tr.mem_trans hx (W.stage_mem s)⟩ ⟨_,W.tr.mem_trans hy (W.stage_mem s)⟩ hx hy
  · rintro ⟨u,h⟩
    refine ⟨⟨⟨_,W.stage_mem ha⟩,(W.atLevel_iff _ _).mpr rfl,
      (W.supported_iff hr (W.stage_mem ha)).mpr u⟩,?_⟩
    intro j hj
    obtain ⟨i,hi,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
    rw [← e]
    refine ⟨⟨_,W.stage_mem (hi.trans ha)⟩,⟨_,W.stage_mem (W.below_succ (hi.trans ha))⟩,
      (W.atLevel_iff _ _).mpr rfl,?_,fun x y hx hy => h i hi x.val hx y.val hy⟩
    rw [← Ordinal.toZFSet_add_one]
    exact (W.atLevel_iff _ _).mpr rfl

theorem certificate_unique (hr : R ∈ W.X) (hs : S ∈ W.X) (ha : a < W.θ)
    (r : W.certificate R a.toZFSet) (s : W.certificate S a.toZFSet) : R = S := by
  obtain ⟨ur,lr⟩ := (W.certificate_iff hr ha).mp r
  obtain ⟨us,ls⟩ := (W.certificate_iff hs ha).mp s
  have t := W.overlap ha.le lr ls
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (ur h)
    exact (t x hx y hy).mp h
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (us h)
    exact (t x hx y hy).mpr h

end World

namespace DP
variable {I : Type} {d R x y i : Fn.{u} I}

theorem atLevel (hi : DF i) (hd : DF d) :
    DP (I := I) (fun W v => W.atLevel (i W v) (d W v)) := by
  let f : Fin 2 → I ⊕ Fin 2 := ![.inr 1,.inr 0]
  apply DF.combine hi hd (fun W _ a b => W.atLevel a b)
    ((ordinalFormula.relabel (fun _ => .inr 0)) ⊓ levelFormula.{u}.relabel f)
  intro W v w
  rw [Formula.realize_inf,Formula.realize_relabel,Formula.realize_relabel]
  have e : (Sum.elim v w) ∘ (fun _ : Fin 1 => Sum.inr 0) = Fin.cons (w 0) Fin.elim0 := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  have g : (Sum.elim v w) ∘ f = ![w 1,w 0] := by
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨rfl,rfl⟩
  rw [e,g,realize_ordinalFormula W.A W.X W.tr]
  exact and_congr_right fun h => W.readLevel _ h _

theorem appendLt (hd : DF d) (hr : DF R) (hx : DF x) (hy : DF y) :
    DP (I := I) (fun W v => W.appendLt (d W v) (R W v) (x W v) (y W v)) :=
  ((hx.mem hd).and ((hy.mem hd).neg.or (earlier hr hx hy))).or
    ((hx.mem hd).neg.and ((hy.mem hd).neg.and (newLt hd hr hx hy)))

theorem supported (hr : DF R) (hd : DF d) :
    DP (I := I) (fun W v => W.supported (R W v) (d W v)) := by
  have z := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have a := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := ((a.mem hd.up.up.up).and ((b.mem hd.up.up.up).and (z.eq (a.pair b)))).ex.ex
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((j.mem hr.up).imp t).all

theorem checksStep (hr : DF R) (hi : DF i) :
    DP (I := I) (fun W v => W.checksStep (R W v) (i W v)) := by
  have p := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have q := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have a := (DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have r := hr.up.up.up.up
  have t := (earlier r a b).iff (appendLt p.up.up r a b)
  have test := ((a.mem q.up.up).imp ((b.mem q.up.up).imp t)).all.all
  exact ((atLevel hi.up.up p).and ((atLevel (hi.ins hi).up.up q).and test)).ex.ex

theorem certificate (hr : DF R) (hi : DF i) :
    DP (I := I) (fun W v => W.certificate (R W v) (i W v)) := by
  have a := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((atLevel hi.up a).and (supported hr.up a)).ex.and
    ((a.mem hi.up).imp (checksStep hr.up a)).all

end DP

/-- Comparison certificate, with the proposed relation first, then height. -/
def cutFormula : language.Formula (Fin 2) :=
  (DP.certificate (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose

theorem World.realize_cut (W : World.{u}) (R i : W.X) :
    cutFormula.{u}.Realize (Fin.cons R (Fin.cons i Fin.elim0)) ↔ W.certificate R.val i.val :=
  (DP.certificate (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W
    (Fin.cons R (Fin.cons i Fin.elim0))


def World.addEdge (W : World.{u}) (z d R : ZFSet.{u}) :=
  ∃ x y : W.X, z = ZFSet.pair x.val y.val ∧ W.appendLt d R x.val y.val

theorem DP.addEdge {I : Type} {z d R : Fn.{u} I} (hz : DF z) (hd : DF d) (hr : DF R) :
    DP (I := I) (fun W v => W.addEdge (z W v) (d W v) (R W v)) := by
  have a := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((hz.up.up.eq (a.pair b)).and (DP.appendLt hd.up.up hr.up.up a b)).ex.ex

namespace World
variable (W : World.{u}) {a b : Ordinal.{u}} {R S : ZFSet.{u}}

theorem compatible (ha : a < W.θ) (hb : b < W.θ)
    (hr : R ∈ W.X) (hs : S ∈ W.X)
    (r : W.certificate R a.toZFSet) (s : W.certificate S b.toZFSet)
    {c : Ordinal.{u}} (ca : c ≤ a) (cb : c ≤ b) :
    ∀ x ∈ W.L c, ∀ y ∈ W.L c, earlier R x y ↔ earlier S x y :=
  W.overlap (ca.trans ha.le) (fun i hi => ((W.certificate_iff hr ha).mp r).2 i (hi.trans_le ca))
    (fun i hi => ((W.certificate_iff hs hb).mp s).2 i (hi.trans_le cb))

theorem included (ha : a < W.θ) (hb : b < W.θ)
    (hr : R ∈ W.X) (hs : S ∈ W.X)
    (r : W.certificate R a.toZFSet) (s : W.certificate S b.toZFSet)
    (ab : a ≤ b) : R ⊆ S := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (((W.certificate_iff hr ha).mp r).1 hz)
  exact (W.compatible ha hb hr hs r s le_rfl ab x hx y hy).mp hz

/-- Construct the entire next comparison as an element of X. -/
theorem append_certificate (ha : a < W.θ) (hr : R ∈ W.X)
    (r : W.certificate R a.toZFSet) :
    ∃ S : W.X, W.certificate S.val (a+1).toZFSet ∧ R ⊆ S.val ∧
      ∀ x ∈ W.L (a+1), ∀ y ∈ W.L (a+1), earlier S.val x y ↔ W.appendLt (W.L a) R x y := by
  have hb := W.below_succ ha
  have ht := W.stage_mem hb
  have hp := W.arena.base.prod ht ht
  let p : Fin 2 → ↥W.X := ![⟨_,W.stage_mem ha⟩,⟨_,hr⟩]
  obtain ⟨φ,test⟩ := DP.addEdge (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)
  obtain ⟨s,u⟩ := W.separation ⟨_,hp⟩ p φ
  have hs (z : W.X) :
      z.val ∈ s.val ↔ z.val ∈ ZFSet.prod (W.L (a+1)) (W.L (a+1)) ∧ W.addEdge z.val (W.L a) R :=
    (u z).trans (and_congr_right fun _ => test W (Fin.cons z p))
  have sub : s.val ⊆ ZFSet.prod (W.L (a+1)) (W.L (a+1)) :=
    fun z hz => ((hs ⟨z,W.tr.mem_trans hz s.prop⟩).mp hz).1
  have step (x) (hx : x ∈ W.L (a+1)) (y) (hy : y ∈ W.L (a+1)) :
      earlier s.val x y ↔ W.appendLt (W.L a) R x y := by
    have tx := W.tr.mem_trans hx ht
    have ty := W.tr.mem_trans hy ht
    refine (hs ⟨_,W.pair tx ty⟩).trans ((and_iff_right (ZFSet.pair_mem_prod.mpr ⟨hx,hy⟩)).trans ?_)
    constructor
    · rintro ⟨i,j,e,k⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact k
    · exact fun k => ⟨⟨_,tx⟩,⟨_,ty⟩,rfl,k⟩
  have agree : ∀ x ∈ W.L a, ∀ y ∈ W.L a, earlier s.val x y ↔ earlier R x y := by
    intro x hx y hy
    have f := W.H.monotone W.marker.val (Order.lt_succ a).le
    rw [step x (f hx) y (f hy)]
    simp [appendLt,hx,hy]
  have old := W.law_of_agree ((W.certificate_iff hr ha).mp r).2 agree
  have law : W.law s.val (a+1) := by
    intro i hi x hx y hy
    rcases (Order.lt_succ_iff.mp hi).eq_or_lt with rfl|h
    · exact (step x hx y hy).trans (W.append_congr x y agree).symm
    · exact old i h x hx y hy
  have t := (W.certificate_iff s.prop hb).mpr ⟨sub,law⟩
  exact ⟨s,t,W.included ha hb hr s.prop r t (Order.lt_succ _).le,step⟩

/-- Replacement over the literal ordinal, with a unique value for each
earlier height. This collection is a set of relations, without duplicates. -/
theorem collect (ha : a < W.θ)
    (ih : ∀ b < a, ∃ r : W.X, W.certificate r.val b.toZFSet) :
    ∃ s : W.X, ∀ R : ZFSet.{u}, R ∈ s.val ↔
      R ∈ W.X ∧ ∃ b < a, W.certificate R b.toZFSet := by
  let d : W.X := ⟨_,W.index_mem ha⟩
  have total (i : W.X) (hi : i.val ∈ d.val) :
      ∃! r : W.X, cutFormula.{u}.Realize (Fin.cons r (Fin.cons i Fin.elim0)) := by
    obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain ⟨r,t⟩ := ih b hb
    refine ⟨r,(W.realize_cut r i).mpr (by rwa [← e]),?_⟩
    intro s hs
    have u := (W.realize_cut s i).mp hs
    rw [← e] at u
    exact Subtype.ext (W.certificate_unique s.prop r.prop (hb.trans ha) u t)
  obtain ⟨s,h⟩ := W.functional_replacement d
    (m := 0) Fin.elim0 cutFormula.{u} total
  refine ⟨s,fun R => ?_⟩
  constructor
  · intro hR
    let r : W.X := ⟨_,W.tr.mem_trans hR s.prop⟩
    obtain ⟨i,hi,t⟩ := (h r).mp hR
    obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact ⟨r.prop,b,hb,by rw [e]; exact (W.realize_cut r i).mp t⟩
  · rintro ⟨hr,b,hb,t⟩
    exact (h ⟨_,hr⟩).mpr ⟨⟨_,W.index_mem (hb.trans ha)⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,
      (W.realize_cut _ _).mpr t⟩

theorem limit_certificate (ha : a < W.θ) (lim : Order.IsSuccLimit a)
    (ih : ∀ b < a, ∃ r : W.X, W.certificate r.val b.toZFSet) :
    ∃ s : W.X, W.certificate s.val a.toZFSet ∧ ∀ z, z ∈ s.val ↔
      ∃ b < a, ∃ r : W.X, W.certificate r.val b.toZFSet ∧ z ∈ r.val := by
  obtain ⟨s,h⟩ := W.collect ha ih
  let U : W.X := ⟨_,W.big s.prop⟩
  have read (z) : z ∈ U.val ↔ ∃ b < a, ∃ r : W.X, W.certificate r.val b.toZFSet ∧ z ∈ r.val := by
    constructor
    · intro hz
      obtain ⟨r,hr,t⟩ := ZFSet.mem_sUnion.mp hz
      obtain ⟨u,b,hb,k⟩ := (h r).mp hr
      exact ⟨b,hb,⟨_,u⟩,k,t⟩
    · rintro ⟨b,hb,r,k,t⟩
      exact ZFSet.mem_sUnion.mpr ⟨_,(h _).mpr ⟨r.prop,b,hb,k⟩,t⟩
  refine ⟨U,(W.certificate_iff U.prop ha).mpr ⟨?_,?_⟩,read⟩
  · intro z hz
    obtain ⟨b,hb,r,t,u⟩ := (read z).mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (((W.certificate_iff r.prop (hb.trans ha)).mp t).1 u)
    exact ZFSet.pair_mem_prod.mpr ⟨W.H.monotone _ hb.le hx,W.H.monotone _ hb.le hy⟩
  · intro i hi
    have hb := lim.add_one_lt hi
    obtain ⟨r,t⟩ := ih (i+1) hb
    have agree : ∀ x ∈ W.L (i+1), ∀ y ∈ W.L (i+1), earlier U.val x y ↔ earlier r.val x y := by
      intro x hx y hy
      constructor
      · intro xy
        obtain ⟨c,hc,v,g,k⟩ := (read _).mp xy
        rcases le_total c (i+1) with l|l
        · exact W.included (hc.trans ha) (hb.trans ha) v.prop r.prop g t l k
        · exact (W.compatible (hc.trans ha) (hb.trans ha) v.prop r.prop g t l le_rfl
            x hx y hy).mp k
      · exact fun xy => (read _).mpr ⟨_,hb,r,t,xy⟩
    exact W.law_of_agree ((W.certificate_iff r.prop (hb.trans ha)).mp t).2 agree i (Order.lt_succ i)

theorem cut_exists (ha : a < W.θ) : ∃ r : W.X, W.certificate r.val a.toZFSet := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases stage_cases a with rfl|⟨b,rfl⟩|hl
    · refine ⟨⟨_,W.empty⟩,(W.certificate_iff W.empty ha).mpr ⟨?_,?_⟩⟩
      · exact fun z hz => (ZFSet.notMem_empty z hz).elim
      · exact fun i hi => (not_lt_of_ge bot_le hi).elim
    · have hb := (Order.lt_succ b).trans ha
      obtain ⟨r,t⟩ := ih b (Order.lt_succ b) hb
      obtain ⟨s,g,_⟩ := W.append_certificate hb r.prop t
      exact ⟨s,g⟩
    · obtain ⟨s,t,_⟩ := W.limit_certificate ha hl fun b hb => ih b hb (hb.trans ha)
      exact ⟨s,t⟩

end World

/-- No parameter selects a height. A positive comparison has a bounded
witness and hence persists in every extension containing both elements. -/
def World.comparison (W : World.{u}) (x y : ZFSet.{u}) : Prop :=
  ∃ i r : W.X, W.certificate r.val i.val ∧ earlier r.val x y

theorem DP.comparison {I : Type} {x y : Fn.{u} I} (hx : DF x) (hy : DF y) :
    DP (I := I) (fun W v => W.comparison (x W v) (y W v)) := by
  have i := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have r := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((DP.certificate r i).and (DP.earlier r hx.up.up hy.up.up)).ex.ex

def comparisonFormula : language.Formula (Fin 2) :=
  (DP.comparison (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose

namespace World
variable (W : World.{u}) {a : Ordinal.{u}} {R : ZFSet.{u}}

theorem realize_comparison (x y : W.X) :
    comparisonFormula.{u}.Realize ![x,y] ↔ W.comparison x.val y.val :=
  (DP.comparison (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W ![x,y]

theorem comparison_iff (ha : a < W.θ) (hr : R ∈ W.X) (r : W.certificate R a.toZFSet)
    (x) (hx : x ∈ W.L a) (y) (hy : y ∈ W.L a) : W.comparison x y ↔ earlier R x y := by
  constructor
  · rintro ⟨i,s,t,u⟩
    have ho := t.1.choose_spec.1.1
    have hb := W.rank_lt i ho
    have g : W.certificate s.val i.val.rank.toZFSet := by rw [ho.toZFSet_rank_eq]; exact t
    rcases le_total i.val.rank a with l|l
    · exact W.included hb ha s.prop hr g r l u
    · exact (W.compatible hb ha s.prop hr g r l le_rfl x hx y hy).mp u
  · exact fun h => ⟨⟨_,W.index_mem ha⟩,⟨_,hr⟩,r,h⟩

theorem comparison_governs : W.governs W.comparison W.θ := by
  intro i hi
  have hb := W.below_succ hi
  obtain ⟨r,t⟩ := W.cut_exists hb
  have eq := W.comparison_iff hb r.prop t
  have f := W.H.monotone W.marker.val (Order.lt_succ i).le
  have law := ((W.certificate_iff r.prop hb).mp t).2
  exact ⟨r.val,fun x hx y hy => eq x (f hx) y (f hy),
    fun x hx y hy => (eq x hx y hy).trans (law i (Order.lt_succ _) x hx y hy)⟩

theorem comparison_order (eq : W.X = W.level W.A W.θ) (pred : W.A ∈ W.X) :
    OnSet W.X W.comparison := by
  have hx : W.X = W.L W.θ := by unfold L; rw [W.marker_eq pred]; exact eq
  rw [hx]
  exact W.governedOrder le_rfl W.comparison_governs

def precedes (x y : W.X) := W.comparison x.val y.val

variable (eq : W.X = W.level W.A W.θ) (pred : W.A ∈ W.X)
include eq pred

theorem precedes_wellOrder : IsWellOrder ↥W.X W.precedes := by
  have h := W.comparison_order eq pred
  refine { trichotomous := fun x y a b => Subtype.ext (h.total x.prop y.prop a b)
           wf := ?_ }
  constructor
  intro x
  by_contra bad
  let B := fun y : ZFSet.{u} => ∃ hy : y ∈ W.X, ¬ Acc W.precedes ⟨y,hy⟩
  obtain ⟨z,hz,⟨_,k⟩,l⟩ := h.least B ⟨_,x.prop,x.prop,bad⟩
  apply k
  constructor
  intro y hy
  by_contra hn
  exact l _ y.prop ⟨y.prop,hn⟩ hy

theorem definableOrder : DefinableOrder W.A W.X :=
  ⟨W.precedes,W.precedes_wellOrder eq pred,comparisonFormula.{u},W.realize_comparison⟩

theorem selectors : Nonempty (Selectors W.A W.X) :=
  Selectors.exists_of_order (W.definableOrder eq pred) ⟨_,W.empty⟩

theorem selectorsWithStages :
    ∃ F : Selectors W.A W.X,
      Nonempty (@IndiscernibleTerms.Bank.StageSymbols skolemLanguage W.X W.A F.interpret W.level) := by
  obtain ⟨F⟩ := W.selectors eq pred
  exact ⟨F,F.stage_symbols W.H W.lim eq (W.levelGraph pred)⟩

end World

end Inner
end IU.CardinalFoundation.Survival
