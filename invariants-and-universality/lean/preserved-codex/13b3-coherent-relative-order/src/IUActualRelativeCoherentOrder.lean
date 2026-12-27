import IUActualRelativeOrderCuts

/-! The coherent least-description order. At successor stages use
Separation on the actual product. At limits collect the unique earlier
relations by Replacement and take their union. Only the formula ranges
over all bounded heights. -/
noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Inside
open scoped Ordinal
universe u
attribute [local instance] structureOnX

def World.addEdge (W : World.{u}) (z d R : ZFSet.{u}) :=
  ∃ x y : W.X, z = ZFSet.pair x.val y.val ∧ W.appendLt d R x.val y.val

theorem DP.addEdge {I : Type} {z d R : Fn.{u} I} (hz : DF z) (hd : DF d) (hr : DF R) :
    DP (I := I) (fun W v => W.addEdge (z W v) (d W v) (R W v)) := by
  have a := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((hz.up.up.eq (a.pair b)).and (DP.appendLt hd.up.up hr.up.up a b)).ex.ex

namespace World
variable (W : World.{u}) {a b : Ordinal.{u}} {R S : ZFSet.{u}}

theorem compatible (ha : a < W.κ.ord) (hb : b < W.κ.ord)
    (hr : R ∈ W.X) (hs : S ∈ W.X)
    (r : W.certificate R a.toZFSet) (s : W.certificate S b.toZFSet)
    {c : Ordinal.{u}} (ca : c ≤ a) (cb : c ≤ b) :
    ∀ x ∈ W.L c, ∀ y ∈ W.L c, earlier R x y ↔ earlier S x y :=
  W.overlap (ca.trans ha.le) (fun i hi => ((W.certificate_iff hr ha).mp r).2 i (hi.trans_le ca))
    (fun i hi => ((W.certificate_iff hs hb).mp s).2 i (hi.trans_le cb))

theorem included (ha : a < W.κ.ord) (hb : b < W.κ.ord)
    (hr : R ∈ W.X) (hs : S ∈ W.X)
    (r : W.certificate R a.toZFSet) (s : W.certificate S b.toZFSet)
    (ab : a ≤ b) : R ⊆ S := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (((W.certificate_iff hr ha).mp r).1 hz)
  exact (W.compatible ha hb hr hs r s le_rfl ab x hx y hy).mp hz

/-- Construct the entire next comparison as an element of X. -/
theorem append_certificate (ha : a < W.κ.ord) (hr : R ∈ W.X)
    (r : W.certificate R a.toZFSet) :
    ∃ S : W.X, W.certificate S.val (a+1).toZFSet ∧ R ⊆ S.val ∧
      ∀ x ∈ W.L (a+1), ∀ y ∈ W.L (a+1), earlier S.val x y ↔ W.appendLt (W.L a) R x y := by
  have hb := W.below_succ ha
  have ht := W.stage_mem hb
  have hp := W.product ht ht
  let p : Fin 2 → ↥W.X := ![⟨_,W.stage_mem ha⟩,⟨_,hr⟩]
  obtain ⟨φ,test⟩ := DP.addEdge (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)
  obtain ⟨s,u⟩ := W.H.separation W.inc W.good W.bound W.small ⟨_,hp⟩ p φ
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
    have f := W.H.monotone W.A (Order.lt_succ a).le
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
theorem collect (ha : a < W.κ.ord)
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
  obtain ⟨s,h⟩ := W.H.functional_replacement W.inc W.good W.bound W.small d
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

theorem limit_certificate (ha : a < W.κ.ord) (lim : Order.IsSuccLimit a)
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

theorem cut_exists (ha : a < W.κ.ord) : ∃ r : W.X, W.certificate r.val a.toZFSet := by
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

theorem unique_cut (ha : a < W.κ.ord) : ∃! r : W.X, W.certificate r.val a.toZFSet := by
  obtain ⟨r,t⟩ := W.cut_exists ha
  exact ⟨r,t,fun s h => Subtype.ext (W.certificate_unique s.prop r.prop ha h t)⟩

/-- Replacement also packages the bounded comparison history itself,
with its ordinal keys retained. -/
def orderEntry (z i : ZFSet.{u}) :=
  ∃ r : W.X, W.certificate r.val i ∧ z = ZFSet.pair i r.val

theorem orderEntries (ha : a < W.κ.ord) :
    ∃ h : W.X, ∀ z : ZFSet.{u}, z ∈ h.val ↔
      ∃ b < a, ∃ r : W.X, W.certificate r.val b.toZFSet ∧ z = ZFSet.pair b.toZFSet r.val := by
  have p : DP.{u} (I := Fin 2) (fun V v => V.orderEntry (v 0).val (v 1).val) := by
    have r := DF.var.{u} (I := Fin 2 ⊕ Fin 1) (.inr 0)
    have i := (DF.var.{u} (I := Fin 2) 1).up
    exact ((DP.certificate r i).and ((DF.var 0).up.eq (i.pair r))).ex
  obtain ⟨φ,t⟩ := p
  have test (z i : W.X) : φ.Realize (Fin.cons z (Fin.cons i Fin.elim0)) ↔
      W.orderEntry z.val i.val := t W _
  let d : W.X := ⟨_,W.index_mem ha⟩
  have total (i : W.X) (hi : i.val ∈ d.val) :
      ∃! z : W.X, φ.Realize (Fin.cons z (Fin.cons i Fin.elim0)) := by
    obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain ⟨r,g,l⟩ := W.unique_cut (hb.trans ha)
    refine ⟨⟨_,W.pair i.prop r.prop⟩,(test _ i).mpr ⟨r,by rwa [← e],rfl⟩,?_⟩
    intro z hz
    obtain ⟨s,k,u⟩ := (test z i).mp hz
    rw [← e] at k
    rw [l s k] at u
    exact Subtype.ext u
  obtain ⟨h,g⟩ := W.H.functional_replacement W.inc W.good W.bound W.small d
    (m := 0) Fin.elim0 φ total
  refine ⟨h,fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨i,hi,y⟩ := (g ⟨_,W.tr.mem_trans hz h.prop⟩).mp hz
    obtain ⟨b,hb,e⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact ⟨b,hb,by rw [e]; exact (test _ i).mp y⟩
  · rintro ⟨b,hb,r,k,rfl⟩
    let i : W.X := ⟨_,W.index_mem (hb.trans ha)⟩
    exact (g ⟨_,W.pair i.prop r.prop⟩).mpr ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,
      (test _ _).mpr ⟨r,k,rfl⟩⟩

/-- A larger certificate restricts literally to the earlier set of pairs. -/
theorem restriction (ha : a < W.κ.ord) (hb : b < W.κ.ord) (ab : a ≤ b)
    (hr : R ∈ W.X) (hs : S ∈ W.X)
    (r : W.certificate R a.toZFSet) (s : W.certificate S b.toZFSet) :
    R = ZFSet.sep (fun z => z ∈ S) (ZFSet.prod (W.L a) (W.L a)) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep]
  refine ⟨fun h => ⟨((W.certificate_iff hr ha).mp r).1 h,W.included ha hb hr hs r s ab h⟩,?_⟩
  rintro ⟨t,h⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp t
  exact (W.compatible ha hb hr hs r s le_rfl ab x hx y hy).mpr h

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

theorem comparison_iff (ha : a < W.κ.ord) (hr : R ∈ W.X) (r : W.certificate R a.toZFSet)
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

/-- Any two elements admit a single bounded certificate. Its answers
agree with the same parameter-free formula everywhere on that cut. -/
theorem joint_certificate (x y : W.X) :
    ∃ a < W.κ.ord, x.val ∈ W.L a ∧ y.val ∈ W.L a ∧
      ∃! R : W.X, W.certificate R.val a.toZFSet ∧ OnSet (W.L a) (earlier R.val) ∧
        ∀ p q : W.X, p.val ∈ W.L a → q.val ∈ W.L a →
          (comparisonFormula.{u}.Realize ![p,q] ↔ ZFSet.pair p.val q.val ∈ R.val) := by
  have lim := Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le
  obtain ⟨i,hi,u⟩ := (W.H.limit_iff W.A lim x.val).mp x.prop
  obtain ⟨j,hj,v⟩ := (W.H.limit_iff W.A lim y.val).mp y.prop
  have ha := max_lt hi hj
  obtain ⟨r,t,l⟩ := W.unique_cut ha
  exact ⟨_,ha,W.H.monotone _ (le_max_left i j) u,W.H.monotone _ (le_max_right i j) v,
    r,⟨t,W.lawOrder ha.le ((W.certificate_iff r.prop ha).mp t).2,
      fun p q hp hq => (W.realize_comparison p q).trans (W.comparison_iff ha r.prop t _ hp _ hq)⟩,
    fun s h => l s h.1⟩

theorem comparison_governs : W.governs W.comparison W.κ.ord := by
  intro i hi
  have hb := W.below_succ hi
  obtain ⟨r,t⟩ := W.cut_exists hb
  have eq := W.comparison_iff hb r.prop t
  have f := W.H.monotone W.A (Order.lt_succ i).le
  have law := ((W.certificate_iff r.prop hb).mp t).2
  exact ⟨r.val,fun x hx y hy => eq x (f hx) y (f hy),
    fun x hx y hy => (eq x hx y hy).trans (law i (Order.lt_succ _) x hx y hy)⟩

theorem comparison_order : OnSet W.X W.comparison :=
  W.governedOrder le_rfl W.comparison_governs

def precedes (x y : W.X) := W.comparison x.val y.val

theorem precedes_wellOrder : IsWellOrder ↥W.X W.precedes := by
  have h := W.comparison_order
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
  ⟨W.precedes,W.precedes_wellOrder,comparisonFormula.{u},W.realize_comparison⟩

theorem selectorsWithStages :
    ∃ F : Selectors W.A W.X,
      Nonempty (@IndiscernibleTerms.Bank.StageSymbols skolemLanguage W.X W.A F.interpret W.level) := by
  obtain ⟨F⟩ := Selectors.exists_of_order W.definableOrder ⟨_,W.empty⟩
  exact ⟨F,W.stageSymbols F⟩

end World

end IU.CardinalFoundation.Relative.Internal

namespace IU.CardinalFoundation.Relative
universe u

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} (H : LevelObservation level)
  {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
  (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
  {A : ZFSet.{u}} {γ : Ordinal.{u}} (hA : A ⊆ γ.toZFSet) (hγ : γ < κ.ord)

include H hκ good hA hγ

theorem LevelObservation.definableOrder : DefinableOrder A (level A κ.ord) :=
  (⟨level,A,κ,γ,H,hκ,good,hA,hγ⟩ : Internal.World).definableOrder

theorem LevelObservation.selectorsWithStages :
    ∃ F : Selectors A (level A κ.ord),
      Nonempty (@IndiscernibleTerms.Bank.StageSymbols skolemLanguage (level A κ.ord)
        A F.interpret level) :=
  (⟨level,A,κ,γ,H,hκ,good,hA,hγ⟩ : Internal.World).selectorsWithStages

end IU.CardinalFoundation.Relative
