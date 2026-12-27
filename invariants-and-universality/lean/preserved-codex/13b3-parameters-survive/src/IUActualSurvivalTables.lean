import IUActualSurvivalParse
import IUActualRelativeInternalDef

/-!
# Local truth tables on a transitive ground or extension

Use the same finite syntax, addresses, environment graphs and hereditary
row domains as in IUActualRelativeInternalDef. Adapt the finite block
construction of IUActualRelativePredicateTruth to a domain satisfying
the two schemas. All quantifiers range over the one ambient carrier X.
For the interpreted structure the predicate P and domain D are arbitrary
members of X, and D can be empty.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Inner
open FirstOrder FirstOrder.Language Relative Mark IndiscernibleTerms Inside
open Relative.Internal (next_num mem_nat mem_ω addr addr_inj indices tuple tailAddr tail_inj)
open Relative.Internal.World (env_free env_empty unsnoc needs Domain needs_mono domain_add
  domain_join covers split_env cons_env)
open scoped Ordinal
universe u
attribute [local instance] structureOnX
variable {I : Type} {f g a : Fn.{u} I}

namespace World
variable (W : World.{u}) {d e a : ZFSet.{u}} {n m k : ℕ}

/-- A literal range produced by the checked Replacement schema. -/
theorem image (hd : d ∈ W.X) (F : ZFSet.{u} → ZFSet.{u})
    (hf : ∀ x ∈ W.X, F x ∈ W.X) {P : Pr.{u} (Fin (n+2))} (hp : DP P)
    (p : Fin n → ↥W.X)
    (spec : ∀ y x : W.X, P W (Fin.cons y (Fin.cons x p)) ↔ y.val = F x.val) :
    ZFSet.range (fun x : d => F x.val) ∈ W.X := by
  obtain ⟨φ,hφ⟩ := hp
  have test (y x : W.X) : φ.Realize (Fin.cons y (Fin.cons x p)) ↔ y.val = F x.val :=
    (hφ W _).trans (spec y x)
  have ht (x : W.X) (_ : x.val ∈ d) : ∃! y : W.X, φ.Realize (Fin.cons y (Fin.cons x p)) :=
    ⟨⟨_,hf _ x.property⟩,(test _ _).mpr rfl,fun y h => Subtype.ext ((test _ _).mp h)⟩
  obtain ⟨s,hs⟩ := W.functional_replacement ⟨d,hd⟩ p φ ht
  suffices s.val = ZFSet.range (fun x : d => F x.val) from this ▸ s.property
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range]
  constructor
  · intro hz
    obtain ⟨x,hx,t⟩ := (hs ⟨_,W.tr.mem_trans hz s.property⟩).mp hz
    exact ⟨⟨_,hx⟩,((test _ x).mp t).symm⟩
  · rintro ⟨x,rfl⟩
    have hx := W.tr.mem_trans x.property hd
    exact (hs ⟨_,hf _ hx⟩).mpr ⟨⟨_,hx⟩,x.property,(test _ _).mpr rfl⟩

/-- Binary images by two applications of Replacement, followed by union. -/
theorem cross (hd : d ∈ W.X) (he : e ∈ W.X) (ha : a ∈ W.X)
    (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (defF : ∀ {J : Type} {x y t : Fn.{u} J}, DF x → DF y → DF t →
      DF (I := J) (fun U v => F (x U v) (y U v) (t U v))) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ x ∈ d, ∃ y ∈ e, z = F x y a := by
  let g (x : ZFSet.{u}) := ZFSet.range (fun y : e => F x y.val a)
  have vg (x : ZFSet.{u}) (hx : x ∈ W.X) : g x ∈ W.X := by
    have q (i : Fin 4) := DF.var.{u} i
    have fg := defF (q 2) (q 1) (q 3)
    refine W.image he (fun y => F x y a) ?_ ((q 0).eq fg) (n := 2)
      ![⟨x,hx⟩,⟨a,ha⟩] (fun _ _ => Iff.rfl)
    intro y hy
    exact fg.1 W ![⟨x,hx⟩,⟨y,hy⟩,⟨x,hx⟩,⟨a,ha⟩]
  have q (i : Fin 4) := DF.var.{u} i
  have z := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (Fin 4 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := (z.mem (q 0).up).iff (((y.mem (q 2).up.up).and
    (z.up.eq (defF (q 1).up.up y (q 3).up.up))).ex)
  have gg := W.image hd g vg t.all (n := 2) ![⟨e,he⟩,⟨a,ha⟩] (by
    intro b x
    change (∀ z : W.X, z.val ∈ b.val ↔ ∃ y : W.X, y.val ∈ e ∧
      z.val = F x.val y.val a) ↔ b.val = g x.val
    have eq (z : ZFSet.{u}) :
        z ∈ g x.val ↔ ∃ y : W.X, y.val ∈ e ∧ z = F x.val y.val a := by
      unfold g
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨j,h⟩ => ⟨⟨_,W.tr.mem_trans j.property he⟩,j.property,h.symm⟩,
        fun ⟨j,hj,h⟩ => ⟨⟨_,hj⟩,h.symm⟩⟩
    constructor
    · intro h
      apply ZFSet.ext
      intro r
      exact ⟨fun hr => (eq r).mpr ((h ⟨_,W.tr.mem_trans hr b.property⟩).mp hr),
        fun hr => (h ⟨_,W.tr.mem_trans hr (vg _ x.property)⟩).mpr ((eq r).mp hr)⟩
    · intro h z
      rw [h,eq])
  refine ⟨_, W.big gg, fun z => ?_⟩
  simp only [ZFSet.mem_sUnion,ZFSet.mem_range,g]
  constructor
  · rintro ⟨b,⟨x,rfl⟩,hy⟩
    obtain ⟨y,hy⟩ := ZFSet.mem_range.mp hy
    exact ⟨_,x.property,_,y.property,hy.symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,⟨⟨_,hx⟩,rfl⟩,ZFSet.mem_range.mpr ⟨⟨_,hy⟩,rfl⟩⟩

theorem extend (he : e ∈ W.X) (hd : d ∈ W.X) (ha : a ∈ W.X) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ x ∈ e, ∃ y ∈ d, z = insert (ZFSet.pair a y) x :=
  W.cross he hd ha (fun x y t => insert (ZFSet.pair t y) x)
    (fun hx hy ht => (ht.pair hy).ins hx)

/-- The exact environment graphs, including the unique empty graph.
No default point of d is used in either successor step. -/
theorem valuations (hd : d ∈ W.X) (m k : ℕ) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), z = env v w := by
  induction k with
  | zero =>
    induction m with
    | zero =>
      refine ⟨_,W.singleton W.empty,fun z => ?_⟩
      rw [ZFSet.mem_singleton]
      exact ⟨fun h => ⟨Fin.elim0, Fin.elim0, h.trans (env_empty _ _).symm⟩,
        fun ⟨v,w,h⟩ => h.trans (env_empty v w)⟩
    | succ m ih =>
      obtain ⟨b,hb,t⟩ := ih
      obtain ⟨c,hc,s⟩ := W.extend hb hd (show freeKey m ∈ W.X from W.pair (W.num 0) (W.num m))
      refine ⟨c,hc,fun z => (s z).trans ?_⟩
      constructor
      · rintro ⟨a,ha,x,hx,rfl⟩
        obtain ⟨v,w,rfl⟩ := (t a).mp ha
        exact ⟨Fin.snoc v ⟨x,hx⟩,w,(env_free v w ⟨x,hx⟩).symm⟩
      · rintro ⟨v,w,rfl⟩
        obtain ⟨p,x,rfl⟩ := unsnoc v
        exact ⟨_,(t _).mpr ⟨p,w,rfl⟩,_,x.property,env_free p w x⟩
  | succ k ih =>
    obtain ⟨b,hb,t⟩ := ih
    obtain ⟨c,hc,s⟩ := W.extend hb hd (show boundKey k ∈ W.X from W.pair (W.num 1) (W.num k))
    refine ⟨c,hc,fun z => (s z).trans ?_⟩
    constructor
    · rintro ⟨a,ha,x,hx,rfl⟩
      obtain ⟨v,w,rfl⟩ := (t a).mp ha
      exact ⟨v,Fin.snoc w ⟨x,hx⟩,(env_snoc v w ⟨x,hx⟩).symm⟩
    · rintro ⟨v,w,rfl⟩
      obtain ⟨p,x,rfl⟩ := unsnoc w
      exact ⟨_,(t _).mpr ⟨v,p,rfl⟩,_,x.property,env_snoc v p x⟩

theorem env_mem (hd : d ∈ W.X) (v : Fin m → ↥d) (w : Fin k → ↥d) : env v w ∈ W.X := by
  obtain ⟨b,hb,s⟩ := W.valuations hd m k
  exact W.tr.mem_trans ((s _).mpr ⟨v,w,rfl⟩) hb

theorem block (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ b ∈ W.X, ∀ z, z ∈ b ↔ ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), z = row φ v w := by
  obtain ⟨b,hb,s⟩ := W.valuations hd m k
  have q (i : Fin 3) := DF.var.{u} i
  have t := (q 0).eq ((DF.num m).key (DF.num k) (q 2) (q 1))
  have h := W.image hb (fun e => key (numeral m) (numeral k) (syntaxCode φ) e)
    (fun _ he => W.pair (W.pair (W.num _) (W.num _)) (W.pair (W.code_mem φ) he))
    t (n := 1) (fun _ => ⟨_,W.code_mem φ⟩) (fun _ _ => Iff.rfl)
  refine ⟨_,h,fun z => ZFSet.mem_range.trans ?_⟩
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨v,w,he⟩ := (s _).mp a.property
    exact ⟨v,w,by rw [he]; rfl⟩
  · rintro ⟨v,w,rfl⟩
    exact ⟨⟨_,(s _).mpr ⟨v,w,rfl⟩⟩,rfl⟩

end World

namespace World
variable (W : World.{u}) {n m k : ℕ} {d z e : ZFSet.{u}}

theorem finite_graph (f : Fin n → ZFSet.{u}) (h : ∀ i, f i ∈ W.X) :
    ZFSet.range f ∈ W.X := by
  induction n with
  | zero =>
    have t : ZFSet.range f = ∅ := ZFSet.ext fun _ => by simp [ZFSet.mem_range]
    exact t.symm ▸ W.empty
  | succ n ih =>
    have t : ZFSet.range f = insert (f (Fin.last n)) (ZFSet.range fun j : Fin n => f j.castSucc) := by
      apply ZFSet.ext
      intro y
      rw [ZFSet.mem_insert_iff,ZFSet.mem_range,ZFSet.mem_range]
      constructor
      · rintro ⟨j,rfl⟩
        cases j using Fin.lastCases with
        | last => exact .inl rfl
        | cast j => exact .inr ⟨j,rfl⟩
      · rintro (rfl|⟨j,rfl⟩)
        · exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
    rw [t]
    exact W.ins (h _) (ih _ fun _ => h _)

theorem tuple_mem (hd : d ∈ W.X) (b : ZFSet.{u} → ZFSet.{u})
    (hb : ∀ i : ℕ, b (numeral i) ∈ W.X) (v : Fin n → ↥d) : tuple b v ∈ W.X :=
  W.finite_graph _ fun j => W.pair (hb j.val) (W.tr.mem_trans (v j).property hd)

def isTuple (b : ZFSet.{u} → ZFSet.{u}) (d n e : ZFSet.{u}) : Prop :=
  (∀ i : W.X, i.val ∈ n → ∃ x : W.X, x.val ∈ d ∧
    ∀ y : W.X, ZFSet.pair (b i.val) y.val ∈ e ↔ x.val = y.val) ∧
  ∀ r : W.X, r.val ∈ e → ∃ i x : W.X, i.val ∈ n ∧ x.val ∈ d ∧ r.val = ZFSet.pair (b i.val) x.val

theorem tuple_iff (hd : d ∈ W.X) (he : e ∈ W.X) {b : ZFSet.{u} → ZFSet.{u}} (hb : indices b) :
    W.isTuple b d (numeral n) e ↔ ∃ v : Fin n → ↥d, e = tuple b v := by
  constructor
  · intro h
    choose x hx ht using fun j : Fin n =>
      h.1 ⟨_,W.num j.val⟩ (mem_nat.mpr ⟨j,rfl⟩)
    refine ⟨fun j => ⟨_,hx j⟩,?_⟩
    apply ZFSet.ext
    intro t
    rw [tuple,mem_graph]
    constructor
    · intro hte
      obtain ⟨i,y,hi,_,eq⟩ := h.2 ⟨_,W.tr.mem_trans hte he⟩ hte
      obtain ⟨j,hj⟩ := mem_nat.mp hi
      change t = ZFSet.pair (b i.val) y.val at eq
      rw [hj] at eq
      have hy := (ht j y).mp (eq ▸ hte)
      exact ⟨j,by change ZFSet.pair (b (numeral j.val)) (x j).val = t; rw [hy,eq]⟩
    · rintro ⟨j,rfl⟩
      exact (ht j (x j)).mpr rfl
  · rintro ⟨v,rfl⟩
    have inj : Function.Injective (fun i : Fin n => b (numeral i.val)) :=
      fun _ _ h => Fin.ext (hb h)
    constructor
    · intro i hi
      obtain ⟨j,hj⟩ := mem_nat.mp hi
      refine ⟨⟨_,W.tr.mem_trans (v j).property hd⟩,(v j).property,fun y => ?_⟩
      rw [hj]
      exact graph_read inj (fun a => (v a).val) j y.val
    · intro r hr
      obtain ⟨j,hj⟩ := mem_graph.mp hr
      exact ⟨⟨_,W.num j.val⟩,⟨_,W.tr.mem_trans (v j).property hd⟩,mem_nat.mpr ⟨j,rfl⟩,
        (v j).property,hj.symm⟩

def isEnv (d m k e : ZFSet.{u}) : Prop :=
  ∃ r s : W.X, W.isTuple (addr 0) d m r.val ∧ W.isTuple (addr 1) d k s.val ∧
    ∀ z : W.X, z.val ∈ e ↔ z.val ∈ r.val ∨ z.val ∈ s.val

theorem env_iff (hd : d ∈ W.X) (he : e ∈ W.X) :
    W.isEnv d (numeral m) (numeral k) e ↔
      ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), e = env v w := by
  constructor
  · rintro ⟨r,s,hr,hs,h⟩
    obtain ⟨v,hv⟩ := (W.tuple_iff hd r.property (addr_inj 0)).mp hr
    obtain ⟨w,hw⟩ := (W.tuple_iff hd s.property (addr_inj 1)).mp hs
    refine ⟨v,w,?_⟩
    rw [split_env,← hv,← hw]
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_union]
    constructor
    · intro hz
      exact (h ⟨_,W.tr.mem_trans hz he⟩).mp hz
    · intro hz
      have t := W.tr.mem_trans (ZFSet.mem_union.mpr hz) (W.join r.property s.property)
      exact (h ⟨_,t⟩).mpr hz
  · rintro ⟨v,w,rfl⟩
    have hr := W.tuple_mem hd (addr 0) (fun _ => W.pair (W.num _) (W.num _)) v
    have hs := W.tuple_mem hd (addr 1) (fun _ => W.pair (W.num _) (W.num _)) w
    exact ⟨⟨_,hr⟩,⟨_,hs⟩,(W.tuple_iff hd hr (addr_inj 0)).mpr ⟨_,rfl⟩,
      (W.tuple_iff hd hs (addr_inj 1)).mpr ⟨_,rfl⟩,
      fun z => by rw [split_env,ZFSet.mem_union]⟩

end World

namespace DP
variable {d n m k c e : Fn.{u} I}

theorem tuple (b : ZFSet.{u} → ZFSet.{u})
    (hb : ∀ {J : Type} {x : Fn.{u} J}, DF x → DF (I := J) (fun W v => b (x W v)))
    (hd : DF d) (hn : DF n) (he : DF e) :
    DP (I := I) (fun W v => W.isTuple b (d W v) (n W v) (e W v)) := by
  have i := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have test := (((hb i.up.up).pair y).mem he.up.up.up).iff (x.up.eq y)
  have total := ((i.mem hn.up).imp (((x.mem hd.up.up).and test.all).ex)).all
  have shape := (x.up.mem hn.up.up.up).and ((y.mem hd.up.up.up).and
    (i.up.up.eq ((hb x.up).pair y)))
  exact total.and (((i.mem he.up).imp shape.ex.ex).all)

theorem env (hd : DF d) (hm : DF m) (hk : DF k) (he : DF e) :
    DP (I := I) (fun W v => W.isEnv (d W v) (m W v) (k W v) (e W v)) := by
  have r := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have s := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := tuple (addr 0) (fun x => (DF.num 0).pair x) hd.up.up hm.up.up r
  have u := tuple (addr 1) (fun x => (DF.num 1).pair x) hd.up.up hk.up.up s
  exact (t.and (u.and (((z.mem he.up.up.up).iff ((z.mem r.up).or (z.mem s.up))).all))).ex.ex

end DP

theorem DP.validFor {D z A : Fn.{u} I} (hd : DF D) (ha : DF A) (hz : DF z) :
    DP (I := I) (fun W v => ValidAt W.X (D W v) (A W v) (z W v) tags) := by
  have r := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have t := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((DP.rules hd.up.up ha.up.up r t).and
    ((hz.up.up.mem r).and (hz.up.up.mem t))).ex.ex

namespace World
variable (W : World.{u}) (P : W.X) {d e R S z : ZFSet.{u}} {m k : ℕ}

/-- An external specification of the restriction. Its membership in X
will be proved via the internal rule test, never by taking a power set. -/
def partFor (d R : ZFSet.{u}) := ZFSet.sep (fun z => z ∈ TrueRows P.val d) R

theorem mem_partFor : z ∈ W.partFor P d R ↔ z ∈ R ∧ z ∈ TrueRows P.val d := ZFSet.mem_sep

theorem restrictedRulesFor (hd : d ∈ W.X) (h : Domain d R) :
    Rules W.X d P.val R (W.partFor P d R) tags := by
  intro m k b x y e hz
  have can := canonical_rules W.tr hd P.val m k b x y e (h.genuine hz)
  have down := h.down _ hz
  have root := (W.mem_partFor P (d := d) (R := R) (z :=
    key m.val k.val (node b.val x.val y.val) e.val)).trans (and_iff_right hz)
  unfold clause at can ⊢
  dsimp only at can ⊢
  rw [root]
  rcases can with h0|h1|h2|h3|⟨hb,_,_,t⟩|⟨hb,_,t⟩
  · exact .inl h0
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h2))
  · exact .inr (.inr (.inr (.inl h3)))
  · have sub := down.1 m.val k.val x.val y.val e.val (by rw [hb]; rfl)
    refine .inr (.inr (.inr (.inr (.inl ⟨hb,sub.1,sub.2,?_⟩))))
    rw [W.mem_partFor P,W.mem_partFor P,and_iff_right sub.1,and_iff_right sub.2]
    exact t
  · have sub := down.2 m.val k.val x.val y.val e.val (by rw [hb]; rfl)
    refine .inr (.inr (.inr (.inr (.inr ⟨hb,fun w hw => sub _ hw, t.trans ?_⟩))))
    exact forall_congr' fun w => forall_congr' fun hw =>
      ((W.mem_partFor P).trans (and_iff_right (sub w.val hw))).symm

theorem soundFor (hd : d ∈ W.X) (hz : z ∈ Rows d) (h : ValidAt W.X d P.val z tags) :
    z ∈ TrueRows P.val d := by
  obtain ⟨R,T,hr,hz',ht⟩ := h
  obtain ⟨_,m,k,φ,v,w,rfl⟩ := ZFSet.mem_sep.mp hz
  exact (row_true φ v w P.val).mpr ((rules_agree W.tr hd R.property hr φ v w hz').mp ht)

/-- For a new true row whose children are already covered, one insertion
in each of the two old tables certifies its truth. -/
theorem extendTrueFor (hd : d ∈ W.X) (hr : R ∈ W.X) (ht : W.partFor P d R ∈ W.X)
    (h : Domain d R) (hm : z ∈ W.X) (hz : z ∈ Rows d) (hn : needs d R z)
    (trueZ : z ∈ TrueRows P.val d) : ValidAt W.X d P.val z tags := by
  have eq : W.partFor P d (insert z R) = insert z (W.partFor P d R) := by
    apply ZFSet.ext
    intro x
    rw [W.mem_partFor P,ZFSet.mem_insert_iff,ZFSet.mem_insert_iff,W.mem_partFor P]
    constructor
    · rintro ⟨h1|h1,h2⟩
      · exact .inl h1
      · exact .inr ⟨h1,h2⟩
    · rintro (rfl|⟨h1,h2⟩)
      · exact ⟨.inl rfl,trueZ⟩
      · exact ⟨.inr h1,h2⟩
  have hp : W.partFor P d (insert z R) ∈ W.X := eq.symm ▸ W.ins hm ht
  have e : z ∈ insert z R := ZFSet.mem_insert_iff.mpr (.inl rfl)
  exact ⟨⟨_,W.ins hm hr⟩,⟨_,hp⟩,W.restrictedRulesFor P hd (domain_add h hz hn),
    e,(W.mem_partFor P).mpr ⟨e,trueZ⟩⟩

/-- A single Separation instance reads certificates inside X, including
both old and newly justified rows. -/
theorem addBlockFor (hd : d ∈ W.X) (hr : R ∈ W.X) (ht : W.partFor P d R ∈ W.X)
    (h : Domain d R) (hs : S ∈ W.X) (gen : S ⊆ Rows d)
    (step : ∀ z ∈ S, needs d R z) : Domain d (R ∪ S) ∧ W.partFor P d (R ∪ S) ∈ W.X := by
  have dom : Domain d (R ∪ S) := by
    refine ⟨fun _ hz => (ZFSet.mem_union.mp hz).elim (fun r => h.genuine r) (fun s => gen s),?_⟩
    intro z hz
    apply needs_mono (R := R) _ (fun _ hx => ZFSet.mem_union.mpr (.inl hx))
    exact (ZFSet.mem_union.mp hz).elim (h.down z) (step z)
  refine ⟨dom,?_⟩
  have hu := W.join hr hs
  obtain ⟨φ,t⟩ := DP.validFor (DF.var.{u} (I := Fin 3) 1) (DF.var 2) (DF.var 0)
  obtain ⟨s,form⟩ := W.separation ⟨_,hu⟩
    (m := 2) ![⟨_,hd⟩,P] φ
  have spec (x : W.X) : x.val ∈ s.val ↔
      x.val ∈ R ∪ S ∧ ValidAt W.X d P.val x.val tags :=
    (form x).trans (and_congr_right fun _ => t W (Fin.cons x ![⟨_,hd⟩,P]))
  suffices s.val = W.partFor P d (R ∪ S) from this ▸ s.property
  apply ZFSet.ext
  intro z
  rw [W.mem_partFor P]
  constructor
  · intro hz
    obtain ⟨m,v⟩ := (spec ⟨_,W.tr.mem_trans hz s.property⟩).mp hz
    exact ⟨m,W.soundFor P hd (dom.genuine m) v⟩
  · rintro ⟨m,v⟩
    have hw := W.tr.mem_trans m hu
    apply (spec ⟨_,hw⟩).mpr
    refine ⟨m,?_⟩
    rcases ZFSet.mem_union.mp m with r|b
    · exact ⟨⟨_,hr⟩,⟨_,ht⟩,W.restrictedRulesFor P hd h,r,(W.mem_partFor P).mpr ⟨r,v⟩⟩
    · exact W.extendTrueFor P hd hr ht h hw (gen b) (step z b) v

theorem partFor_join (hd : W.partFor P d R ∈ W.X) (he : W.partFor P d S ∈ W.X) :
    W.partFor P d (R ∪ S) ∈ W.X := by
  have eq : W.partFor P d (R ∪ S) = W.partFor P d R ∪ W.partFor P d S := by
    apply ZFSet.ext
    intro a
    simp only [mem_partFor,ZFSet.mem_union,or_and_right]
  exact eq.symm ▸ W.join hd he

/-- The finite construction contains the entire block for each subformula.
All its rows, including repeated subexpressions, have canonical truth. -/
theorem tablesFor (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ R ∈ W.X, W.partFor P d R ∈ W.X ∧ Domain d R ∧ covers d R φ := by
  have base : Domain d ∅ := by constructor <;> intros <;> simp_all
  have p0 : W.partFor P d ∅ ∈ W.X := by
    have h : W.partFor P d ∅ = ∅ := ZFSet.ext fun _ => by simp [mem_partFor]
    exact h.symm ▸ W.empty
  have appendBlock {j : ℕ} (ψ : language.BoundedFormula (Fin m) j)
      {Q : ZFSet.{u}} (hq : Q ∈ W.X) (tq : W.partFor P d Q ∈ W.X) (dq : Domain d Q)
      (deps : ∀ (v : Fin m → ↥d) (w : Fin j → ↥d), needs d Q (row ψ v w)) :
      ∃ R ∈ W.X, W.partFor P d R ∈ W.X ∧ Domain d R ∧ covers d R ψ := by
    obtain ⟨S,hs,s⟩ := W.block hd ψ
    have gen : S ⊆ Rows d := by
      intro z hz
      obtain ⟨v,w,rfl⟩ := (s z).mp hz
      exact row_valid ψ v w
    obtain ⟨e,p⟩ := W.addBlockFor P hd hq tq dq hs gen (by
      intro z hz
      obtain ⟨v,w,rfl⟩ := (s z).mp hz
      exact deps v w)
    exact ⟨_,W.join hq hs,p,e,fun v w => ZFSet.mem_union.mpr (.inr ((s _).mpr ⟨v,w,rfl⟩))⟩
  induction φ with
  | falsum =>
    apply appendBlock _ W.empty p0 base
    simp [needs,row,key,syntaxCode,node,num_eq]
  | equal t r =>
    apply appendBlock _ W.empty p0 base
    simp [needs,row,key,syntaxCode,node,num_eq]
  | rel r t =>
    apply appendBlock _ W.empty p0 base
    cases r <;> simp [needs,row,key,syntaxCode,node,num_eq]
  | imp f g ih jh =>
    obtain ⟨R,hr,tr,dr,c⟩ := ih
    obtain ⟨S,hs,ts,ds,l⟩ := jh
    apply appendBlock _ (W.join hr hs) (W.partFor_join P tr ts) (domain_join dr ds)
    intro v w
    constructor
    · intro u j x y e h
      simp [row,syntaxCode,key,node] at h
      obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := h
      exact ⟨ZFSet.mem_union.mpr (.inl (c v w)),ZFSet.mem_union.mpr (.inr (l v w))⟩
    · intro u j x y e h
      simp [row,syntaxCode,key,node,num_eq] at h
  | @all k f ih =>
    obtain ⟨R,hr,tr,dr,c⟩ := ih
    apply appendBlock _ hr tr dr
    intro v w
    constructor
    · intro u j x y e h
      simp [row,syntaxCode,key,node,num_eq] at h
    · intro u j x y e h z hz
      simp [row,syntaxCode,key,node] at h
      obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := h
      have q := c v (Fin.snoc w ⟨z,hz⟩)
      rw [row,env_snoc,next_num] at q
      exact q

/-- A single arena covers every valuation at the root and is closed under
all child requests. Its exact true part and the valuation roster are in X. -/
theorem predicateTables (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k) :
    ∃ V R T : W.X,
      (∀ z, z ∈ V.val ↔ ∃ (v : Fin m → ↥d) (w : Fin k → ↥d), z = env v w) ∧
      Domain d R.val ∧ covers d R.val φ ∧ Rules W.X d P.val R.val T.val tags ∧
      (∀ z, z ∈ T.val ↔ z ∈ R.val ∧ z ∈ TrueRows P.val d) ∧
      ∀ (v : Fin m → ↥d) (w : Fin k → ↥d), row φ v w ∈ T.val ↔
        @BoundedFormula.Realize language _ (structureOn P.val d) _ _ φ v w := by
  obtain ⟨V,hv,vals⟩ := W.valuations hd m k
  obtain ⟨R,hr,ht,h,c⟩ := W.tablesFor P hd φ
  have rules := W.restrictedRulesFor P hd h
  exact ⟨⟨_,hv⟩,⟨_,hr⟩,⟨_,ht⟩,vals,h,c,rules,fun _ => W.mem_partFor P,
    fun v w => rules_agree W.tr hd hr rules φ v w (c v w)⟩

theorem validFor_iff (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) :
    ValidAt W.X d P.val (row φ v w) tags ↔
      @BoundedFormula.Realize language _ (structureOn P.val d) _ _ φ v w := by
  constructor
  · rintro ⟨R,T,h,r,t⟩
    exact (rules_agree W.tr hd R.property h φ v w r).mp t
  · intro t
    obtain ⟨_,R,T,_,_,r,h,_,q⟩ := W.predicateTables P hd φ
    exact ⟨R,T,h,r v w,(q v w).mpr t⟩

theorem predicate_truth_unique (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) (R T R' T' : W.X)
    (h : Rules W.X d P.val R.val T.val tags) (h' : Rules W.X d P.val R'.val T'.val tags)
    (r : row φ v w ∈ R.val) (r' : row φ v w ∈ R'.val) :
    row φ v w ∈ T.val ↔ row φ v w ∈ T'.val :=
  (rules_agree W.tr hd R.property h φ v w r).trans
    (rules_agree W.tr hd R'.property h' φ v w r').symm

/-- The raw rule relation intentionally allows extraneous rows. The full
interpreter validates both arities, the syntax and the exact environment. -/
def holdsFor (A d m k c e : ZFSet.{u}) : Prop :=
  m ∈ (ω : Ordinal).toZFSet ∧ k ∈ (ω : Ordinal).toZFSet ∧ W.accepted m k c ∧
    W.isEnv d m k e ∧ ValidAt W.X d A (key m k c e) tags

theorem holdsFor_iff (hd : d ∈ W.X) (he : e ∈ W.X) {c : ZFSet.{u}} :
    W.holdsFor P.val d (numeral m) (numeral k) c e ↔
      ∃ (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥d) (w : Fin k → ↥d),
        syntaxCode φ = c ∧ e = env v w ∧
          @BoundedFormula.Realize language _ (structureOn P.val d) _ _ φ v w := by
  constructor
  · rintro ⟨_,_,a,b,t⟩
    obtain ⟨φ,rfl,_⟩ := W.accepted_iff.mp a
    obtain ⟨v,w,rfl⟩ := (W.env_iff hd he).mp b
    exact ⟨φ,v,w,rfl,rfl,(W.validFor_iff P hd φ v w).mp t⟩
  · rintro ⟨φ,v,w,rfl,rfl,t⟩
    exact ⟨numeral_mem_omega _,numeral_mem_omega _,W.parse_complete φ,
      (W.env_iff hd he).mpr ⟨v,w,rfl⟩,(W.validFor_iff P hd φ v w).mpr t⟩

theorem holdsFor_row (hd : d ∈ W.X) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥d) (w : Fin k → ↥d) :
    W.holdsFor P.val d (numeral m) (numeral k) (syntaxCode φ) (env v w) ↔
      @BoundedFormula.Realize language _ (structureOn P.val d) _ _ φ v w :=
  ⟨fun h => (W.validFor_iff P hd φ v w).mp h.2.2.2.2, fun h =>
    (W.holdsFor_iff P hd (W.env_mem hd v w)).mpr ⟨φ,v,w,rfl,rfl,h⟩⟩

end World

namespace DP
variable {d n m k c e : Fn.{u} I}

theorem holdsFor (hd : DF d) (hm : DF m) (hk : DF k) (hc : DF c) (he : DF e) (ha : DF a) :
    DP (I := I) (fun W v => W.holdsFor (a W v) (d W v) (m W v) (k W v) (c W v) (e W v)) :=
  (hm.mem DF.omega).and ((hk.mem DF.omega).and ((accepted hm hk hc).and
    ((env hd hm hk he).and (validFor hd ha (hm.key hk hc he)))))

end DP

/-- Arguments are d, free width, bound width, syntax, environment, predicate. -/
def relativeCheckedSat : language.Formula (Fin 6) :=
  (DP.holdsFor (DF.var.{u} (I := Fin 6) 0) (DF.var 1) (DF.var 2) (DF.var 3) (DF.var 4) (DF.var 5)).choose

theorem relativeCheckedSat_iff (W : World.{u}) (D a b c e P : W.X) :
    relativeCheckedSat.{u}.Realize ![D,a,b,c,e,P] ↔
      ∃ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
        (v : Fin m → ↥D.val) (w : Fin k → ↥D.val),
        a.val = numeral m ∧ b.val = numeral k ∧ syntaxCode φ = c.val ∧ e.val = env v w ∧
          @BoundedFormula.Realize language _ (structureOn P.val D.val) _ _ φ v w := by
  have t : relativeCheckedSat.{u}.Realize ![D,a,b,c,e,P] ↔ W.holdsFor P.val D.val a.val b.val c.val e.val :=
    (DP.holdsFor (DF.var.{u} (I := Fin 6) 0) (DF.var 1) (DF.var 2) (DF.var 3) (DF.var 4) (DF.var 5)).choose_spec
      W ![D,a,b,c,e,P]
  rw [t]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := mem_ω.mp h.1
    obtain ⟨k,hk⟩ := mem_ω.mp h.2.1
    rw [hm,hk] at h
    obtain ⟨φ,v,w,g⟩ := (W.holdsFor_iff P D.property e.property).mp h
    exact ⟨m,k,φ,v,w,hm,hk,g⟩
  · rintro ⟨m,k,φ,v,w,ha,hb,h⟩
    rw [ha,hb]
    exact (W.holdsFor_iff P D.property e.property).mpr ⟨φ,v,w,h⟩

/-- Read a genuine row at exactly its free and bound widths. -/
theorem relativeCheckedSat_row (W : World.{u}) (D P : W.X) {m k : ℕ}
    (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D.val) (w : Fin k → ↥D.val) :
    relativeCheckedSat.{u}.Realize ![D,⟨_,W.num m⟩,⟨_,W.num k⟩,⟨_,W.code_mem φ⟩,
      ⟨_,W.env_mem D.property v w⟩,P] ↔
      @BoundedFormula.Realize language _ (structureOn P.val D.val) _ _ φ v w :=
  ((DP.holdsFor (DF.var.{u} (I := Fin 6) 0) (DF.var 1) (DF.var 2) (DF.var 3)
    (DF.var 4) (DF.var 5)).choose_spec W ![D,⟨_,W.num m⟩,⟨_,W.num k⟩,⟨_,W.code_mem φ⟩,
      ⟨_,W.env_mem D.property v w⟩,P]).trans (W.holdsFor_row P D.property φ v w)

namespace World
variable (W : World.{u})

/-- The head variable is supplied separately. In particular, when d is
empty this still checks the arity, code and parameter tuple. -/
def definesFor (A y d : ZFSet.{u}) : Prop :=
  ∃ n c p : W.X, n.val ∈ (ω : Ordinal).toZFSet ∧
    W.accepted (insert n.val n.val) (numeral 0) c.val ∧
    W.isTuple tailAddr d n.val p.val ∧
    ∀ x : W.X, x.val ∈ y ↔ x.val ∈ d ∧
      W.holdsFor A d (insert n.val n.val) (numeral 0) c.val
        (insert (ZFSet.pair (freeKey 0) x.val) p.val)

theorem definesFor_iff (P y d : W.X) :
    W.definesFor P.val y.val d.val ↔ DefinableOver P.val d.val y.val := by
  have test {n : ℕ} (φ : language.Formula (Fin (n+1))) (q : Fin n → ↥d.val) (x : d.val) :
      W.holdsFor P.val d.val (insert (numeral n) (numeral n)) (numeral 0) (syntaxCode φ)
          (insert (ZFSet.pair (freeKey 0) x.val) (tuple tailAddr q)) ↔
        @Formula.Realize language _ (structureOn P.val d.val) _ φ (Fin.cons x q) := by
    rw [← cons_env,← next_num]
    exact W.holdsFor_row P d.property φ (Fin.cons x q) Fin.elim0
  constructor
  · rintro ⟨n,c,p,hn,hc,hp,h⟩
    obtain ⟨a,ha⟩ := mem_ω.mp hn
    rw [ha,← next_num] at hc
    rw [ha] at hp h
    obtain ⟨φ,hφ,_⟩ := W.accepted_iff.mp hc
    obtain ⟨q,hq⟩ := (W.tuple_iff d.property p.property tail_inj).mp hp
    rw [← hφ,hq] at h
    refine ⟨fun z hz => ((h ⟨_,W.tr.mem_trans hz y.property⟩).mp hz).1,a,φ,q,?_⟩
    intro x
    exact (h ⟨_,W.tr.mem_trans x.property d.property⟩).trans
      ((and_iff_right x.property).trans (test φ q x))
  · rintro ⟨sub,n,φ,q,h⟩
    have hp := W.tuple_mem d.property tailAddr (fun i =>
      W.pair (W.num 0) (W.ins (W.num i) (W.num i))) q
    refine ⟨⟨_,W.num n⟩,⟨_,W.code_mem φ⟩,⟨_,hp⟩,numeral_mem_omega n,?_,
      (W.tuple_iff d.property hp tail_inj).mpr ⟨q,rfl⟩,?_⟩
    · have e := W.parse_complete φ
      rw [next_num] at e
      exact e
    · intro x
      constructor
      · intro hx
        have xd := sub hx
        exact ⟨xd,(test φ q ⟨_,xd⟩).mpr ((h ⟨_,xd⟩).mp hx)⟩
      · rintro ⟨xd,t⟩
        exact (h ⟨_,xd⟩).mpr ((test φ q ⟨_,xd⟩).mp t)

end World

theorem DP.definesFor (hy : DF f) (hd : DF g) (ha : DF a) :
    DP (I := I) (fun W v => W.definesFor (a W v) (f W v) (g W v)) := by
  have n := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have c := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have p := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have d := hd.up.up.up
  have a := DP.accepted (n.ins n) (DF.num 0) c
  have b := DP.tuple tailAddr (fun i => (DF.num 0).pair (i.ins i)) d n p
  have e := (((DF.num 0).pair (DF.num 0)).pair x).ins p.up
  have t := DP.holdsFor d.up (n.ins n).up (DF.num 0) c.up e ha.up.up.up.up
  have h := ((x.mem hy.up.up.up.up).iff ((x.mem d.up).and t)).all
  exact ((n.mem DF.omega).and (a.and (b.and h))).ex.ex.ex

/-- One formula in the ambient relative language. At (y,D,P), P supplies
the unary predicate of the interpreted structure on the members of D. -/
def relativeDefMember : language.Formula (Fin 3) :=
  (DP.definesFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

theorem World.realize_relativeDefMember (W : World.{u}) (y D P : W.X) :
    relativeDefMember.{u}.Realize ![y,D,P] ↔ DefinableOver P.val D.val y.val :=
  ((DP.definesFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec
    W ![y,D,P]).trans (W.definesFor_iff P y D)

end Inner
end IU.CardinalFoundation.Survival
