import IUActualRelativeTwoTracks

/-!
# Finite truth with an independent predicate in the same relative level

The interpreting structure remains (X, ∈, W.A). Its third Def argument is an
ordinary element P of X. At a row over d the interpreted predicate means
membership in P, including when d is empty or is not transitive.

Use the original syntax, environments, rule clauses, valuation blocks and
domain closure. The restriction of truth to each block is obtained by
Separation with the two parameters d and P. No roster of all formulas or
global truth set is required to be in X.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Mark IndiscernibleTerms Inside
open scoped Ordinal
universe u
attribute [local instance] structureOnX
variable {I : Type} {f g a : Fn.{u} I}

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
in each of the two old tablesFor certifies its truth. -/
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

/-- A single Separation instance reads certificatesFor inside X, including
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
  obtain ⟨s,form⟩ := W.H.separation W.inc W.good W.bound W.small ⟨_,hu⟩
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

end IU.CardinalFoundation.Relative.Internal

namespace IU.CardinalFoundation.Relative
open FirstOrder FirstOrder.Language Mark IndiscernibleTerms Internal
universe u

attribute [local instance] Internal.structureOnX

/-- One formula in the ambient relative language. At (y,D,P), P supplies
the unary predicate of the interpreted structure on the members of D. -/
def relativeDefMember : language.Formula (Fin 3) :=
  (DP.definesFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose

theorem Internal.World.realize_relativeDefMember (W : World.{u}) (y D P : W.X) :
    relativeDefMember.{u}.Realize ![y,D,P] ↔ DefinableOver P.val D.val y.val :=
  ((DP.definesFor (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec
    W ![y,D,P]).trans (W.definesFor_iff P y D)

theorem LevelObservation.realize_relativeDefMember
    {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Cardinal.{u}}
    {A : ZFSet.{u}} {γ : Ordinal.{u}} (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord) (hA : A ⊆ γ.toZFSet) (hγ : γ < κ.ord)
    (y D P : level A κ.ord) :
    @Formula.Realize language _ (structureOn A (level A κ.ord)) _
      relativeDefMember.{u} ![y,D,P] ↔ DefinableOver P.val D.val y.val :=
  World.realize_relativeDefMember ⟨level,A,κ,γ,H,hκ,good,hA,hγ⟩ y D P

variable {α : Type} {k : ℕ}

/-- Replace the unary relation by membership in a designated free variable.
This commutes with entering a binder since bound levels are unchanged. -/
def predicateAt (j : α) :
    ∀ {k : ℕ}, language.BoundedFormula α k → language.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t s => .equal t s
  | _, .rel Rel.mem ts => .rel Rel.mem ts
  | _, .rel Rel.pred ts =>
    Relations.boundedFormula₂ (L := language) Rel.mem (ts 0) (.var (.inl j))
  | _, .imp φ ψ => .imp (predicateAt j φ) (predicateAt j ψ)
  | _, .all φ => .all (predicateAt j φ)

theorem predicateAt_term (A P X : ZFSet.{u}) (v : α → ↥X) (t : language.Term α) :
    @Term.realize language ↥X (structureOn A X) _ v t =
      @Term.realize language ↥X (structureOn P X) _ v t := by
  cases t with
  | var i => rfl
  | func f _ => exact Empty.elim f

theorem realize_predicateAt (A X : ZFSet.{u}) (j : α) (v : α → ↥X)
    (φ : language.BoundedFormula α k) (w : Fin k → ↥X) :
    @BoundedFormula.Realize language ↥X (structureOn A X) _ _ (predicateAt j φ) v w ↔
    @BoundedFormula.Realize language ↥X (structureOn (v j).val X) _ _ φ v w := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
    simp only [predicateAt, BoundedFormula.Realize, predicateAt_term A (v j).val X]
  | rel R ts =>
    cases R with
    | mem =>
      simp only [predicateAt, BoundedFormula.Realize, predicateAt_term A (v j).val X]
      exact Iff.rfl
    | pred =>
      simp only [predicateAt, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl,
        predicateAt_term A (v j).val X]
      exact Iff.rfl
  | imp _ _ h g => exact imp_congr (h w) (g w)
  | all _ h => exact forall_congr' fun x => h (Fin.snoc w x)

/-- Put D at position one, the independent predicate at two, and the
parameters from D after them. The distinguished argument stays at zero.
The original relative restriction guards all quantifiers by D. -/
theorem Internal.World.relativeDefinableOver_mem (W : World.{u}) (D P : W.X)
    {z : ZFSet.{u}} (hz : DefinableOver P.val D.val z) : z ∈ W.X := by
  let X := W.X
  let := structureOn W.A X
  obtain ⟨sub,n,φ,p,h⟩ := hz
  have tr := W.tr
  let lift : ↥D.val → ↥X := fun x => ⟨_, tr.mem_trans x.property D.property⟩
  let σ : Fin (n+1) → Fin (n+3) := Fin.cons 0 (fun i => i.succ.succ.succ)
  let q : Fin (n+2) → ↥X := Fin.cons D (Fin.cons P (lift ∘ p))
  let ψ : language.Formula (Fin (n+3)) := predicateAt 2 (within σ 1 φ)
  obtain ⟨s,hs⟩ := W.H.separation W.inc W.good W.bound W.small D q ψ
  have test (x : D.val) : ψ.Realize (Fin.cons (lift x) q) ↔ x.val ∈ z := by
    refine (realize_predicateAt W.A X 2 (Fin.cons (lift x) q) (within σ 1 φ) default).trans
      (Iff.trans ?_ (h x).symm)
    apply realize_within P.val X tr D σ 1 (Fin.cons (lift x) q) (Fin.cons x p) rfl _
      φ default default (fun i => Fin.elim0 i)
    intro i
    cases i using Fin.cases <;> rfl
  suffices s.val = z from this ▸ s.property
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    obtain ⟨hd,t⟩ := (hs ⟨_,tr.mem_trans hy s.property⟩).mp hy
    exact (test ⟨_,hd⟩).mp t
  · intro hy
    have hd := sub hy
    exact (hs (lift ⟨_,hd⟩)).mpr ⟨hd,(test ⟨_,hd⟩).mpr hy⟩

/-- In the marked application, existentially bind the five outputs of
the original two-track reader. Feed the unmarked predicate to Def. -/
def decodedDefMember : language.Formula (Fin 2) :=
  let args : Fin 3 → Fin 2 ⊕ Fin 5 := ![.inl 0,.inl 1,.inr 4]
  (twoTracksFormula.{u}.relabel Sum.inr ⊓ relativeDefMember.{u}.relabel args).iExs (Fin 5)

theorem Internal.World.realize_decodedDefMember (W : World.{u}) (y D : W.X) :
    decodedDefMember.{u}.Realize ![y,D] ↔
      ∃ v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v ∧
        DefinableOver (v 4).val D.val y.val := by
  rw [decodedDefMember,Formula.realize_iExs]
  refine exists_congr fun v => ?_
  have args : Sum.elim ![y,D] v ∘ (![.inl 0,.inl 1,.inr 4] : Fin 3 → Fin 2 ⊕ Fin 5) =
      ![y,D,v 4] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rw [Fin.eq_zero i]; rfl
  rw [Formula.realize_inf,Formula.realize_relabel,Formula.realize_relabel,
    Sum.elim_comp_inr,args,W.realize_relativeDefMember]

/-- No membership premise for A is needed. The same decoded witness serves
every D, every truth row and every individual separation in the level. -/
theorem Internal.World.decodedPredicateTruth (W : World.{u}) {a γ : Ordinal.{u}} {A : ZFSet.{u}}
    (E : a.ToType → a.ToType → Prop) (r : a.ToType) (hA : A ⊆ γ.toZFSet)
    (hB : W.A = TwoTracks.pack E r γ A) :
    ∃ P : W.X, P.val = A ∧
      (∀ v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v → v 4 = P) ∧
      ∀ D : W.X,
        (∀ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
          (v : Fin m → ↥D.val) (w : Fin k → ↥D.val),
          relativeCheckedSat.{u}.Realize ![D,⟨_,W.num m⟩,⟨_,W.num k⟩,⟨_,W.code_mem φ⟩,
            ⟨_,W.env_mem D.property v w⟩,P] ↔
          @BoundedFormula.Realize language _ (structureOn A D.val) _ _ φ v w) ∧
        (∀ y : W.X, relativeDefMember.{u}.Realize ![y,D,P] ↔ DefinableOver A D.val y.val) ∧
        (∀ y : W.X, decodedDefMember.{u}.Realize ![y,D] ↔ DefinableOver A D.val y.val) ∧
        (∀ z : ZFSet.{u}, DefinableOver A D.val z → z ∈ W.X) := by
  obtain ⟨v,hv,uniq⟩ := W.unique_twoTracks E r hA hB
  have hp := ((W.twoTracksFormula_iff E r hA hB v).mp hv).2.2.2.2
  refine ⟨v 4,hp,fun l hl => congrFun (uniq l hl) 4,?_⟩
  intro D
  rw [← hp]
  refine ⟨fun _ _ φ s t => relativeCheckedSat_row W D (v 4) φ s t,
    fun y => W.realize_relativeDefMember y D (v 4),?_,
    fun _ => W.relativeDefinableOver_mem D (v 4)⟩
  intro y
  rw [W.realize_decodedDefMember]
  constructor
  · rintro ⟨l,hl,h⟩
    rwa [uniq l hl] at h
  · exact fun h => ⟨v,hv,h⟩

end IU.CardinalFoundation.Relative
