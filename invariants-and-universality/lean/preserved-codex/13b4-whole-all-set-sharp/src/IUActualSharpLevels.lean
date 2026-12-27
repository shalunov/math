import IUActualRelativeCutTemplate

/-! Internal tests in the membership reduct of Vκ. All formula codes, valuations and
level histories are checked there, including for an arbitrary predicate argument. -/

noncomputable section
namespace IU.CardinalFoundation.Silver

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside CutTemplate
open scoped Ordinal Cardinal
universe u
variable {κ : Cardinal.{u}} {I : Type} {m n : ℕ}

abbrev Cell (κ : Cardinal.{u}) := ↥(V κ)
abbrev Values (κ : Cardinal.{u}) (I : Type) := I → Cell κ

theorem small (_hk : κ.IsInaccessible) (A : ZFSet.{u}) {a : Ordinal.{u}} (ha : a < κ.ord) :
    levels A a ∈ V κ := by
  rw [ZFSet.mem_vonNeumann, observed.rank_eq]
  exact ha

def tuple {D : ZFSet.{u}} (v : Fin n → ↥D) := argumentGraph (fun i => (v i).val)

theorem tuple_mem (hk : κ.IsInaccessible) (D : Cell κ) (v : Fin n → ↥D.val) :
    tuple v ∈ V κ :=
  argumentGraph_mem hk fun j => (ZFSet.isTransitive_vonNeumann _).mem_trans (v j).prop D.prop

theorem tuple_iff (hk : κ.IsInaccessible) (D g : Cell κ) :
    VectorOf (V κ) (numeral n) D.val g.val ↔ ∃ v : Fin n → ↥D.val, g.val = tuple v := by
  rw [vector_iff hk (b := D) (g := g)]
  exact ⟨fun ⟨v,h,e⟩ => ⟨fun j => ⟨v j,h j⟩,e⟩,fun ⟨v,h⟩ =>
    ⟨fun j => (v j).val,fun j => (v j).prop,h⟩⟩

def Free (Z g e : ZFSet.{u}) : Prop :=
  ∀ p : Z, p.val ∈ e ↔ ∃ i y : Z, ZFSet.pair i.val y.val ∈ g ∧
    p.val = ZFSet.pair (ZFSet.pair (numeral 0) i.val) y.val

def Truth (Z D A n c g : ZFSet.{u}) : Prop :=
  ∃ e : Z, Free Z g e.val ∧ ValidAt Z D A (key n (numeral 0) c e.val) tags

def Prepend (Z x g h : ZFSet.{u}) : Prop :=
  ∀ p : Z, p.val ∈ h ↔ p.val = ZFSet.pair (numeral 0) x ∨
    ∃ i y : Z, ZFSet.pair i.val y.val ∈ g ∧ p.val = ZFSet.pair (insert i.val i.val) y.val

def Instance (Z D A n c g x : ZFSet.{u}) : Prop :=
  ∃ h : Z, Prepend Z x g h.val ∧ Truth Z D A (insert n n) c h.val

def Trace (Z om A D y : ZFSet.{u}) : Prop :=
  (∀ x : Z, x.val ∈ y → x.val ∈ D) ∧
  ∃ n c g : Z, n.val ∈ om ∧ Tree Z (insert n.val n.val) c.val ∧
    VectorOf Z n.val D g.val ∧ ∀ x : Z, x.val ∈ D →
      (x.val ∈ y ↔ Instance Z D A n.val c.val g.val x.val)

section
variable {g e d a l c x om : Values κ I → ZFSet.{u}} (hk : κ.IsInaccessible)
include hk
theorem free_def (hg : DefF g) (he : DefF e) :
    DefP (fun v => Free (V κ) (g v) (e v)) := by
  have p := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have i := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DefF.var (κ := κ) (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have k := ((DefF.numeral_const hk 0).pair i.lift hk).pair y hk
  exact ((p.mem he.lift).iff ((((i.lift.pair y hk).mem hg.lift.lift.lift).and
    (p.lift.lift.eq k)).ex.ex)).all

theorem truth_def (hd : DefF d) (ha : DefF a) (hl : DefF l) (hc : DefF c) (hg : DefF g) :
    DefP (fun v => Truth (V κ) (d v) (a v) (l v) (c v) (g v)) := by
  have p := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  exact ((free_def hk hg.lift p).and (DefP.sat hk hd.lift ha.lift
    (hl.lift.key (DefF.numeral_const hk 0) hc.lift p hk))).ex

theorem prepend_def (hx : DefF x) (hg : DefF g) (he : DefF e) :
    DefP (fun v => Prepend (V κ) (x v) (g v) (e v)) := by
  have p := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have i := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DefF.var (κ := κ) (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have k := ((i.insert i hk).lift.pair y hk)
  exact ((p.mem he.lift).iff ((p.eq ((DefF.numeral_const hk 0).pair hx.lift hk)).or
    ((((i.lift.pair y hk).mem hg.lift.lift.lift).and (p.lift.lift.eq k)).ex.ex))).all

theorem instance_def (hd : DefF d) (ha : DefF a) (hl : DefF l) (hc : DefF c)
    (hg : DefF g) (hx : DefF x) :
    DefP (fun v => Instance (V κ) (d v) (a v) (l v) (c v) (g v) (x v)) := by
  have p := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  exact ((prepend_def hk hx.lift hg.lift p).and
    (truth_def hk hd.lift ha.lift (hl.insert hl hk).lift hc.lift p)).ex

theorem trace_def (ho : DefF om) (ha : DefF a) (hd : DefF d) (hx : DefF x) :
    DefP (fun v => Trace (V κ) (om v) (a v) (d v) (x v)) := by
  have p := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have j (i : Fin 3) := DefF.var (κ := κ) (I := I ⊕ Fin 3) (.inr i)
  have q := DefF.var (κ := κ) (I := (I ⊕ Fin 3) ⊕ Fin 1) (.inr 0)
  have sub := ((p.mem hx.lift).imp (p.mem hd.lift)).all
  have tree := tree_def hk ((j 0).insert (j 0) hk) (j 1)
  have args := vector_def hk (j 0) (hd.reindex Sum.inl) (j 2)
  have atx := instance_def hk (hd.reindex Sum.inl).lift (ha.reindex Sum.inl).lift
    (j 0).lift (j 1).lift (j 2).lift q
  have read := ((q.mem (hd.reindex Sum.inl).lift).imp
    ((q.mem (hx.reindex Sum.inl).lift).iff atx)).all
  refine (sub.and (((j 0).mem (ho.reindex Sum.inl)).and (tree.and (args.and read))).exs).congr
    fun _ => and_congr Iff.rfl ?_
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,w 2,h⟩,fun ⟨i,c',p',h⟩ => ⟨![i,c',p'],h⟩⟩
end

section
variable (hk : κ.IsInaccessible) (D A : Cell κ)
include hk

theorem free_iff (v : Fin n → ↥D.val) (e : Cell κ) :
    Free (V κ) (tuple v) e.val ↔ e.val = env v (default : Fin 0 → ↥D.val) := by
  have ok (p : V κ) : p.val ∈ env v (default : Fin 0 → ↥D.val) ↔
      ∃ i y : V κ, ZFSet.pair i.val y.val ∈ tuple v ∧
        p.val = ZFSet.pair (ZFSet.pair (numeral 0) i.val) y.val := by
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_graph.mp h
      cases j with
      | inl k => exact ⟨⟨_,nat_mem hk k.val⟩,⟨_,(ZFSet.isTransitive_vonNeumann _).mem_trans
          (v k).prop D.prop⟩,(mem_argumentGraph k _).mpr rfl,hj.symm⟩
      | inr k => exact Fin.elim0 k
    · rintro ⟨i,y,h,r⟩
      obtain ⟨j,hj,hy⟩ := pair_mem_graph.mp h
      rw [r,← hj,← hy]
      exact mem_graph.mpr ⟨.inl j.down,rfl⟩
  exact ⟨fun h => ext_in e.prop (env_small hk D.prop v) fun p => (h p).trans (ok p).symm,
    fun eq p => by rw [eq]; exact ok p⟩

theorem truth_iff (φ : language.Formula (Fin n)) (v : Fin n → ↥D.val) :
    Truth (V κ) D.val A.val (numeral n) (syntaxCode φ) (tuple v) ↔
      @Formula.Realize language _ (structureOn A.val D.val) _ φ v := by
  have h := satisfaction hk D.prop A.prop φ v default
  rw [realize_sat] at h
  constructor
  · rintro ⟨e,he,hv⟩
    rw [(free_iff hk D v e).mp he] at hv
    exact h.mp hv
  · intro hv
    exact ⟨⟨_,env_small hk D.prop v⟩,(free_iff hk D v _).mpr rfl,h.mpr hv⟩

theorem prepend_iff (x : D.val) (v : Fin n → ↥D.val) (e : Cell κ) :
    Prepend (V κ) x.val (tuple v) e.val ↔ e.val = tuple (Fin.cons x v) := by
  have ok (p : V κ) : p.val ∈ tuple (Fin.cons x v) ↔
      p.val = ZFSet.pair (numeral 0) x.val ∨ ∃ i y : V κ,
        ZFSet.pair i.val y.val ∈ tuple v ∧ p.val = ZFSet.pair (insert i.val i.val) y.val := by
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_graph.mp h
      obtain ⟨j⟩ := j
      cases j using Fin.cases with
      | zero => exact Or.inl hj.symm
      | succ k =>
        refine Or.inr ⟨⟨_,nat_mem hk k.val⟩,⟨_,(ZFSet.isTransitive_vonNeumann _).mem_trans
          (v k).prop D.prop⟩,(mem_argumentGraph k _).mpr rfl,?_⟩
        change ZFSet.pair (numeral (k.val+1)) (Fin.cons (α := fun _ => ↥D.val) x v k.succ).val = _ at hj
        rw [Internal.next_num,Fin.cons_succ] at hj
        exact hj.symm
    · rintro (h|⟨i,y,h,r⟩)
      · exact mem_graph.mpr ⟨⟨0⟩,h.symm⟩
      obtain ⟨j,hj,hy⟩ := pair_mem_graph.mp h
      rw [r,← hj,← hy]
      refine mem_graph.mpr ⟨⟨j.down.succ⟩,?_⟩
      change ZFSet.pair (numeral (j.down.val+1)) (Fin.cons (α := fun _ => ↥D.val) x v j.down.succ).val = _
      rw [Internal.next_num,Fin.cons_succ]
  exact ⟨fun h => ext_in e.prop (tuple_mem hk D (Fin.cons x v)) fun p => (h p).trans (ok p).symm,
    fun eq p => by rw [eq]; exact ok p⟩

theorem instance_iff (φ : language.Formula (Fin (n+1))) (v : Fin n → ↥D.val) (x : D.val) :
    Instance (V κ) D.val A.val (numeral n) (syntaxCode φ) (tuple v) x.val ↔
      @Formula.Realize language _ (structureOn A.val D.val) _ φ (Fin.cons x v) := by
  rw [← truth_iff hk D A]
  constructor
  · rintro ⟨e,he,hv⟩
    rwa [(prepend_iff hk D x v e).mp he,← Internal.next_num] at hv
  · intro hv
    rw [Internal.next_num] at hv
    exact ⟨⟨_,tuple_mem hk D (Fin.cons x v)⟩,(prepend_iff hk D x v _).mpr rfl,hv⟩

theorem trace_iff (y : Cell κ) :
    Trace (V κ) (ω : Ordinal).toZFSet A.val D.val y.val ↔ DefinableOver A.val D.val y.val := by
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  constructor
  · rintro ⟨s,i,c,g,hi,hc,hg,h⟩
    obtain ⟨l,he⟩ := Internal.mem_ω.mp hi
    rw [he] at hc hg h
    rw [← Internal.next_num] at hc
    obtain ⟨φ,hφ⟩ := (tree_iff hk c).mp hc
    obtain ⟨v,hv⟩ := (tuple_iff hk D g).mp hg
    rw [← hφ,hv] at h
    exact ⟨fun _ hz => s ⟨_,tr.mem_trans hz y.prop⟩ hz,l,φ,v,fun x =>
      (h ⟨_,tr.mem_trans x.prop D.prop⟩ x.prop).trans (instance_iff hk D A φ v x)⟩
  · rintro ⟨s,l,φ,v,h⟩
    refine ⟨fun _ hz => s hz,⟨_,nat_mem hk l⟩,⟨_,syntax_in_V hk φ⟩,⟨_,tuple_mem hk D v⟩,
      numeral_mem_omega l,?_,(tuple_iff hk D _).mpr ⟨v,rfl⟩,?_⟩
    · change Tree _ (insert (numeral l) (numeral l)) _
      rw [← Internal.next_num]
      exact (tree_iff hk _).mpr ⟨φ,rfl⟩
    · intro x hx
      exact (h ⟨_,hx⟩).trans (instance_iff hk D A φ v ⟨_,hx⟩).symm
end

/-- A uniform recurrence covering the empty ordinal, successors and limits. -/
theorem union_def (A : ZFSet.{u}) (a : Ordinal.{u}) (y : ZFSet.{u}) :
    y ∈ levels A a ↔ ∃ b < a, DefinableOver A (levels A b) y := by
  constructor
  · induction a using Ordinal.limitRecOn with
    | zero => rw [observed.zero]; exact fun h => (ZFSet.notMem_empty _ h).elim
    | add_one a => exact fun h => ⟨a,lt_add_one a,(observed.succ A a y).mp h⟩
    | limit a ha ih =>
      intro h
      obtain ⟨b,hb,hy⟩ := (observed.limit_iff A ha _).mp h
      obtain ⟨c,hc,h⟩ := ih b hb hy
      exact ⟨c,hc.trans hb,h⟩
  · rintro ⟨b,hb,h⟩
    exact observed.monotone A (show b+1 ≤ a by
      rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hb) ((observed.succ A b y).mpr h)

def Recurs (Z om A d g : ZFSet.{u}) : Prop :=
  ∀ i D : Z, i.val ∈ d → ZFSet.pair i.val D.val ∈ g → ∀ y : Z, y.val ∈ D.val ↔
    ∃ j B : Z, j.val ∈ i.val ∧ ZFSet.pair j.val B.val ∈ g ∧ Trace Z om A B.val y.val

def Level (Z om A a Y : ZFSet.{u}) : Prop :=
  ∃ g : Z, VectorOf Z (insert a a) (insert Y Y) g.val ∧
    Recurs Z om A (insert a a) g.val ∧ ZFSet.pair a Y ∈ g.val

section
variable {o a d g : Values κ I → ZFSet.{u}} (hk : κ.IsInaccessible)
include hk

theorem recurs_def (ho : DefF o) (ha : DefF a) (hd : DefF d) (hg : DefF g) :
    DefP (fun v => Recurs (V κ) (o v) (a v) (d v) (g v)) := by
  have i := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have D := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DefF.var (κ := κ) (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have j := DefF.var (κ := κ) (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have B := DefF.var (κ := κ) (I := ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := trace_def hk ho.lift.lift.lift.lift.lift ha.lift.lift.lift.lift.lift B y.lift.lift
  have prev := ((j.lift.mem i.lift.lift.lift.lift).and
    (((j.lift.pair B hk).mem hg.lift.lift.lift.lift.lift).and t)).ex.ex
  exact ((i.lift.mem hd.lift.lift).imp (((i.lift.pair D hk).mem hg.lift.lift).imp
    ((y.mem D.lift).iff prev).all)).all.all

theorem level_def (ho : DefF o) (ha : DefF a) (hd : DefF d) (hg : DefF g) :
    DefP (fun v => Level (V κ) (o v) (a v) (d v) (g v)) := by
  have j := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have idx := (hd.insert hd hk).lift
  exact ((vector_def hk idx (hg.insert hg hk).lift j).and
    ((recurs_def hk ho.lift ha.lift idx j).and ((hd.lift.pair hg.lift hk).mem j))).ex
end

theorem level_iff (hk : κ.IsInaccessible) (A Y : Cell κ) {a : Ordinal.{u}} (ha : a < κ.ord) :
    Level (V κ) (ω : Ordinal).toZFSet A.val a.toZFSet Y.val ↔ Y.val = levels A.val a := by
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  have hsucc := (Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt ha
  have plus : insert Y.val Y.val ∈ V κ :=
    ((DefF.var (κ := κ) (0 : Fin 1)).insert (DefF.var 0) hk).1 ![Y]
  let d : Cell κ := ⟨_,ord_mem hsucc⟩
  let out : Cell κ := ⟨_,plus⟩
  unfold Level
  rw [← Ordinal.toZFSet_add_one]
  constructor
  · rintro ⟨g,hg,step,h⟩
    have hf := (vector_func (l := d) (d' := out) (g := g)).mp hg
    have eq (b : Ordinal.{u}) (hb : b < a+1) (B : Cell κ)
        (row' : ZFSet.pair b.toZFSet B.val ∈ g.val) : B.val = levels A.val b := by
      induction b using (wellFounded_lt (α := Ordinal.{u})).induction generalizing B with
      | h b ih =>
        have r := step ⟨_,ord_mem (hb.trans hsucc)⟩ B (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb) row'
        apply ext_in B.prop (small hk A.val (hb.trans hsucc))
        intro y
        rw [union_def,r]
        constructor
        · rintro ⟨j,t,hj,ht,hdef⟩
          obtain ⟨j',hj',e⟩ := Ordinal.mem_toZFSet_iff.mp hj
          rw [← e] at ht
          have he := ih j' hj' (hj'.trans hb) t ht
          exact ⟨j',hj',he ▸ (trace_iff hk t A y).mp hdef⟩
        · rintro ⟨j,hj,ht⟩
          obtain ⟨z,hz,_⟩ := hf.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hj.trans hb))
          let t : Cell κ := ⟨z,tr.mem_trans (ZFSet.pair_mem_prod.mp (hf.1 hz)).2 plus⟩
          exact ⟨⟨_,ord_mem ((hj.trans hb).trans hsucc)⟩,t,Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,
            hz,(trace_iff hk t A y).mpr (by rw [ih j hj (hj.trans hb) t hz]; exact ht)⟩
    exact eq a (lt_add_one a) Y h
  · intro e
    let f (i : (a+1).ToType) := levels A.val i
    have hf (i) : f i ∈ out.val := by
      change levels A.val _ ∈ insert Y.val Y.val
      rw [e,ZFSet.mem_insert_iff]
      have hi : (i : Ordinal) ≤ a := by
        rw [← Order.lt_succ_iff,Order.succ_eq_add_one]
        exact i.toOrd.prop
      exact hi.eq_or_lt.imp (congrArg (levels A.val)) (observed.mem_of_lt A.val)
    let g : Cell κ := ⟨_,ordGraph_mem hk hsucc plus hf⟩
    have read (b : Ordinal.{u}) (hb : b < a+1) (z : ZFSet.{u}) :
        ZFSet.pair b.toZFSet z ∈ g.val ↔ levels A.val b = z := by
      have r := pair_mem_ordGraph f (Ordinal.ToType.mk ⟨b,hb⟩) z
      simpa only [f,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using r
    refine ⟨g,(vector_func (l := d) (d' := out) (g := g)).mpr (ordGraph_isFunc hf),?_,
      (read _ (lt_add_one a) _).mpr e.symm⟩
    intro i D hi hD y
    obtain ⟨b,hb,he⟩ := Ordinal.mem_toZFSet_iff.mp hi
    rw [← he] at hD ⊢
    rw [← (read b hb _).mp hD,union_def]
    constructor
    · rintro ⟨j,hj,ht⟩
      have lt := (hj.trans hb).trans hsucc
      exact ⟨⟨_,ord_mem lt⟩,⟨_,small hk A.val lt⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,
        (read _ (hj.trans hb) _).mpr rfl,(trace_iff hk _ A y).mpr ht⟩
    · rintro ⟨j,t,hj,ht,hdef⟩
      obtain ⟨j',hj',ej⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [← ej] at ht
      exact ⟨j',hj',by rw [(read _ (hj'.trans hb) _).mp ht]; exact (trace_iff hk t A y).mp hdef⟩

end IU.CardinalFoundation.Silver
