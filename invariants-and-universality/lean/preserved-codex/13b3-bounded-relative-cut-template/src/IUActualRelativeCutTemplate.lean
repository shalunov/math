import IUActualRelativeSamePointSkolem

/-!
# A bounded source for the structural Skolem theory

The source cut is the original point at index ω. All tests use initial
finite segments of this one sequence, including the empty segment.
The membership reduct of Vκ verifies truth on that small cut.
-/

noncomputable section
namespace IU.CardinalFoundation.CutTemplate

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside
open scoped Ordinal Cardinal
universe u

/-- Ordinary two-relation relative constructibility with the actual power set at a successor. -/
def levels (A : ZFSet.{u}) (a : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) a ∅
    (fun _ D => ZFSet.sep (DefinableOver A D) (ZFSet.powerset D))
    (fun i _ ih => ZFSet.iUnion fun j : Set.Iio i => ih j.val j.property)

theorem observed : LevelObservation levels.{u} where
  zero := by intro A; rw [levels, Ordinal.limitRecOn_zero]
  succ := by
    intro A a y
    rw [levels, Ordinal.limitRecOn_add_one, ZFSet.mem_sep, ZFSet.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1,h⟩⟩
  limit := by intro A a h; rw [levels, Ordinal.limitRecOn_limit _ _ _ _ h]; rfl

def omegaIndex : Index.{u} :=
  Ordinal.ToType.mk ⟨ω, Ordinal.omega0_lt_omega_one⟩

def finiteSlot {n : ℕ} (i : Fin n) : (ω : Ordinal.{u}).ToType :=
  Ordinal.ToType.mk ⟨i.val, Ordinal.natCast_lt_omega0 _⟩

def initial (i : (ω : Ordinal.{u}).ToType) : Index.{u} :=
  Ordinal.ToType.mk ⟨i, i.toOrd.property.trans Ordinal.omega0_lt_omega_one⟩

theorem initial_lt (i : (ω : Ordinal.{u}).ToType) : initial i < omegaIndex :=
  Ordinal.ToType.mk.strictMono i.toOrd.property

def first (n : ℕ) : Fin n → Index.{u} := initial ∘ finiteSlot

theorem increasing (n : ℕ) : StrictMono (first.{u} n) := by
  intro i j h
  have hs : finiteSlot.{u} i < finiteSlot j := Ordinal.ToType.mk.strictMono
    (show (i.val : Ordinal.{u}) < (j.val : Ordinal.{u}) from Nat.cast_lt.mpr h)
  exact Ordinal.ToType.mk.strictMono ((@Ordinal.ToType.mk ω).symm.strictMono hs)

section
variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {γ : Ordinal.{u}} {κ : Cardinal.{u}} {n m : ℕ}
  [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  (B : Bank skolemLanguage.{u} (level A κ.ord) (γ+1).ToType)

def cut : ZFSet.{u} := level A (B.point omegaIndex).val.rank

variable (H : LevelObservation level) (G : Generated level B)
  (E : SourceExpansion skolemLanguage (level A κ.ord) A level) (U : B.Unary A)
  (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (hA : A ∈ V κ)
  (e : Elementary A (cut B) A (level A κ.ord))

include H in
theorem cut_mem : cut B ∈ V κ := by
  rw [ZFSet.mem_vonNeumann, cut, H.rank_eq]
  have h := ZFSet.rank_lt_of_mem (B.point omegaIndex).property
  rwa [H.rank_eq] at h

abbrev FinTerm (γ : Ordinal.{u}) (n : ℕ) :=
  skolemLanguage.{u}.Term (Fin n ⊕ (γ+1).ToType)

def valAt (t : FinTerm γ n) : ↥(level A κ.ord) :=
  t.realize (Sum.elim (B.point ∘ first n) B.param)

include H G in
theorem valAt_mem (t : FinTerm γ n) : (valAt B t).val ∈ cut B := by
  induction t with
  | var i =>
    cases i with
    | inl i =>
      apply H.toZFSet_subset A (B.point omegaIndex).val.rank
      rw [(G.ord _).toZFSet_rank_eq]
      exact G.increasing _ _ (initial_lt (finiteSlot i))
    | inr i => exact G.cuts.param omegaIndex i
  | func k xs ih => exact G.cuts.app omegaIndex k (fun j => valAt B (xs j)) ih

def arg (t : FinTerm γ n) : ↥(cut B) := ⟨valAt B t, valAt_mem B H G t⟩

def cutRow (t : TestIndex γ) : ZFSet.{u} :=
  row t.2.2.1 (arg B H G ∘ t.2.2.2) default

theorem cutRow_mem (t : TestIndex γ) (h : κ.IsInaccessible) :
    cutRow B H G t ∈ V κ := row_mem _ _ _ h (cut_mem B H)

include e hκ hA E U in
theorem row_truth (t : TestIndex γ) :
    Holds κ (satFormula hκ)
      ![⟨_,cut_mem B H⟩, ⟨A,hA⟩, ⟨_,cutRow_mem B H G t hκ⟩] ↔ B.truth A t := by
  obtain ⟨n,m,φ,ts⟩ := t
  exact (satisfaction hκ (cut_mem B H) hA φ (arg B H G ∘ ts) default).trans
    ((e.choose_spec φ (arg B H G ∘ ts)).symm.trans
      (Bank.truth_at U E.sep_ok E.witness φ ts (first n) (increasing n)).symm)

/- The same ordinal labels and the same first ω points, as set functions in Vκ. -/
include H G hκ hγ in
theorem inputs :
    (∃ g ∈ V κ, ZFSet.IsFunc (ω : Ordinal.{u}).toZFSet (cut B) g ∧
      ∀ (i : (ω : Ordinal.{u}).ToType) y,
        ZFSet.pair (i : Ordinal).toZFSet y ∈ g ↔ (B.point (initial i)).val = y) ∧
    (∃ g ∈ V κ, ZFSet.IsFunc (γ+1).toZFSet (cut B) g ∧
      ∀ (i : (γ+1).ToType) y,
        ZFSet.pair (i : Ordinal).toZFSet y ∈ g ↔ (i : Ordinal).toZFSet = y) := by
  have hw : (ω : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact hκ.aleph0_lt
  have hi (i : (ω : Ordinal.{u}).ToType) : (B.point (initial i)).val ∈ cut B := by
    apply H.toZFSet_subset A (B.point omegaIndex).val.rank
    rw [(G.ord _).toZFSet_rank_eq]
    exact G.increasing _ _ (initial_lt i)
  have hj (i : (γ+1).ToType) : (i : Ordinal).toZFSet ∈ cut B := by
    rw [← G.names i]
    exact G.cuts.param omegaIndex i
  exact ⟨⟨_, ordGraph_mem hκ hw (cut_mem B H) hi, ordGraph_isFunc hi,
      pair_mem_ordGraph _⟩,
    ⟨_, ordGraph_mem hκ ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ)
      (cut_mem B H) hj, ordGraph_isFunc hj, pair_mem_ordGraph _⟩⟩

/-- A single graph of evaluations of all finite terms with positions in ω. -/
def evalGraph : ZFSet.{u} :=
  graph (bankTermCode ω γ) (fun t => (B.eval initial t).val)

include H G in
theorem evalGraph_func :
    ZFSet.IsFunc (termDomain ω γ) (cut B) (evalGraph B) :=
  graph_isFunc (termCode_injective (variableCode_injective ω γ)) fun t =>
    Bank.eval_before G.ord G.increasing H G.cuts t initial omegaIndex (fun j _ => initial_lt j)

include H G hκ hγ in
theorem evalGraph_mem : evalGraph B ∈ V κ := by
  have hw : (ω : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact hκ.aleph0_lt
  exact (ZFSet.isTransitive_vonNeumann _).mem_trans
    (ZFSet.mem_funs.mpr (evalGraph_func B H G))
    (funs_mem hκ (termDomain_mem hκ hγ hw) (cut_mem B H))

def extend (t : FinTerm γ n) : Terms skolemLanguage.{u} (γ+1).ToType ω :=
  t.relabel (Sum.map finiteSlot id)

theorem extend_code (t : FinTerm γ n) :
    bankTermCode ω γ (extend t) = termCode (testVariable γ n) t := by
  induction t with
  | var i =>
    cases i with
    | inr j => rfl
    | inl i =>
      have hf : (finiteSlot.{u} i : Ordinal) = i.val := by
        exact congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
      change ZFSet.pair _ (ZFSet.pair _ (finiteSlot.{u} i : Ordinal).toZFSet) = _
      rw [hf]
      rfl
  | func f xs ih =>
    simp only [bankTermCode, extend, Term.relabel, termCode] at ih ⊢
    rw [funext ih]

theorem evalGraph_read (t : FinTerm γ n) (z : ZFSet.{u}) :
    ZFSet.pair (termCode (testVariable γ n) t) z ∈ evalGraph B ↔
      (valAt B t).val = z := by
  rw [← extend_code, evalGraph, graph_read (termCode_injective (variableCode_injective ω γ))]
  simp only [Bank.eval, extend, Term.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  rfl

/-- Apply the set graph of finite terms to the syntactic vector of arguments.
The output is an exact assignment, with no extraneous entries. -/
def Reads (W g ts v : ZFSet.{u}) : Prop :=
  ∀ p : W, p.val ∈ v ↔ ∃ i t y : W, ZFSet.pair i.val t.val ∈ ts ∧
    ZFSet.pair t.val y.val ∈ g ∧ p.val = ZFSet.pair (ZFSet.pair (numeral 0) i.val) y.val

theorem reads_def {I : Type} {g ts v : (I → ↥(V κ)) → ZFSet.{u}}
    (hk : κ.IsInaccessible) (hg : DefF g) (ht : DefF ts) (hv : DefF v) :
    DefP (fun r => Reads (V κ) (g r) (ts r) (v r)) := by
  have p := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have f (j : Fin 3) := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 3) (.inr j)
  have z := ((DefF.numeral_const hk 0).pair (f 0) hk).pair (f 2) hk
  have test := (((f 0).pair (f 1) hk).mem (ht.lift.reindex Sum.inl)).and
    ((((f 1).pair (f 2) hk).mem (hg.lift.reindex Sum.inl)).and
      ((p.reindex Sum.inl).eq z))
  refine ((p.mem hv.lift).iff test.exs).all.congr fun r => forall_congr' fun x =>
    iff_congr Iff.rfl ?_
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,w 2,h⟩,fun ⟨i,t,y,h⟩ => ⟨![i,t,y],h⟩⟩

def vector (ts : Fin m → FinTerm γ n) : ZFSet.{u} :=
  argumentGraph fun j => termCode (testVariable γ n) (ts j)

theorem env_small {D : ZFSet.{u}} (hk : κ.IsInaccessible) (hd : D ∈ V κ)
    (v : Fin m → ↥D) : env v (default : Fin 0 → ↥D) ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset (env_sub _ _)
    (prod_mem hk (prod_mem hk (omega_mem hk) (omega_mem hk)) hd)

include hκ hγ in
theorem reads_iff (ts : Fin m → FinTerm γ n) (v : V κ) :
    Reads (V κ) (evalGraph B) (vector ts) v.val ↔
      v.val = env (arg B H G ∘ ts) (default : Fin 0 → ↥(cut B)) := by
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  have hm (p : V κ) :
      p.val ∈ env (arg B H G ∘ ts) (default : Fin 0 → ↥(cut B)) ↔
      ∃ i t y : V κ, ZFSet.pair i.val t.val ∈ vector ts ∧ ZFSet.pair t.val y.val ∈ evalGraph B ∧
        p.val = ZFSet.pair (ZFSet.pair (numeral 0) i.val) y.val := by
    constructor
    · intro hp
      obtain ⟨j,hj⟩ := mem_graph.mp hp
      cases j with
      | inr j => exact Fin.elim0 j
      | inl j =>
        exact ⟨⟨_,nat_mem hκ j.val⟩,⟨_,termCode_mem hκ (testVariable_mem hκ hγ n) (ts j)⟩,
          ⟨_,tr.mem_trans (valAt_mem B H G (ts j)) (cut_mem B H)⟩,
          (mem_argumentGraph j _).mpr rfl,(evalGraph_read B _ _).mpr rfl,hj.symm⟩
    · rintro ⟨i,t,y,hi,ht,hp⟩
      obtain ⟨j,hj⟩ := mem_graph.mp hi
      obtain ⟨hi',ht'⟩ := ZFSet.pair_inj.mp hj
      rw [← ht'] at ht
      rw [hp, ← hi', ← (evalGraph_read B _ _).mp ht]
      exact mem_graph.mpr ⟨.inl j.down,rfl⟩
  constructor
  · intro r
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      let p : V κ := ⟨x,tr.mem_trans hx v.property⟩
      exact (hm p).mpr ((r p).mp hx)
    · intro hx
      let p : V κ := ⟨x,tr.mem_trans hx (env_small hκ (cut_mem B H) (arg B H G ∘ ts))⟩
      exact (r p).mpr ((hm p).mp hx)
  · intro he p
    rw [he]
    exact hm p

/-- The internal test takes the bounded structure, predicate, evaluation function
and one structural code. It constructs the valuation from the term vector. -/
def Accepts (W D P g c : ZFSet.{u}) : Prop :=
  ∃ n m φ ts v : W, c = key n.val m.val φ.val ts.val ∧ Reads W g ts.val v.val ∧
    ValidAt W D P (key m.val (numeral 0) φ.val v.val) tags

theorem accepts_def (hk : κ.IsInaccessible) :
    DefP (fun r : Fin 4 → ↥(V κ) =>
      Accepts (V κ) (r 0).val (r 1).val (r 2).val (r 3).val) := by
  have p (j : Fin 4) := DefF.var (κ := κ) (I := Fin 4 ⊕ Fin 5) (.inl j)
  have f (j : Fin 5) := DefF.var (κ := κ) (I := Fin 4 ⊕ Fin 5) (.inr j)
  have z := (f 1).key (DefF.numeral_const hk 0) (f 2) (f 4) hk
  have t := ((p 3).eq ((f 0).key (f 1) (f 2) (f 3) hk)).and
    ((reads_def hk (p 2) (f 3) (f 4)).and (DefP.sat hk (p 0) (p 1) z))
  apply t.exs.congr
  intro r
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,w 2,w 3,w 4,h⟩,
    fun ⟨a,b,c,d,e,h⟩ => ⟨![a,b,c,d,e],h⟩⟩

def testFormula (hk : κ.IsInaccessible) : language.Formula (Fin 4) := (accepts_def hk).choose

include H G E U e hA hκ hγ in
theorem test_iff (t : TestIndex γ) :
    Holds κ (testFormula hκ) ![⟨_,cut_mem B H⟩, ⟨A,hA⟩,
      ⟨_,evalGraph_mem B H G hκ hγ⟩, ⟨_,testCode_mem hκ hγ t⟩] ↔ B.truth A t := by
  refine ((accepts_def hκ).choose_spec _).trans ?_
  obtain ⟨n,m,φ,ts⟩ := t
  have r := row_truth B H G E U hκ hA e ⟨n,m,φ,ts⟩
  unfold Holds at r
  rw [realize_sat] at r
  change Accepts (V κ) (cut B) A (evalGraph B)
    (key (numeral n) (numeral m) (syntaxCode φ) (vector ts)) ↔ _
  constructor
  · rintro ⟨a,b,c,d,v,hc,hr,hv⟩
    obtain ⟨⟨ha,hb⟩,hf,hd⟩ := (show
        (numeral n = a.val ∧ numeral m = b.val) ∧ syntaxCode φ = c.val ∧ vector ts = d.val by
      simpa only [key, ZFSet.pair_inj] using hc)
    rw [← hd] at hr
    rw [← hb, ← hf, (reads_iff B H G hκ hγ ts v).mp hr] at hv
    exact r.mp hv
  · intro ht
    let v : V κ := ⟨_,env_small hκ (cut_mem B H) (arg B H G ∘ ts)⟩
    exact ⟨⟨_,nat_mem hκ n⟩,⟨_,nat_mem hκ m⟩,⟨_,syntax_in_V hκ φ⟩,
      ⟨_,argumentGraph_mem hκ (fun i => termCode_mem hκ (testVariable_mem hκ hγ n) (ts i))⟩,
      v,rfl,(reads_iff B H G hκ hγ ts v).mpr rfl,r.mpr ht⟩

/-- The template is separated from the set of structural tests exclusively
by the bounded evaluation on the original cut. -/
def theory : ZFSet.{u} :=
  ZFSet.sep (Accepts (V κ) (cut B) A (evalGraph B)) (testUniverse γ)

include hκ hγ in
theorem theory_mem : theory B ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (testUniverse_mem hκ hγ)

include H G E U e hA hκ hγ in
theorem theory_read (t : TestIndex γ) : testCode γ t ∈ theory B ↔ B.truth A t := by
  rw [theory, ZFSet.mem_sep, and_iff_right (show testCode γ t ∈ testUniverse γ from ZFSet.mem_range_self t)]
  have h := test_iff B H G E U hκ hγ hA e t
  exact ((accepts_def hκ).choose_spec ![⟨_,cut_mem B H⟩, ⟨A,hA⟩,
    ⟨_,evalGraph_mem B H G hκ hγ⟩, ⟨_,testCode_mem hκ hγ t⟩]).symm.trans h

include H G E U e hA hκ hγ in
theorem theory_eq : theory B = testTruth B A := by
  apply ZFSet.ext
  intro c
  by_cases h : c ∈ testUniverse γ
  · obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp h
    exact (theory_read B H G E U hκ hγ hA e t).trans (testCode_mem_truth B A t).symm
  · exact iff_of_false (fun hc => h (ZFSet.mem_sep.mp hc).1)
      (fun hc => h (ZFSet.mem_sep.mp hc).1)

include H G E U e hA hκ hγ in
theorem complete (φ : language.Formula (Fin m)) (ts : Fin m → FinTerm γ n) :
    (testCode γ ⟨n,m,φ.not,ts⟩ ∈ theory B ↔ testCode γ ⟨n,m,φ,ts⟩ ∉ theory B) ∧
    ∀ f : Fin n → Index.{u}, StrictMono f →
      (testCode γ ⟨n,m,φ,ts⟩ ∈ theory B ↔
        @Formula.Realize language _ (structureOn A (level A κ.ord)) _ φ
          (fun i => (ts i).realize (Sum.elim (B.point ∘ f) B.param))) := by
  rw [theory_read B H G E U hκ hγ hA e, theory_read B H G E U hκ hγ hA e]
  exact ⟨Bank.truth_negation U E.sep_ok E.witness φ ts,
    Bank.truth_at U E.sep_ok E.witness φ ts⟩

/-- A single internal test for the whole set, with exactly the indicated finite data. -/
theorem recognizes_def (hk : κ.IsInaccessible) :
    DefP (fun r : Fin 5 → ↥(V κ) => ∀ c : V κ, c.val ∈ (r 4).val ↔
      c.val ∈ (r 3).val ∧ Accepts (V κ) (r 0).val (r 1).val (r 2).val c.val) := by
  have p (j : Fin 5) := DefF.var (κ := κ) (I := Fin 5 ⊕ Fin 1) (.inl j)
  have c := DefF.var (κ := κ) (I := Fin 5 ⊕ Fin 1) (.inr 0)
  have t : DefP (fun v : Fin 5 ⊕ Fin 1 → ↥(V κ) =>
      Accepts (V κ) (v (.inl 0)).val (v (.inl 1)).val (v (.inl 2)).val (v (.inr 0)).val) := by
    refine ⟨(testFormula hk).relabel ![.inl 0,.inl 1,.inl 2,.inr 0],fun v => ?_⟩
    let := structureOn ∅ (V κ)
    rw [Formula.realize_relabel]
    exact (accepts_def hk).choose_spec _
  exact ((c.mem (p 4)).iff ((c.mem (p 3)).and t)).all

def recognizes (hk : κ.IsInaccessible) := (recognizes_def hk).choose

include H G hκ hγ hA in
theorem recognizes_iff (s : V κ) :
    Holds κ (recognizes hκ) ![⟨_,cut_mem B H⟩,⟨A,hA⟩,⟨_,evalGraph_mem B H G hκ hγ⟩,
      ⟨_,testUniverse_mem hκ hγ⟩,s] ↔ s.val = theory B := by
  refine ((recognizes_def hκ).choose_spec _).trans ?_
  change (∀ c : V κ, c.val ∈ s.val ↔ c.val ∈ testUniverse γ ∧
    Accepts (V κ) (cut B) A (evalGraph B) c.val) ↔ _
  simp only [← ZFSet.mem_sep]
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  constructor
  · intro h
    apply ZFSet.ext
    intro c
    exact ⟨fun hc => (h ⟨c,tr.mem_trans hc s.property⟩).mp hc,
      fun hc => (h ⟨c,tr.mem_trans hc (theory_mem B hκ hγ)⟩).mpr hc⟩
  · intro he c
    rw [he]
    exact Iff.rfl

/-- Reassemble the public hull laws from the given generated bank.
The auxiliary numbering field of HullConclusions is not the theory above. -/
theorem same_hulls (obs : LevelObservation level) (gen : Generated level B)
    (S : SourceExpansion skolemLanguage (level A κ.ord) A level) (un : B.Unary A)
    (hk : κ.IsInaccessible) (hg : γ < κ.ord) (sub : A ⊆ γ.toZFSet) :
    HullConclusions S B un := by
  have hp := gen.fixed S un sub
  have hl := small_skolemLanguage hk
  have hn := parameter_card_lt hk hg
  refine ⟨gen,hp,IUActualIndiscernibleTermWellFounded B,?_,?_,?_,?_,?_,
    gen.elementary S un sub obs hk hg hl,gen.union S un sub obs hk hg hl,
    ?_,B.truth_code A hk hn hl⟩
  · exact fun a => obs.recognize (B.hull_transitive a) (gen.stages_exist S un sub obs hk a)
  · exact fun a ha => ⟨B.hull_mem_vonNeumann hk hn hl ha,gen.proper S un sub obs hk hg hl ha⟩
  · exact fun _ => Bank.early_bound gen.ord gen.increasing obs gen.cuts un S.sep_ok S.witness
      (obs.transitive _ _)
  · exact fun _ => Bank.remarkable gen.increasing gen.tail
  · exact fun _ _ => gen.maps S un sub obs hk
  · intro n m φ ts
    refine ⟨Bank.truth_negation un S.sep_ok S.witness φ ts,
      Bank.truth_at un S.sep_ok S.witness φ ts,?_⟩
    intro a p h
    have ht := Bank.truth_iff un S.sep_ok S.witness φ ts p h
    rwa [hp a] at ht

def endpoint (γ : Ordinal.{u}) : (γ+1).ToType :=
  Ordinal.ToType.mk ⟨γ,lt_add_one γ⟩

def name (j : γ.ToType) : (γ+1).ToType :=
  Ordinal.ToType.mk ⟨j,(show (j : Ordinal) < γ from j.toOrd.property).trans (lt_add_one γ)⟩

include G in
theorem no_spurious (un : B.Unary A) (a : Ordinal.{u}) :
    (∀ q, B.Mem a q (B.named a (endpoint γ)) ↔ ∃! j : γ.ToType, B.named a (name j) = q) ∧
    (∀ j k : γ.ToType, B.Mem a (B.named a (name j)) (B.named a (name k)) ↔ j < k) ∧
    (∀ j : γ.ToType, un.Pred a (B.named a (name j)) ↔ (j : Ordinal).toZFSet ∈ A) := by
  have htop : (B.param (endpoint γ)).val = γ.toZFSet := by
    rw [G.names]
    simp only [endpoint, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
  have hn (j : γ.ToType) : (B.param (name j)).val = (j : Ordinal).toZFSet := by
    rw [G.names]
    simp only [name, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
  obtain ⟨h,_,o,p,_⟩ := IUActualIndiscernibleNamedBoundReadback B a (endpoint γ) name htop hn un
  exact ⟨h,o,p⟩

/-- Verification on actual sets below κ. The uniqueness clause for arbitrary
candidate witnesses states all three syntax conditions explicitly. -/
def AtLength (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : A ∈ V κ)
    (s : V κ) (a : Ordinal.{u}) (h : a < κ.ord) : Prop :=
  let run := fun (z : V κ) (w : Fin 11 → ↥(V κ)) =>
    Holds κ (stageFormula hk) (stageEnv (parameters hk hg ha z) ⟨_,ord_mem h⟩ w)
  run s (witnesses B hk hg h) ∧
  (∀ w, run s w →
    (w 8).val = termDomain a γ → (w 9).val = syntaxMap a γ equalityTest →
    (w 10).val = syntaxMap a γ membershipTest →
    (w 6).val = quotientGraph B a ∧ (w 0).val = qDomain B a ∧
    (w 1).val = qRelation B a ∧ (w 2).val = B.hull a ∧ (w 7).val = collapseGraph B a) ∧
  (ω ≤ a → ∀ z, run z (witnesses B hk hg h) ↔ z = s) ∧
  nameGraph B a ∈ V κ ∧
  (∀ (i : (γ+1).ToType) z, (∃ q, ZFSet.pair (i : Ordinal).toZFSet q ∈ nameGraph B a ∧
    ZFSet.pair q z ∈ collapseGraph B a) ↔ (i : Ordinal).toZFSet = z) ∧
  hullStages B a ∈ V κ ∧
  ZFSet.IsFunc (B.hull a).rank.toZFSet (B.hull a) (hullStages B a) ∧
  (∀ b < (B.hull a).rank, ∀ y, ZFSet.pair b.toZFSet y ∈ hullStages B a ↔ level A b = y) ∧
  (B.hull a).rank < κ.ord ∧ B.hull a = level A (B.hull a).rank

include H in
theorem at_length (laws : HullConclusions E B U)
    (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : A ∈ V κ)
    (a : Ordinal.{u}) (h : a < κ.ord) :
    AtLength B hk hg ha ⟨_,testTruth_mem B A hk hg⟩ a h := by
  have eq := laws.2.2.2.1 a
  have er := (congrArg ZFSet.rank eq).trans (H.rank_eq A _)
  exact ⟨actual_stage B laws hk hg ha h,
    forced_model (E := E) (U := U) B hk hg ha h,
    fun hl z => (actual_stage_iff B laws hk hg ha h hl z).trans
      ⟨fun h1 => Subtype.ext h1, fun h1 => congrArg Subtype.val h1⟩,
    nameGraph_mem B hk hg h,collapse_names B laws a,hullStages_mem B laws H hk h,
    hullStages_isFunc B laws H a,fun _ hb => pair_mem_hullStages B hb,
    ZFSet.mem_vonNeumann.mp (laws.2.2.2.2.1 a h).1,eq.trans (congrArg (level A) er.symm)⟩

/- At every limit length the actual transition graph is the inclusion,
and the image of each ordinal has no extra predecessors. -/
include H in
theorem initial_at_limits (laws : HullConclusions E B U)
    (hk : κ.IsInaccessible) (a b : Ordinal.{u}) (hl : Order.IsSuccLimit a)
    (h : a ≤ b) (hb : b < κ.ord) :
    transitionGraph E B (Bank.inc h) ∈ V κ ∧ B.hull a ⊆ B.hull b ∧
    (∀ (x : B.hull a) y, ZFSet.pair x.val y ∈ transitionGraph E B (Bank.inc h) ↔
      x.val = y) ∧
    ∀ q : B.Model a, (B.collapse q).IsOrdinal →
      ∀ z : B.Model b, B.Mem b z (B.modelMap (Bank.inc h) q) →
        ∃ p, B.modelMap (Bank.inc h) p = z := by
  have g := laws.1
  have tr := limit_transition E B laws hl h
  exact ⟨transitionGraph_mem E B laws hk (h.trans_lt hb) hb (Bank.inc h),tr.1,tr.2,
    Bank.ordinal_initial g.increasing g.tail g.ord H g.cuts U E.sep_ok E.witness
      (H.transitive _ _) hl h⟩

/- Every internal ordinal appears in a genuine limit-length elementary hull. -/
include H in
theorem cover_heights (laws : HullConclusions E B U) (b : Ordinal.{u}) (hb : b < κ.ord) :
    ∃ j : LimitIndex κ, b.toZFSet ∈ B.hull j.val.val ∧ b < (B.hull j.val.val).rank ∧
      Elementary A (B.hull j.val.val) A (level A κ.ord) := by
  have mem := (H.toZFSet_mem_iff A).mpr hb
  have hu := laws.2.2.2.2.2.2.2.2.2.1
  rw [← hu] at mem
  obtain ⟨j,hj⟩ := ZFSet.mem_iUnion.mp mem
  exact ⟨j,hj,by simpa only [Ordinal.rank_toZFSet] using ZFSet.rank_lt_of_mem hj,
    laws.2.2.2.2.2.2.2.2.1 j⟩

/-- Pointwise and set-level conclusions on this particular bank.
The underlying level and Skolem structure are unchanged. -/
def Checks (S : SourceExpansion skolemLanguage (level A κ.ord) A level) (un : B.Unary A)
    (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : A ∈ V κ) : Prop :=
  HullConclusions S B un ∧ Elementary A (cut B) A (level A κ.ord) ∧
  (∀ (a : Ordinal.{u}) q, B.Mem a q (B.named a (endpoint γ)) ↔ ∃! j : γ.ToType, B.named a (name j) = q) ∧
  (∀ (a : Ordinal.{u}) (j : γ.ToType), un.Pred a (B.named a (name j)) ↔ (j : Ordinal).toZFSet ∈ A) ∧
  (∀ b < κ.ord, ∃ j : LimitIndex κ, b.toZFSet ∈ B.hull j.val.val ∧
    b < (B.hull j.val.val).rank ∧ Elementary A (B.hull j.val.val) A (level A κ.ord)) ∧
  ∃ (hd : cut B ∈ V κ) (hf : evalGraph B ∈ V κ) (s : V κ),
    ZFSet.IsFunc (termDomain ω γ) (cut B) (evalGraph B) ∧
    s.val = theory B ∧ s.val = testTruth B A ∧
    (∀ t, testCode γ t ∈ s.val ↔ B.truth A t) ∧
    (∀ z : V κ, Holds κ (recognizes hk) ![⟨_,hd⟩,⟨_,ha⟩,⟨_,hf⟩,
        ⟨_,testUniverse_mem hk hg⟩,z] ↔ z = s) ∧
    Holds κ (allLengthsFormula hk) (parameters hk hg ha s) ∧
    ∀ a (h : a < κ.ord), AtLength B hk hg ha s a h

include H G e in
theorem verified (S : SourceExpansion skolemLanguage (level A κ.ord) A level) (un : B.Unary A)
    (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : A ∈ V κ) (sub : A ⊆ γ.toZFSet) :
    Checks B S un hk hg ha := by
  have laws := same_hulls B H G S un hk hg sub
  have eq := theory_eq B H G S un hk hg ha e
  refine ⟨laws,e,fun a => (no_spurious B G un a).1,fun a => (no_spurious B G un a).2.2,
    cover_heights B H S un laws,cut_mem B H,evalGraph_mem B H G hk hg,⟨_,testTruth_mem B A hk hg⟩,
    evalGraph_func B H G,eq.symm,rfl,testCode_mem_truth B A,?_,
    all_lengths B laws hk hg ha,at_length B H S un laws hk hg ha⟩
  intro z
  refine (recognizes_iff B H G hk hg ha z).trans ?_
  rw [eq]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end

/-- The actual selector seen externally is recognized on every tuple in the cut.
The output exists in the cut by closure, even for a nullary symbol. -/
theorem selector_at_cut {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
    {γ : Ordinal.{u}} {κ : Cardinal.{u}} {n : ℕ} (F : Selectors A (level A κ.ord)) :
    letI := F.interpret
    ∀ (C : Bank skolemLanguage.{u} (level A κ.ord) (γ+1).ToType)
      (obs : LevelObservation level) (_gen : Generated level C)
      (elem : Elementary A (cut C) A (level A κ.ord))
      (hk : κ.IsInaccessible) (ha : A ∈ V κ)
      (φ : language.Formula (Fin (n+1))) (v : Fin n → ↥(cut C)),
      let evaluate := fun y : ↥(cut C) => Holds κ (satFormula hk)
        ![⟨_,cut_mem C obs⟩, ⟨_,ha⟩, ⟨row (graphFormula F φ) (Fin.cons y v) default,
          row_mem _ _ _ hk (cut_mem C obs)⟩]
      (∃! y, evaluate y) ∧ ∀ y, evaluate y ↔
        inclusion elem.choose y = F.pick φ (inclusion elem.choose ∘ v) := by
  let := F.interpret
  intro C obs gen elem hk ha φ v evaluate
  have eq (y) : evaluate y ↔ inclusion elem.choose y =
      F.pick φ (inclusion elem.choose ∘ v) := by
    refine (satisfaction hk (cut_mem C obs) ha (graphFormula F φ) (Fin.cons y v) default).trans ?_
    refine (elem.choose_spec (graphFormula F φ) (Fin.cons y v)).symm.trans ?_
    rw [Fin.comp_cons]
    exact (F.graph φ).choose_spec _ _
  have mem : (F.pick φ (inclusion elem.choose ∘ v)).val ∈ cut C :=
    gen.cuts.app omegaIndex ⟨φ⟩ (inclusion elem.choose ∘ v) (fun j => (v j).property)
  exact ⟨⟨⟨_,mem⟩,(eq _).mpr rfl,fun y hy => Subtype.ext (congrArg (fun x : ↥(level A κ.ord) => x.val) ((eq y).mp hy))⟩,eq⟩


open Relative.Internal
variable {κ : Cardinal.{u}} {A : ZFSet.{u}} {γ d : Ordinal.{u}}

/-! ## Recovering the marked transitive closure in the relative level itself -/

attribute [local instance] structureOnX
variable (W : World.{u})

/-- A back-and-forth certificate. Only assigned nodes are constrained.
The two directions force every assigned value by external well-founded induction. -/
def Match (R g : ZFSet.{u}) : Prop :=
  ∀ i y : W.X, ZFSet.pair i.val y.val ∈ g →
    (∀ j : W.X, ZFSet.pair j.val i.val ∈ R →
      ∃ z : W.X, z.val ∈ y.val ∧ ZFSet.pair j.val z.val ∈ g) ∧
    (∀ z : W.X, z.val ∈ y.val →
      ∃ j : W.X, ZFSet.pair j.val i.val ∈ R ∧ ZFSet.pair j.val z.val ∈ g)

def Found (R i y : ZFSet.{u}) : Prop :=
  ∃ g : W.X, Match W R g.val ∧ ZFSet.pair i y ∈ g.val

theorem match_def {I : Type} {R g : Fn.{u} I} (hr : DF R) (hg : DF g) :
    DP (I := I) (fun M v => Match M (R M v) (g M v)) := by
  have i := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inl (.inr 0))
  have y := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have j := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have l := ((j.pair i.up).mem hr.up.up.up).imp
    ((z.mem y.up.up).and ((j.up.pair z).mem hg.up.up.up.up)).ex
  have r := (j.mem y.up).imp (((z.pair i.up.up).mem hr.up.up.up.up).and
    ((z.pair j.up).mem hg.up.up.up.up)).ex
  exact (((i.pair y).mem hg.up.up).imp (l.all.and r.all)).all.all

theorem found_def {I : Type} {R i y : Fn.{u} I} (hr : DF R) (hi : DF i) (hy : DF y) :
    DP (I := I) (fun M v => Found M (R M v) (i M v) (y M v)) := by
  have g := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((match_def hr.up g).and ((hi.up.pair hy.up).mem g)).ex

variable {T : ZFSet.{u}} (f : d.ToType ≃ ↥T) (R : d.ToType → d.ToType → Prop)
  (ht : T.IsTransitive) (hr : ∀ i j, R i j ↔ (f i).val ∈ (f j).val)
  (hd : d.toZFSet ∈ W.X) (he : ordRelation R ∈ W.X)

theorem index_of_mem {x : ZFSet.{u}} (h : x ∈ d.toZFSet) :
    ∃ i : d.ToType, (i : Ordinal).toZFSet = x :=
  ZFSet.mem_range.mp (show x ∈ ZFSet.range (fun i : d.ToType => (i : Ordinal).toZFSet)
    by rw [ord_domain]; exact h)

include hd in
theorem code_in (i : d.ToType) : (i : Ordinal).toZFSet ∈ W.X :=
  W.tr.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr i.toOrd.property) hd

include ht hr hd in
theorem matches_correct (i : d.ToType) (y : W.X)
    (hy : Found W (ordRelation R) (i : Ordinal).toZFSet y.val) : y.val = (f i).val := by
  induction i using (InvImage.wf (fun j => (f j).val) ZFSet.mem_wf).induction generalizing y with
  | h i ih =>
    obtain ⟨g,hg,hp⟩ := hy
    obtain ⟨left,right⟩ := hg ⟨_,code_in W hd i⟩ y hp
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let w : W.X := ⟨_,W.tr.mem_trans hz y.property⟩
      obtain ⟨k,hk,hw⟩ := right w hz
      obtain ⟨j,hj⟩ := index_of_mem (ZFSet.pair_mem_prod.mp (ordRelation_subset R hk)).1
      rw [← hj] at hk hw
      have m := (hr j i).mp ((pair_mem_ordRelation R j i).mp hk)
      exact (show z = (f j).val from ih j m w ⟨g,hg,hw⟩).symm ▸ m
    · intro hz
      obtain ⟨j,hj⟩ := f.surjective ⟨z,ht.mem_trans hz (f i).property⟩
      have m : (f j).val ∈ (f i).val := by rw [hj]; exact hz
      obtain ⟨w,hw,hjw⟩ := left ⟨_,code_in W hd j⟩ ((pair_mem_ordRelation R j i).mpr
        ((hr j i).mpr m))
      rwa [ih j m w ⟨g,hg,hjw⟩,hj] at hw

/-- Replacement is applied only on the separated domain of available nodes.
No internal set of candidate certificates is assumed. -/
theorem collect_found (ht' : T.IsTransitive) (hr' : ∀ i j, R i j ↔ (f i).val ∈ (f j).val)
    (hd' : d.toZFSet ∈ W.X) (he' : ordRelation R ∈ W.X) :
    ∃ g : W.X, (∀ p ∈ g.val, ∃ i y : W.X, p = ZFSet.pair i.val y.val) ∧
      ∀ i y : W.X, ZFSet.pair i.val y.val ∈ g.val ↔
        i.val ∈ d.toZFSet ∧ Found W (ordRelation R) i.val y.val := by
  let E : W.X := ⟨_,he'⟩
  have z := DF.var.{u} (I := Fin 2 ⊕ Fin 1) (.inr 0)
  obtain ⟨σ,hσ⟩ := (found_def (DF.var 1).up (DF.var 0).up z).ex
  obtain ⟨s,hs⟩ := W.H.separation W.inc W.good W.bound W.small
    ⟨_,hd'⟩ (m := 1) ![E] σ
  have dom (i : W.X) : i.val ∈ s.val ↔ i.val ∈ d.toZFSet ∧
      ∃ y : W.X, Found W E.val i.val y.val :=
    (hs i).trans (and_congr_right fun _ => hσ W _)
  have v := DF.var.{u} (I := Fin 3 ⊕ Fin 1) (.inr 0)
  have k := (DF.var.{u} (I := Fin 3) 1).up
  obtain ⟨φ,hφ⟩ := ((found_def (DF.var 2).up k v).and
    ((DF.var 0).up.eq (k.pair v))).ex
  have test (p i : W.X) :
      φ.Realize (Fin.cons p (Fin.cons i ![E])) ↔
        ∃ y : W.X, Found W E.val i.val y.val ∧ p.val = ZFSet.pair i.val y.val := hφ W _
  have total (i : W.X) (hi : i.val ∈ s.val) :
      ∃! p : W.X, φ.Realize (Fin.cons p (Fin.cons i ![E])) := by
    obtain ⟨h, y,hy⟩ := (dom i).mp hi
    obtain ⟨j,hj⟩ := index_of_mem h
    have correct (b : W.X) (hb : Found W E.val i.val b.val) : b.val = (f j).val :=
      matches_correct W f R ht' hr' hd' j b (by rwa [hj])
    refine ⟨⟨_,W.pair i.property y.property⟩,(test _ _).mpr ⟨y,hy,rfl⟩,fun p hp => ?_⟩
    obtain ⟨b,hb,hp'⟩ := (test p i).mp hp
    apply Subtype.ext
    exact hp'.trans (congrArg (ZFSet.pair i.val) ((correct b hb).trans (correct y hy).symm))
  obtain ⟨g,hg⟩ := W.H.functional_replacement W.inc W.good W.bound W.small
    s (m := 1) ![E] φ total
  have rows (p) (hp : p ∈ g.val) : ∃ i y : W.X, p = ZFSet.pair i.val y.val := by
    let w : W.X := ⟨_,W.tr.mem_trans hp g.property⟩
    obtain ⟨i,_,hi⟩ := (hg w).mp hp
    obtain ⟨y,_,hy⟩ := (test w i).mp hi
    exact ⟨i,y,hy⟩
  refine ⟨g,rows,fun i y => ?_⟩
  let p : W.X := ⟨_,W.pair i.property y.property⟩
  constructor
  · intro h
    obtain ⟨k,hk,hp⟩ := (hg p).mp h
    obtain ⟨w,hw,eq⟩ := (test p k).mp hp
    obtain ⟨ei,ey⟩ := ZFSet.pair_inj.mp eq
    rw [ei,ey]
    exact ⟨((dom k).mp hk).1,hw⟩
  · rintro ⟨h,hy⟩
    exact (hg p).mpr ⟨i,(dom i).mpr ⟨h,y,hy⟩,(test p i).mpr ⟨y,hy,rfl⟩⟩

/-- Any graph containing just the available entries is itself a certificate. -/
theorem collected_match (g : W.X) (hg : ∀ i y : W.X, ZFSet.pair i.val y.val ∈ g.val ↔
    i.val ∈ d.toZFSet ∧ Found W (ordRelation R) i.val y.val) : Match W (ordRelation R) g.val := by
  intro i y h
  obtain ⟨_,w,hw,p⟩ := (hg i y).mp h
  obtain ⟨l,r⟩ := hw i y p
  have step (j z : W.X) (a : ZFSet.pair j.val i.val ∈ ordRelation R)
      (b : ZFSet.pair j.val z.val ∈ w.val) : ZFSet.pair j.val z.val ∈ g.val :=
    (hg j z).mpr ⟨(ZFSet.pair_mem_prod.mp (ordRelation_subset R a)).1,w,hw,b⟩
  constructor
  · intro j hj
    obtain ⟨z,hz,pz⟩ := l j hj
    exact ⟨z,hz,step j z hj pz⟩
  · intro z hz
    obtain ⟨j,hj,pz⟩ := r z hz
    exact ⟨j,hj,step j z hj pz⟩

/-- The whole set of predecessor images, bounded by the actual range of g. -/
theorem next_image (E g i : W.X) :
    ∃ y : W.X, ∀ z : W.X, z.val ∈ y.val ↔
      ∃ j : W.X, ZFSet.pair j.val i.val ∈ E.val ∧ ZFSet.pair j.val z.val ∈ g.val := by
  obtain ⟨a,ha⟩ := W.historyRange g
  have j := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inr 0)
  obtain ⟨φ,hφ⟩ := (((j.pair (DF.var 3).up).mem (DF.var 1).up).and
    ((j.pair (DF.var 0).up).mem (DF.var 2).up)).ex
  obtain ⟨y,hy⟩ := W.H.separation W.inc W.good W.bound W.small a (m := 3) ![E,g,i] φ
  refine ⟨y,fun z => ?_⟩
  have test : φ.Realize (Fin.cons z ![E,g,i]) ↔
      ∃ j : W.X, ZFSet.pair j.val i.val ∈ E.val ∧ ZFSet.pair j.val z.val ∈ g.val := hφ W _
  refine (hy z).trans ((and_congr_right fun _ => test).trans ?_)
  exact ⟨And.right,fun h => ⟨by obtain ⟨j,_,hj⟩ := h; exact (ha _).mpr ⟨_,hj⟩,h⟩⟩

include ht hr hd he in
theorem all_found (i : d.ToType) :
    ∃ y : W.X, Found W (ordRelation R) (i : Ordinal).toZFSet y.val := by
  obtain ⟨g,_,hg⟩ := collect_found W f R ht hr hd he
  have cert := collected_match W R g hg
  induction i using (InvImage.wf (fun j => (f j).val) ZFSet.mem_wf).induction with
  | h i ih =>
    let k : W.X := ⟨_,code_in W hd i⟩
    obtain ⟨y,hy⟩ := next_image W ⟨_,he⟩ g k
    let g' : W.X := ⟨_,W.ins (W.pair k.property y.property) g.property⟩
    have lift {j z : W.X} (h : ZFSet.pair j.val z.val ∈ g.val) :
        ZFSet.pair j.val z.val ∈ g'.val := ZFSet.mem_insert_iff.mpr (.inr h)
    refine ⟨y,g',?_,ZFSet.mem_insert _ _⟩
    intro j z h
    rcases ZFSet.mem_insert_iff.mp h with eq | old
    · obtain ⟨hj,hz⟩ := ZFSet.pair_inj.mp eq
      obtain rfl : j = k := Subtype.ext hj
      obtain rfl : z = y := Subtype.ext hz
      constructor
      · intro b hb
        obtain ⟨c,hc⟩ := index_of_mem (ZFSet.pair_mem_prod.mp (ordRelation_subset R hb)).1
        have edge : R c i := (pair_mem_ordRelation R c i).mp (by rw [hc]; exact hb)
        obtain ⟨w,hw⟩ := ih c ((hr c i).mp edge)
        have hw' := (hg b w).mpr ⟨(ZFSet.pair_mem_prod.mp (ordRelation_subset R hb)).1,
          by rwa [← hc]⟩
        exact ⟨w,(hy w).mpr ⟨b,hb,hw'⟩,lift hw'⟩
      · intro w hw
        obtain ⟨b,hb,hg'⟩ := (hy w).mp hw
        exact ⟨b,hb,lift hg'⟩
    · obtain ⟨l,r⟩ := cert j z old
      constructor
      · intro b hb
        obtain ⟨w,hw,hw'⟩ := l b hb
        exact ⟨w,hw,lift hw'⟩
      · intro w hw
        obtain ⟨b,hb,hg'⟩ := r w hw
        exact ⟨b,hb,lift hg'⟩

include ht hr hd he in
theorem full_graph :
    ordGraph (fun i => (f i).val) ∈ W.X ∧ T ∈ W.X ∧
      ∀ (i : d.ToType) (y : W.X), Found W (ordRelation R) (i : Ordinal).toZFSet y.val ↔
        y.val = (f i).val := by
  obtain ⟨g,rows,hg⟩ := collect_found W f R ht hr hd he
  have present := all_found W f R ht hr hd he
  have sound := matches_correct W f R ht hr hd
  have eq : g.val = ordGraph (fun i => (f i).val) := by
    apply ZFSet.ext
    intro p
    constructor
    · intro h
      obtain ⟨i,y,rfl⟩ := rows p h
      obtain ⟨hi,hy⟩ := (hg i y).mp h
      obtain ⟨j,hj⟩ := index_of_mem hi
      rw [← hj] at hy ⊢
      exact (pair_mem_ordGraph _ j _).mpr (sound j y hy).symm
    · intro h
      obtain ⟨j,rfl⟩ := mem_graph.mp h
      obtain ⟨y,hy⟩ := present j
      have p := (hg ⟨_,code_in W hd j⟩ y).mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr j.toOrd.property,hy⟩
      rwa [sound j y hy] at p
  have hm : ordGraph (fun i => (f i).val) ∈ W.X := eq ▸ g.property
  obtain ⟨b,hb⟩ := W.historyRange ⟨_,hm⟩
  have eqT : b.val = T := by
    apply ZFSet.ext
    intro z
    rw [hb]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨j,_,hj⟩ := pair_mem_graph.mp h
      exact hj ▸ (f j).property
    · intro hz
      obtain ⟨j,hj⟩ := f.surjective ⟨z,hz⟩
      exact ⟨_,(pair_mem_ordGraph _ j _).mpr (congrArg Subtype.val hj)⟩
  refine ⟨hm,eqT ▸ b.property,fun j y => ⟨sound j y,?_⟩⟩
  intro h
  obtain ⟨w,hw⟩ := present j
  rwa [h,← sound j w hw]

/-- A parameter-free definition from the actual unary track. -/
theorem root_def : DP.{u} (I := Fin 1) (fun M v =>
    ∃ s i : M.X, singleTrackFormula.{u}.Realize ![⟨_,M.pred⟩,s,i] ∧
      Found M s.val i.val (v 0).val) := by
  have p (j : Fin 2) := DF.var.{u} (I := Fin 1 ⊕ Fin 2) (.inr j)
  have x := DF.var.{u} (I := Fin 1 ⊕ Fin 2) (.inl 0)
  have t : DP.{u} (I := Fin 1 ⊕ Fin 2) (fun M v =>
      singleTrackFormula.{u}.Realize ![⟨_,M.pred⟩,v (.inr 0),v (.inr 1)]) := by
    have u := DF.var.{u} (I := (Fin 1 ⊕ Fin 2) ⊕ Fin 1) (.inr 0)
    have f : DP.{u} (I := (Fin 1 ⊕ Fin 2) ⊕ Fin 1) (fun _ v =>
        singleTrackFormula.{u}.Realize ![v (.inr 0),v (.inl (.inr 0)),v (.inl (.inr 1))]) := by
      exact ⟨singleTrackFormula.{u}.relabel ![.inr 0,.inl (.inr 0),.inl (.inr 1)],
        fun _ v => by rw [Formula.realize_relabel,map_three]⟩
    apply ((u.eq DF.pred).and f).ex.congr
    intro M v
    change (∃ a : M.X, a.val = M.A ∧ singleTrackFormula.{u}.Realize
      ![a,v (.inr 0),v (.inr 1)]) ↔ _
    constructor
    · rintro ⟨a,h,ha⟩
      rwa [show a = ⟨_,M.pred⟩ from Subtype.ext h] at ha
    · exact fun h => ⟨_,rfl,h⟩
  apply (t.and (found_def (p 0) (p 1) x)).exs.congr
  intro M v
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,h⟩,fun ⟨s,i,h⟩ => ⟨![s,i],h⟩⟩

def rootTest : language.Formula (Fin 1) := root_def.{u}.choose

variable (r : d.ToType) (track : W.A = ordinalTrack R r)

include ht hr track in
theorem actual_root :
    ordGraph (fun i => (f i).val) ∈ W.X ∧ T ∈ W.X ∧ (f r).val ∈ W.X ∧
    ∀ y : W.X, rootTest.{u}.Realize ![y] ↔ y.val = (f r).val := by
  let t : W.X := ⟨_,W.pred⟩
  obtain ⟨_,hd',he',hi,_,_,read,_⟩ := W.read_singleTrack R r (t := t) track
  obtain ⟨g,b,h⟩ := full_graph W f R ht hr hd' he'
  refine ⟨g,b,W.tr.mem_trans (f r).property b,fun y => (root_def.choose_spec W ![y]).trans ?_⟩
  constructor
  · rintro ⟨s,i,hs,hy⟩
    obtain ⟨eqs,eqi⟩ := (read s i).mp hs
    rw [eqs,eqi] at hy
    exact (h r y).mp hy
  · intro hy
    exact ⟨⟨_,he'⟩,⟨_,hi⟩,(read _ _).mpr ⟨rfl,rfl⟩,(h r y).mpr hy⟩

variable {i : Ordinal.{u}}
local notation "Y" => W.level W.A i

include ht hr track in
theorem lower_root (el : Elementary W.A Y W.A W.X) :
    (f r).val ∈ Y ∧ ∀ y : Y, @Formula.Realize language _ (structureOn W.A Y) _
      rootTest.{u} ![y] ↔ y.val = (f r).val := by
  obtain ⟨_,_,hm,h⟩ := actual_root W f R ht hr r track
  have read (y : Y) := (el.choose_spec rootTest.{u} ![y]).symm
  have eq (y : Y) : @Formula.Realize language _ (structureOn W.A Y) _
      rootTest.{u} ![y] ↔ y.val = (f r).val := by
    rw [read,map_one,h]
    rfl
  let x : W.X := ⟨_,hm⟩
  obtain ⟨v,hv⟩ := (W.reflect_block el rootTest.{u}).mp ⟨![x],(h x).mpr rfl⟩
  have hv' : ![v 0] = v := by funext j; rw [Fin.eq_zero j]; rfl
  exact ⟨(eq (v 0)).mp (by rwa [hv']) ▸ (v 0).property,eq⟩

/-- Domain and predicate tests for the individually marked set. -/
def rootClass : language.Formula (Fin 1) :=
  (rootTest.{u}.relabel Sum.inr ⊓
    classFor.{u}.relabel ![.inl 0,.inr 0]).iExs (Fin 1)

def rootPred : language.Formula (Fin 1) :=
  (rootTest.{u}.relabel Sum.inr ⊓
    Relations.formula₂ (L := language) Rel.mem (.var (.inl 0)) (.var (.inr 0))).iExs (Fin 1)

theorem root_guards {X x D : ZFSet.{u}} (P : ZFSet.{u}) (hx : x ∈ X)
    (unique : ∀ y : X, @Formula.Realize language _ (structureOn P X) _
      rootTest.{u} ![y] ↔ y.val = x)
    (test : ∀ y : X, @Formula.Realize language _ (structureOn P X) _
      classFor.{u} ![y,⟨_,hx⟩] ↔ y.val ∈ D) :
    letI := structureOn P X
    (∀ y : X, rootClass.{u}.Realize ![y] ↔ y.val ∈ D) ∧
    (∀ y : X, rootPred.{u}.Realize ![y] ↔ y.val ∈ x) := by
  let := structureOn P X
  let a : X := ⟨_,hx⟩
  have uniq (w : Fin 1 → ↥X) : rootTest.{u}.Realize w ↔ w = ![a] := by
    have hw : ![w 0] = w := by funext j; rw [Fin.eq_zero j]; rfl
    conv => lhs; rw [← hw]
    rw [unique]
    exact ⟨fun h => hw.symm.trans (congrArg (fun b : X => ![b]) (show w 0 = a from
      Subtype.ext h)),fun h => by rw [h]; rfl⟩
  constructor
  · intro y
    simp only [rootClass,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel,
      Sum.elim_comp_inr,uniq,exists_eq_left,map_two]
    exact test y
  · intro y
    simp only [rootPred,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel,
      Sum.elim_comp_inr,uniq,exists_eq_left,Formula.realize_rel₂]
    rfl

/-- Relativization at the root has no free code or predicate parameter.
It opens each bound variable in its original position. -/
def atRootAux {m : ℕ} :
    ∀ {k : ℕ}, language.BoundedFormula (Fin m) k → language.Formula (Fin m ⊕ Fin k)
  | _, .falsum => ⊥
  | _, .equal s t => s.equal t
  | _, .rel Rel.mem ts => Relations.formula₂ Rel.mem (ts 0) (ts 1)
  | _, .rel Rel.pred ts => rootPred.{u}.relabel ![Interpretation.slot (ts 0)]
  | _, .imp φ ψ => (atRootAux φ).imp (atRootAux ψ)
  | k, .all φ =>
    ((rootClass.{u}.relabel (Sum.inr : Fin 1 → (Fin m ⊕ Fin k) ⊕ Fin 1)).imp
      ((atRootAux φ).relabel Interpretation.openLast)).iAlls (Fin 1)

def atRoot {m : ℕ} (φ : language.Formula (Fin m)) : language.Formula (Fin m) :=
  (atRootAux.{u} φ).relabel (Sum.elim id Fin.elim0)

variable {D P X x : ZFSet.{u}} {m k : ℕ}

theorem atRootAux_iff (sub : D ⊆ X)
    (dom : ∀ y : X, @Formula.Realize language _ (structureOn P X) _
      rootClass.{u} ![y] ↔ y.val ∈ D)
    (pred : ∀ y : X, @Formula.Realize language _ (structureOn P X) _
      rootPred.{u} ![y] ↔ y.val ∈ x)
    (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D) :
    @Formula.Realize language _ (structureOn P X) _ (atRootAux.{u} φ)
      (Sum.elim (inclusion sub ∘ v) (inclusion sub ∘ w)) ↔
    @BoundedFormula.Realize language _ (structureOn x D) _ _ φ v w := by
  let := structureOn P X
  let := structureOn x D
  induction φ with
  | falsum => rfl
  | equal s t =>
    rw [atRootAux,Formula.realize_equal]
    simp only [BoundedFormula.Realize,Subtype.ext_iff,Interpretation.included_term P x sub v w]
  | rel S ts =>
    cases S with
    | mem =>
      rw [atRootAux,Formula.realize_rel₂]
      exact iff_of_eq (congrArg₂ (fun a b : ZFSet.{u} => a ∈ b)
        (Interpretation.included_term P x sub v w (ts 0))
        (Interpretation.included_term P x sub v w (ts 1)))
    | pred =>
      rw [atRootAux,Formula.realize_relabel,map_one,pred,
        ← Interpretation.realize_slot (ts 0) (Sum.elim (inclusion sub ∘ v) (inclusion sub ∘ w)),
        Interpretation.included_term P x sub v w]
      exact Iff.rfl
  | imp _ _ l h => exact imp_congr (l w) (h w)
  | @all k φ ih =>
    rw [atRootAux,Formula.realize_iAlls,BoundedFormula.realize_all]
    simp only [Formula.realize_imp,Formula.realize_relabel,Sum.elim_comp_inr,
      Interpretation.openLast_env]
    have step (z : D) :
        (atRootAux.{u} φ).Realize (Sum.elim (inclusion sub ∘ v)
          (Fin.snoc (inclusion sub ∘ w) (inclusion sub z))) ↔ φ.Realize v (Fin.snoc w z) := by
      have eq : Fin.snoc (inclusion sub ∘ w) (inclusion sub z) =
          inclusion sub ∘ Fin.snoc w z := by
        funext j
        cases j using Fin.lastCases <;> simp
      rw [eq]
      exact ih _
    constructor
    · intro g z
      exact (step z).mp (g ![inclusion sub z] ((dom _).mpr z.property))
    · intro g t h
      have et : ![t 0] = t := by funext j; rw [Fin.eq_zero j]; rfl
      let z : D := ⟨_,(dom (t 0)).mp (by rwa [et])⟩
      exact (step z).mpr (g z)

theorem atRoot_iff (sub : D ⊆ X) (hx : x ∈ X)
    (read : ∀ y : X, @Formula.Realize language _ (structureOn P X) _
      rootTest.{u} ![y] ↔ y.val = x)
    (cl : ∀ y : X, @Formula.Realize language _ (structureOn P X) _
      classFor.{u} ![y,⟨_,hx⟩] ↔ y.val ∈ D)
    (φ : language.Formula (Fin m)) (v : Fin m → ↥D) :
    @Formula.Realize language _ (structureOn P X) _ (atRoot.{u} φ) (inclusion sub ∘ v) ↔
    @Formula.Realize language _ (structureOn x D) _ φ v := by
  obtain ⟨dom,pred⟩ := root_guards P hx read cl
  let := structureOn P X
  have eq : (inclusion sub ∘ v) ∘ (Sum.elim id Fin.elim0 : Fin m ⊕ Fin 0 → Fin m) =
      Sum.elim (inclusion sub ∘ v) (inclusion sub ∘ (default : Fin 0 → ↥D)) := by
    funext j
    cases j with
    | inl => rfl
    | inr j => exact Fin.elim0 j
  rw [atRoot,Formula.realize_relabel,eq]
  exact atRootAux_iff sub dom pred φ v default

include ht hr track in
theorem root_truth :
    ∃ sub : W.level (f r).val W.κ.ord ⊆ W.X,
      ∀ {n : ℕ} (φ : language.Formula (Fin n)) (v : Fin n → ↥(W.level (f r).val W.κ.ord)),
        (atRoot.{u} φ).Realize (inclusion sub ∘ v) ↔
        @Formula.Realize language _ (structureOn (f r).val (W.level (f r).val W.κ.ord)) _ φ v := by
  obtain ⟨_,_,hx,read⟩ := actual_root W f R ht hr r track
  exact ⟨W.classFor_subset ⟨_,hx⟩,fun φ => atRoot_iff _ hx read (fun y =>
    W.classFor_iff y ⟨_,hx⟩) φ⟩

include ht hr track in
theorem root_elementary (hi : i < W.κ.ord) (el : Elementary W.A Y W.A W.X) :
    (f r).val ∈ Y ∧ W.level (f r).val i ⊆ Y ∧
      Elementary (f r).val (W.level (f r).val i) (f r).val (W.level (f r).val W.κ.ord) := by
  obtain ⟨hx,read⟩ := lower_root W f R ht hr r track el
  have sub := W.lower_classFor_subset hi el ⟨_,hx⟩
  obtain ⟨_,up⟩ := root_truth W f R ht hr r track
  refine ⟨hx,sub,W.H.monotone _ hi.le,fun _ φ v => ?_⟩
  have low := atRoot_iff sub hx read (fun y => W.lower_classFor hi el y ⟨_,hx⟩) φ v
  exact (up φ _).symm.trans ((el.choose_spec _ (inclusion sub ∘ v)).trans low)

include ht hr track in
theorem root_points {q : Index.{u} ↪ ↥W.X} (early : EarlyPoints W.level W.A γ W.κ.ord q) :
    EarlyPoints W.level (f r).val γ W.κ.ord (W.retypePoints (f r).val q early.ord) := by
  refine ⟨early.increasing,?_,early.ord,early.early,?_⟩
  · obtain ⟨sub,up⟩ := root_truth W f R ht hr r track
    intro c n a b ha hb ca cb j φ v w slots
    have same := early.tail c a b ha hb ca cb (atRoot.{u} φ)
      (inclusion sub ∘ v) (inclusion sub ∘ w) (W.lift_tail_slots q early.ord sub c a b v w slots)
    exact (up φ v).symm.trans (same.trans (up φ w))
  · intro c
    have hi := ZFSet.rank_lt_of_mem (q c).property
    change _ < (W.level W.A W.κ.ord).rank at hi
    rw [W.H.rank_eq] at hi
    exact (root_elementary W f R ht hr r track hi (early.elem c)).2.2

/-- Read the actual structural template on any increasing tuple of the
original sequence whose term values lie in the decoded class. -/
theorem marked_terms {K : Cardinal.{u}} {P Z : ZFSet.{u}}
    {δ : Ordinal.{u}} [skolemLanguage.{u}.Structure ↥Z]
    (C : Bank skolemLanguage.{u} Z (δ+1).ToType) (un : C.Unary P)
    {s : skolemLanguage.{u}.Functions 2} (sep : Separates Z s)
    (wit : HasWitnesses skolemLanguage Z P)
    (sub : D ⊆ Z)
    (read : ∀ {j : ℕ} (φ : language.Formula (Fin j)) (v : Fin j → ↥D),
      @Formula.Realize language _ (structureOn P Z) _ (atRoot.{u} φ) (inclusion sub ∘ v) ↔
        @Formula.Realize language _ (structureOn x D) _ φ v)
    (S : V K) (truth : ∀ t, testCode δ t ∈ S.val ↔ C.truth P t)
    {n : ℕ} (φ : language.Formula (Fin m)) (ts : Fin m → FinTerm δ n)
    (p : Fin n → Index.{u}) (hp : StrictMono p) (v : Fin m → ↥D)
    (hv : ∀ j, (v j).val = ((ts j).realize (Sum.elim (C.point ∘ p) C.param)).val) :
    testCode δ ⟨n,m,atRoot.{u} φ,ts⟩ ∈ S.val ↔
      @Formula.Realize language _ (structureOn x D) _ φ v := by
  have eq : (fun j => (ts j).realize (Sum.elim (C.point ∘ p) C.param)) = inclusion sub ∘ v :=
    funext fun j => Subtype.ext (hv j).symm
  rw [truth,Bank.truth_at un sep wit _ _ p hp,eq]
  exact read φ v

/-- The fixed predicate is interpreted on every limit hull at its true height.
The dispersed stages cover the entire root class. -/
theorem root_union {P : ZFSet.{u}} {δ : Ordinal.{u}} (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord)
    (bound : P ⊆ δ.toZFSet) (small : δ < κ.ord)
    [skolemLanguage.{u}.Structure ↥(levels P κ.ord)]
    (C : Bank skolemLanguage.{u} (levels P κ.ord) (δ+1).ToType)
    (S : SourceExpansion skolemLanguage (levels P κ.ord) P levels) (un : C.Unary P)
    (laws : HullConclusions S C un)
    (trans : T.IsTransitive) (edges : ∀ i j, R i j ↔ (f i).val ∈ (f j).val)
    (track' : P = ordinalTrack R r) :
    (∀ j : LimitIndex κ,
      let b := (C.hull j.val.val).rank
      b < κ.ord ∧ C.hull j.val.val = levels P b ∧ (f r).val ∈ C.hull j.val.val ∧
      levels (f r).val b ⊆ C.hull j.val.val ∧
      Elementary (f r).val (levels (f r).val b) (f r).val (levels (f r).val κ.ord)) ∧
    ZFSet.iUnion (fun j : LimitIndex κ => levels (f r).val (C.hull j.val.val).rank) =
      levels (f r).val κ.ord := by
  let M : World.{u} := ⟨levels,P,κ,δ,observed,hk,good,bound,small⟩
  have lt (j : LimitIndex κ) : (C.hull j.val.val).rank < κ.ord :=
    ZFSet.mem_vonNeumann.mp (laws.2.2.2.2.1 _ j.val.property).1
  constructor
  · intro j
    have eq := laws.2.2.2.1 j.val.val
    have er := (congrArg ZFSet.rank eq).trans (observed.rank_eq P _)
    have he := eq.trans (congrArg (levels P) er.symm)
    have el := laws.2.2.2.2.2.2.2.2.1 j
    rw [he] at el
    obtain ⟨hx,sub,e⟩ := root_elementary M f R trans edges r track' (lt j) el
    exact ⟨lt j,he,he.symm ▸ hx,fun _ h => by rw [he]; exact sub h,e⟩
  · apply ZFSet.ext
    intro y
    rw [ZFSet.mem_iUnion]
    constructor
    · rintro ⟨j,h⟩
      exact observed.monotone _ (lt j).le h
    · intro h
      obtain ⟨a,ha,hy⟩ :=
        (observed.limit_iff _ (Cardinal.isSuccLimit_ord hk.aleph0_lt.le) y).mp h
      obtain ⟨j,_,hj,_⟩ := cover_heights C observed S un laws a ha
      exact ⟨j,observed.monotone _ hj.le hy⟩

def Repointing (M : World.{u}) (δ : Ordinal.{u}) (z : ZFSet.{u}) : Prop :=
  (∀ q : Index.{u} ↪ ↥M.X, EarlyPoints M.level M.A δ M.κ.ord q →
    ∃ q' : Index.{u} ↪ ↥(M.level z M.κ.ord),
      (∀ c, (q' c).val = (q c).val) ∧ EarlyPoints M.level z δ M.κ.ord q') ∧
  ∃ sub : M.level z M.κ.ord ⊆ M.X,
    ∀ {n : ℕ} (φ : language.Formula (Fin n)) (v : Fin n → ↥(M.level z M.κ.ord)),
      (atRoot.{u} φ).Realize (inclusion sub ∘ v) ↔
        @Formula.Realize language _ (structureOn z (M.level z M.κ.ord)) _ φ v

include ht hr track in
theorem repoint (δ : Ordinal.{u}) : Repointing W δ (f r).val := by
  refine ⟨?_,root_truth W f R ht hr r track⟩
  intro q early
  exact ⟨W.retypePoints (f r).val q early.ord,fun _ => rfl,
    root_points W f R ht hr r track early⟩

/-! ## Intrinsic generation of the term domain at each internal length -/

/-- Only internal quantifiers occur in these graph constraints. -/
def VectorOf (Z a T' g : ZFSet.{u}) : Prop :=
  (∀ p : Z, p.val ∈ g → ∃ i y : Z, i.val ∈ a ∧ y.val ∈ T' ∧
    p.val = ZFSet.pair i.val y.val) ∧
  ∀ i : Z, i.val ∈ a → ∃ y : Z, ZFSet.pair i.val y.val ∈ g ∧
    ∀ z : Z, ZFSet.pair i.val z.val ∈ g → z.val = y.val

theorem vector_def {I : Type} {a t g : (I → ↥(V κ)) → ZFSet.{u}}
    (hk : κ.IsInaccessible) (ha : DefF a) (ht' : DefF t) (hg : DefF g) :
    DefP (fun v => VectorOf (V κ) (a v) (t v) (g v)) := by
  have p := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have i := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DefF.var (κ := κ) (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have entry := ((i.lift.mem ha.lift.lift.lift).and
    ((y.mem ht'.lift.lift.lift).and (p.lift.lift.eq (i.lift.pair y hk)))).ex.ex
  have uniq := (((p.lift.lift.pair y hk).mem hg.lift.lift.lift).imp (y.eq i.lift)).all
  have output := (((p.lift.pair i hk).mem hg.lift.lift).and uniq).ex
  exact ((p.mem hg.lift).imp entry).all.and ((p.mem ha.lift).imp output).all

theorem vector_iff (hk : κ.IsInaccessible) {g b : V κ} {n : ℕ} :
    VectorOf (V κ) (numeral n) b.val g.val ↔
      ∃ v : Fin n → ZFSet.{u}, (∀ j, v j ∈ b.val) ∧ g.val = argumentGraph v := by
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  constructor
  · rintro ⟨entries,funct⟩
    let pos (j : Fin n) : V κ := ⟨_,nat_mem hk j.val⟩
    choose v hv hv' using fun j => funct (pos j) (mem_nat.mpr ⟨j,rfl⟩)
    refine ⟨fun j => (v j).val,fun j => ?_,?_⟩
    · obtain ⟨_,_,_,hy,he⟩ := entries ⟨_,tr.mem_trans (hv j) g.property⟩ (hv j)
      change (v j).val ∈ b.val
      rw [(ZFSet.pair_inj.mp he).2]
      exact hy
    · apply ZFSet.ext
      intro p
      constructor
      · intro hp
        obtain ⟨i,y,hi,_,eq⟩ := entries ⟨p,tr.mem_trans hp g.property⟩ hp
        obtain ⟨j,hj⟩ := mem_nat.mp hi
        change p = ZFSet.pair i.val y.val at eq
        rw [eq,hj] at hp ⊢
        exact (mem_argumentGraph j _).mpr (hv' j y hp)
      · intro hp
        obtain ⟨j,rfl⟩ := mem_graph.mp hp
        exact hv j.down
  · rintro ⟨v,hv,hg⟩
    rw [hg]
    constructor
    · intro p hp
      obtain ⟨j,he⟩ := mem_graph.mp hp
      exact ⟨⟨_,nat_mem hk j.down.val⟩,⟨_,tr.mem_trans (hv j.down) b.property⟩,
        mem_nat.mpr ⟨j.down,rfl⟩,hv j.down,he.symm⟩
    · intro i hi
      obtain ⟨j,hj⟩ := mem_nat.mp hi
      rw [hj]
      exact ⟨⟨_,tr.mem_trans (hv j) b.property⟩,(mem_argumentGraph j _).mpr rfl,
        fun z h => (mem_argumentGraph j z.val).mp h⟩

def Constructors (Z a b F L : ZFSet.{u}) : Prop :=
  (∀ i : Z, i.val ∈ a → ZFSet.pair (numeral 0) (ZFSet.pair (numeral 0) i.val) ∈ L) ∧
  (∀ i : Z, i.val ∈ b → ZFSet.pair (numeral 0) (ZFSet.pair (numeral 1) i.val) ∈ L) ∧
  ∀ n c p v : Z, ZFSet.pair (ZFSet.pair n.val c.val) p.val ∈ F →
    VectorOf Z n.val L v.val →
    ZFSet.pair (numeral 1) (ZFSet.pair n.val (ZFSet.pair c.val v.val)) ∈ L

theorem constructors_def {I : Type} {a b F L : (I → ↥(V κ)) → ZFSet.{u}}
    (hk : κ.IsInaccessible) (ha : DefF a) (hb : DefF b) (hf : DefF F) (hl : DefF L) :
    DefP (fun v => Constructors (V κ) (a v) (b v) (F v) (L v)) := by
  have j := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have leaf (k : ℕ) := ((DefF.numeral_const hk 0).pair
    ((DefF.numeral_const hk k).pair j hk) hk).mem hl.lift
  have t (k : Fin 4) := DefF.var (κ := κ) (I := I ⊕ Fin 4) (.inr k)
  have label := (((t 0).pair (t 1) hk).pair (t 2) hk).mem (hf.reindex Sum.inl)
  have children := vector_def hk (t 0) (hl.reindex Sum.inl) (t 3)
  have arglist := (t 0).pair ((t 1).pair (t 3) hk) hk
  have node := ((DefF.numeral_const hk 1).pair arglist hk).mem (hl.reindex Sum.inl)
  refine (((j.mem ha.lift).imp (leaf 0)).all.and
    (((j.mem hb.lift).imp (leaf 1)).all.and (label.imp (children.imp node)).alls)).congr ?_
  intro v
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h n c p w => h ![n,c,p,w],fun h w => h (w 0) (w 1) (w 2) (w 3)⟩)

variable {a : Ordinal.{u}} (F : Selectors A X)

theorem domain_closed (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : a < κ.ord) :
    Constructors (V κ) a.toZFSet (γ+1).toZFSet (selectorGraph F) (termDomain a γ) := by
  constructor
  · intro i hi
    obtain ⟨j,hj⟩ := index_of_mem hi
    rw [← hj]
    exact ZFSet.mem_range.mpr ⟨.var (.inl j),rfl⟩
  constructor
  · intro i hi
    obtain ⟨j,hj⟩ := index_of_mem hi
    rw [← hj]
    exact ZFSet.mem_range.mpr ⟨.var (.inr j),rfl⟩
  intro n c p v lab vec
  obtain ⟨k,eq,_⟩ := pair_mem_graph.mp lab
  obtain ⟨hn,hc⟩ := ZFSet.pair_inj.mp eq
  rw [← hn] at vec ⊢
  rw [← hc]
  obtain ⟨args,mem,hv⟩ := (vector_iff hk (g := v) (b := ⟨_,termDomain_mem hk hg ha⟩)).mp vec
  choose ts ht' using fun j => ZFSet.mem_range.mp (mem j)
  rw [hv,← funext ht']
  exact ZFSet.mem_range.mpr ⟨.func k.2 ts,rfl⟩

theorem domain_least (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : a < κ.ord)
    (L : V κ) (closed : Constructors (V κ) a.toZFSet (γ+1).toZFSet (selectorGraph F) L.val) :
    termDomain a γ ⊆ L.val := by
  intro z hz
  obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp hz
  clear hz
  induction t with
  | var i =>
    cases i with
    | inl j =>
      exact closed.1 ⟨_,ord_mem (j.toOrd.property.trans ha)⟩
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr j.toOrd.property)
    | inr j =>
      have h := (Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg
      exact closed.2.1 ⟨_,ord_mem (j.toOrd.property.trans h)⟩
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr j.toOrd.property)
  | @func n k t ih =>
    let v := fun j => bankTermCode a γ (t j)
    have hv := argumentGraph_mem hk (c := v) (fun j => (ZFSet.isTransitive_vonNeumann _).mem_trans
      (ih j) L.property)
    exact closed.2.2 ⟨_,nat_mem hk n⟩ ⟨_,syntax_in_V hk k.down⟩
      ⟨_,syntax_in_V hk (graphFormula F k.down)⟩ ⟨_,hv⟩
      ((pair_mem_selectorGraph F k.down _).mpr rfl)
      ((vector_iff hk (g := ⟨_,hv⟩) (b := L)).mpr ⟨v,ih,rfl⟩)

theorem least_def (hk : κ.IsInaccessible) :
    DefP (fun v : Fin 4 → ↥(V κ) =>
      ∀ z : V κ, z.val ∈ (v 3).val ↔ ∀ L : V κ,
        Constructors (V κ) (v 0).val (v 1).val (v 2).val L.val → z.val ∈ L.val) := by
  have p (j : Fin 4) := (DefF.var (κ := κ) (I := Fin 4) j).lift
  have x := DefF.var (κ := κ) (I := Fin 4 ⊕ Fin 1) (.inr 0)
  have L := DefF.var (κ := κ) (I := (Fin 4 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have c := constructors_def hk (p 0).lift (p 1).lift (p 2).lift L
  exact ((x.mem (p 3)).iff (c.imp (x.lift.mem L)).all).all

def domainFormula (hk : κ.IsInaccessible) := (least_def hk).choose

theorem domain_iff (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : a < κ.ord) (t : V κ) :
    Holds κ (domainFormula hk) ![⟨_,ord_mem ha⟩,
      ⟨_,ord_mem ((Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg)⟩,
      ⟨_,selectorGraph_mem F hk⟩,t] ↔ t.val = termDomain a γ := by
  refine ((least_def hk).choose_spec _).trans ?_
  have iff' (z : V κ) : z.val ∈ termDomain a γ ↔ ∀ L : V κ,
      Constructors (V κ) a.toZFSet (γ+1).toZFSet (selectorGraph F) L.val → z.val ∈ L.val :=
    ⟨fun h L hc => domain_least F hk hg ha L hc h,
      fun h => h ⟨_,termDomain_mem hk hg ha⟩ (domain_closed F hk hg ha)⟩
  exact ⟨fun h => ext_in t.property (termDomain_mem hk hg ha) (fun z => (h z).trans (iff' z).symm),
    fun e z => (show z.val ∈ t.val ↔ z.val ∈ termDomain a γ from by rw [e]).trans (iff' z)⟩

/-! ## Reading arbitrary ordinal placements inside Vκ -/

def put {n : ℕ} (p : Fin n → a.ToType) (t : FinTerm γ n) : CodeTerm a γ :=
  t.relabel (Sum.map p id)

def vcode (k : ℕ) (i : ZFSet.{u}) := ZFSet.pair (numeral 0) (ZFSet.pair (numeral k) i)
def fcode (n c w : ZFSet.{u}) := ZFSet.pair (numeral 1) (ZFSet.pair n (ZFSet.pair c w))

/-- Inductive clauses for the simultaneous renaming of a pair of trees.
The two vectors have the same literal arity and corresponding children. -/
def Stable (Z names symbols left right g L : ZFSet.{u}) : Prop :=
  (∀ i j : Z, ZFSet.pair i.val j.val ∈ g → ZFSet.pair (vcode 0 i.val) (vcode 0 j.val) ∈ L) ∧
  (∀ j : Z, j.val ∈ names → ZFSet.pair (vcode 1 j.val) (vcode 1 j.val) ∈ L) ∧
  ∀ n c p s t : Z, ZFSet.pair (ZFSet.pair n.val c.val) p.val ∈ symbols →
    VectorOf Z n.val left s.val → VectorOf Z n.val right t.val →
    (∀ i x y : Z, ZFSet.pair i.val x.val ∈ s.val → ZFSet.pair i.val y.val ∈ t.val →
      ZFSet.pair x.val y.val ∈ L) →
    ZFSet.pair (fcode n.val c.val s.val) (fcode n.val c.val t.val) ∈ L

def Rename (Z names symbols left right g s t : ZFSet.{u}) : Prop :=
  ∀ L : Z, Stable Z names symbols left right g L.val → ZFSet.pair s t ∈ L.val

variable {n : ℕ}

def idx (p : Fin n → a.ToType) := argumentGraph fun j => (p j : Ordinal).toZFSet

theorem idx_mem (hk : κ.IsInaccessible) (ha : a < κ.ord) (p : Fin n → a.ToType) :
    idx p ∈ V κ := argumentGraph_mem hk fun i => position_mem ha (p i)

theorem idx_read (p : Fin n → a.ToType) (i j : ZFSet.{u}) :
    ZFSet.pair i j ∈ idx p ↔ ∃ k : Fin n, numeral k.val = i ∧ (p k : Ordinal).toZFSet = j := by
  exact pair_mem_graph.trans ⟨fun ⟨k,h⟩ => ⟨k.down,h⟩,fun ⟨k,h⟩ => ⟨⟨k⟩,h⟩⟩

def renameSet (γ : Ordinal.{u}) (p : Fin n → a.ToType) :=
  ZFSet.sep (fun z => ∃ t : FinTerm γ n, z =
    ZFSet.pair (termCode (testVariable γ n) t) (bankTermCode a γ (put p t)))
      (ZFSet.prod (termDomain ω γ) (termDomain a γ))

theorem renameSet_read (p : Fin n → a.ToType) (s t : ZFSet.{u}) :
    ZFSet.pair s t ∈ renameSet γ p ↔ ∃ u : FinTerm γ n,
      s = termCode (testVariable γ n) u ∧ t = bankTermCode a γ (put p u) := by
  constructor
  · intro h
    obtain ⟨_,u,he⟩ := ZFSet.mem_sep.mp h
    exact ⟨u,ZFSet.pair_inj.mp he⟩
  · rintro ⟨u,rfl,rfl⟩
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.mem_range.mpr ⟨_,extend_code u⟩,ZFSet.mem_range_self _⟩,u,rfl⟩

theorem renameSet_stable (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : a < κ.ord)
    (p : Fin n → a.ToType) :
    Stable (V κ) (γ+1).toZFSet (selectorGraph F) (termDomain ω γ) (termDomain a γ)
      (idx p) (renameSet γ p) := by
  have hw : (ω : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord,Ordinal.card_omega0]
    exact hk.aleph0_lt
  constructor
  · intro i j h
    obtain ⟨k,hi,hj⟩ := (idx_read p _ _).mp h
    rw [← hi,← hj]
    exact (renameSet_read p _ _).mpr ⟨.var (.inl k),rfl,rfl⟩
  constructor
  · intro j h
    obtain ⟨k,hk'⟩ := index_of_mem h
    rw [← hk']
    exact (renameSet_read p _ _).mpr ⟨.var (.inr k),rfl,rfl⟩
  intro m c z s t label hs ht' sync
  obtain ⟨k,eq,_⟩ := pair_mem_graph.mp label
  obtain ⟨hn,hc⟩ := ZFSet.pair_inj.mp eq
  rw [← hn] at hs ht' ⊢
  rw [← hc]
  obtain ⟨l,hl,el⟩ := (vector_iff hk (g := s) (b := ⟨_,termDomain_mem hk hg hw⟩)).mp hs
  obtain ⟨r',hr',er⟩ := (vector_iff hk (g := t) (b := ⟨_,termDomain_mem hk hg ha⟩)).mp ht'
  rw [el,er] at sync ⊢
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  have h (j : Fin k.1) := sync ⟨_,nat_mem hk j.val⟩
    ⟨_,tr.mem_trans (hl j) (termDomain_mem hk hg hw)⟩
    ⟨_,tr.mem_trans (hr' j) (termDomain_mem hk hg ha)⟩
    ((mem_argumentGraph j _).mpr rfl) ((mem_argumentGraph j _).mpr rfl)
  choose us l' r'' using fun j => (renameSet_read p (l j) (r' j)).mp (h j)
  rw [funext l',funext r'']
  exact (renameSet_read p _ _).mpr ⟨.func k.2 us,rfl,rfl⟩

theorem rename_iff (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : a < κ.ord)
    (p : Fin n → a.ToType) (s t : ZFSet.{u}) :
    Rename (V κ) (γ+1).toZFSet (selectorGraph F) (termDomain ω γ) (termDomain a γ)
      (idx p) s t ↔ ∃ u : FinTerm γ n,
        s = termCode (testVariable γ n) u ∧ t = bankTermCode a γ (put p u) := by
  have hw : (ω : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord,Ordinal.card_omega0]
    exact hk.aleph0_lt
  constructor
  · intro h
    have hm : renameSet γ p ∈ V κ := ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset
      (prod_mem hk (termDomain_mem hk hg hw) (termDomain_mem hk hg ha))
    exact (renameSet_read p s t).mp (h ⟨_,hm⟩ (renameSet_stable F hk hg ha p))
  rintro ⟨u,rfl,rfl⟩ L stable
  induction u with
  | var j =>
    cases j with
    | inl j =>
      exact stable.1 ⟨_,nat_mem hk j.val⟩ ⟨_,position_mem ha (p j)⟩
        ((idx_read p _ _).mpr ⟨j,rfl,rfl⟩)
    | inr j =>
      have hb := (Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg
      exact stable.2.1 ⟨_,position_mem hb j⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr j.toOrd.property)
  | @func m k u ih =>
    let l (j : Fin m) := termCode (testVariable γ n) (u j)
    let b (j : Fin m) := bankTermCode a γ (put p (u j))
    have hl := argumentGraph_mem hk (c := l) (fun j =>
      termCode_mem hk (testVariable_mem hk hg n) (u j))
    have hb := argumentGraph_mem hk (c := b) (fun j =>
      termCode_mem hk (variableCode_mem hk ha hg) (put p (u j)))
    refine stable.2.2 ⟨_,nat_mem hk m⟩ ⟨_,syntax_in_V hk k.down⟩
      ⟨_,syntax_in_V hk (graphFormula F k.down)⟩ ⟨_,hl⟩ ⟨_,hb⟩
      ((pair_mem_selectorGraph F k.down _).mpr rfl)
      ((vector_iff hk (g := ⟨_,hl⟩) (b := ⟨_,termDomain_mem hk hg hw⟩)).mpr
        ⟨l,fun j => ZFSet.mem_range.mpr ⟨_,extend_code (u j)⟩,rfl⟩)
      ((vector_iff hk (g := ⟨_,hb⟩) (b := ⟨_,termDomain_mem hk hg ha⟩)).mpr
        ⟨b,fun j => ZFSet.mem_range_self _,rfl⟩) ?_
    intro i x y h1 h2
    obtain ⟨j,hj,eq⟩ := pair_mem_graph.mp h1
    rw [← hj] at h2
    have hy : y.val = b j.down := (mem_argumentGraph (c := b) j.down y.val).mp h2
    rw [← eq,hy]
    exact ih j.down

theorem stable_def {I : Type} {b F' l r' g L : (I → ↥(V κ)) → ZFSet.{u}}
    (hk : κ.IsInaccessible) (hb : DefF b) (hf : DefF F') (hl : DefF l) (hr' : DefF r')
    (hg : DefF g) (hL : DefF L) :
    DefP (fun v => Stable (V κ) (b v) (F' v) (l v) (r' v) (g v) (L v)) := by
  have x := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have y := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have u := (DefF.numeral_const hk 0).pair ((DefF.numeral_const hk 0).pair x hk) hk
  have v := (DefF.numeral_const hk 0).pair ((DefF.numeral_const hk 0).pair y hk) hk
  have w := (DefF.numeral_const hk 0).pair ((DefF.numeral_const hk 1).pair x hk) hk
  have var0 := (((x.lift.pair y hk).mem hg.lift.lift).imp
    ((u.lift.pair v hk).mem hL.lift.lift)).all.all
  have var1 := ((x.mem hb.lift).imp ((w.pair w hk).mem hL.lift)).all
  have t (j : Fin 5) := DefF.var (κ := κ) (I := I ⊕ Fin 5) (.inr j)
  have label := (((t 0).pair (t 1) hk).pair (t 2) hk).mem (hf.reindex Sum.inl)
  have left := vector_def hk (t 0) (hl.reindex Sum.inl) (t 3)
  have right := vector_def hk (t 0) (hr'.reindex Sum.inl) (t 4)
  have p (j : Fin 3) := DefF.var (κ := κ) (I := (I ⊕ Fin 5) ⊕ Fin 3) (.inr j)
  have edge (j : Fin 3) (k : Fin 5) := ((p 0).pair (p j) hk).mem ((t k).reindex Sum.inl)
  have link := ((p 1).pair (p 2) hk).mem ((hL.reindex Sum.inl).reindex Sum.inl)
  have sync := ((edge 1 3).imp ((edge 2 4).imp link)).alls
  have node (j : Fin 5) := (DefF.numeral_const hk 1).pair
    ((t 0).pair ((t 1).pair (t j) hk) hk) hk
  have result := ((node 3).pair (node 4) hk).mem (hL.reindex Sum.inl)
  have st := (label.imp (left.imp (right.imp (sync.imp result)))).alls
  refine (var0.and (var1.and st)).congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h n c p s t hl' hs ht' hsync
    exact h ![n,c,p,s,t] hl' hs ht' (fun v => hsync (v 0) (v 1) (v 2))
  · intro h w hl' hs ht' hsync
    exact h (w 0) (w 1) (w 2) (w 3) (w 4) hl' hs ht' (fun i j k => hsync ![i,j,k])

theorem rename_def {I : Type} {b F' l r' g s t : (I → ↥(V κ)) → ZFSet.{u}}
    (hk : κ.IsInaccessible) (hb : DefF b) (hf : DefF F') (hl : DefF l) (hr' : DefF r')
    (hg : DefF g) (hs : DefF s) (ht' : DefF t) :
    DefP (fun v => Rename (V κ) (b v) (F' v) (l v) (r' v) (g v) (s v) (t v)) := by
  have L := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  exact ((stable_def hk hb.lift hf.lift hl.lift hr'.lift hg.lift L).imp
    ((hs.lift.pair ht'.lift hk).mem L)).all

def Rising (Z g : ZFSet.{u}) : Prop :=
  ∀ i j x y : Z, ZFSet.pair i.val x.val ∈ g → ZFSet.pair j.val y.val ∈ g →
    i.val ∈ j.val → x.val ∈ y.val

theorem rising_def {I : Type} {g : (I → ↥(V κ)) → ZFSet.{u}} (hk : κ.IsInaccessible)
    (hg : DefF g) : DefP (fun v => Rising (V κ) (g v)) := by
  have t (j : Fin 4) := DefF.var (κ := κ) (I := I ⊕ Fin 4) (.inr j)
  have h (i j : Fin 4) := ((t i).pair (t j) hk).mem (hg.reindex Sum.inl)
  refine ((h 0 2).imp ((h 1 3).imp (((t 0).mem (t 1)).imp ((t 2).mem (t 3))))).alls.congr ?_
  exact fun _ => ⟨fun H i j x y => H ![i,j,x,y],fun H v => H (v 0) (v 1) (v 2) (v 3)⟩

theorem rising_iff (hk : κ.IsInaccessible) (ha : a < κ.ord) (g : V κ) :
    VectorOf (V κ) (numeral n) a.toZFSet g.val ∧ Rising (V κ) g.val ↔
      ∃ p : Fin n → a.ToType, StrictMono p ∧ g.val = idx p := by
  have pos (p : Fin n → a.ToType) : Rising (V κ) (idx p) ↔ StrictMono p := by
    constructor
    · intro h i j hij
      have lt := h ⟨_,nat_mem hk i.val⟩ ⟨_,nat_mem hk j.val⟩
        ⟨_,position_mem ha (p i)⟩ ⟨_,position_mem ha (p j)⟩
        ((idx_read p _ _).mpr ⟨i,rfl,rfl⟩) ((idx_read p _ _).mpr ⟨j,rfl,rfl⟩)
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hij))
      exact (@Ordinal.ToType.mk a).symm.lt_iff_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp lt)
    · intro h i j x y hi hj
      obtain ⟨k,ei,ex⟩ := (idx_read p _ _).mp hi
      obtain ⟨l,ej,ey⟩ := (idx_read p _ _).mp hj
      rw [← ei,← ej,← ex,← ey]
      intro hkl
      have lt : k < l := Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hkl)
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((@Ordinal.ToType.mk a).symm.strictMono (h lt))
  rw [vector_iff hk (g := g) (b := ⟨_,ord_mem ha⟩)]
  constructor
  · rintro ⟨⟨v,hv,hg⟩,h⟩
    choose p hp using fun j => index_of_mem (hv j)
    have eq : g.val = idx p := hg.trans (congrArg argumentGraph (funext hp).symm)
    exact ⟨p,(pos p).mp (eq ▸ h),eq⟩
  · rintro ⟨p,hp,eq⟩
    rw [eq]
    exact ⟨⟨_,fun j => Ordinal.toZFSet_mem_toZFSet_iff.mpr (p j).toOrd.property,rfl⟩,
      (pos p).mpr hp⟩

def twoArgs (x y : ZFSet.{u}) : ZFSet.{u} :=
  {ZFSet.pair (numeral 0) x,ZFSet.pair (numeral 1) y}

theorem twoArgs_eq (v : Fin 2 → ZFSet.{u}) :
    argumentGraph v = twoArgs (v 0) (v 1) := by
  apply ZFSet.ext
  intro z
  rw [twoArgs,ZFSet.mem_pair,argumentGraph,mem_graph]
  constructor
  · rintro ⟨⟨i⟩,h⟩
    have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by simp [Fin.forall_fin_two]
    rcases two i with rfl | rfl
    · exact .inl h.symm
    · exact .inr h.symm
  · rintro (rfl|rfl)
    · exact ⟨⟨0⟩,rfl⟩
    · exact ⟨⟨1⟩,rfl⟩

/-- A positive binary test with a *common* increasing ordinal placement.
The tuple may have unused positions. -/
def Placed (Z om a b F' l t S c x y : ZFSet.{u}) : Prop :=
  ∃ n g u v : Z, n.val ∈ om ∧ VectorOf Z n.val a g.val ∧ Rising Z g.val ∧
    Rename Z b F' l t g.val u.val x ∧ Rename Z b F' l t g.val v.val y ∧
    key n.val (numeral 2) c (twoArgs u.val v.val) ∈ S

theorem placed_def {I : Type} {om a' b f' l t S c x' y : (I → ↥(V κ)) → ZFSet.{u}}
    (hk : κ.IsInaccessible) (ho : DefF om) (ha : DefF a') (hb : DefF b)
    (hf : DefF f') (hl : DefF l) (ht' : DefF t) (hs : DefF S) (hc : DefF c)
    (hx : DefF x') (hy : DefF y) :
    DefP (fun w => Placed (V κ) (om w) (a' w) (b w) (f' w) (l w) (t w) (S w) (c w)
      (x' w) (y w)) := by
  have j (k : Fin 4) := DefF.var (κ := κ) (I := I ⊕ Fin 4) (.inr k)
  have args := ((DefF.numeral_const hk 0).pair (j 2) hk).double
    ((DefF.numeral_const hk 1).pair (j 3) hk) hk
  have code := (j 0).key (DefF.numeral_const hk 2) (hc.reindex Sum.inl) args hk
  have ren {q h : (I ⊕ Fin 4 → ↥(V κ)) → ZFSet.{u}} (hq : DefF q) (hh : DefF h) :=
    rename_def hk (hb.reindex Sum.inl) (hf.reindex Sum.inl) (hl.reindex Sum.inl)
      (ht'.reindex Sum.inl) (j 1) hq hh
  have vec := vector_def hk (j 0) (ha.reindex Sum.inl) (j 1)
  have r := (ren (j 2) (hx.reindex Sum.inl)).and
    ((ren (j 3) (hy.reindex Sum.inl)).and (code.mem (hs.reindex Sum.inl)))
  apply (((j 0).mem (ho.reindex Sum.inl)).and (vec.and ((rising_def hk (j 1)).and r))).exs.congr
  exact fun _ => ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,w 2,w 3,h⟩,fun ⟨i,g,u,v,h⟩ => ⟨![i,g,u,v],h⟩⟩

def placeAt (s : Finset a.ToType) (i : Fin s.card) : a.ToType :=
  (s.orderIsoOfFin rfl i).val

theorem put_number (s : Finset a.ToType) (t : CodeTerm a γ) (h : t.varFinsetLeft ⊆ s) :
    put (placeAt s) (Bank.number s t h) = t := by
  have inv (r : CodeTerm a γ) (g : ↥r.varFinsetLeft → Fin s.card)
      (hg : ∀ i, placeAt s (g i) = i.val) :
      (r.restrictVarLeft g).relabel (Sum.map (placeAt s) id) = r := by
    induction r with
    | var i =>
      cases i with
      | inl i => simp only [Term.restrictVarLeft,Term.relabel,Sum.map_inl,hg]
      | inr i => rfl
    | func k v ih =>
      simp only [Term.restrictVarLeft,Term.relabel]
      exact congrArg (Term.func k) (funext fun j => ih j _ (fun i => hg _))
  apply inv
  intro i
  simp only [placeAt,OrderIso.apply_symm_apply]

theorem bin_code (φ : language.Formula (Fin 2)) (s t : FinTerm γ n) :
    testCode γ ⟨n,2,φ,![s,t]⟩ = key (numeral n) (numeral 2) (syntaxCode φ)
      (twoArgs (termCode (testVariable γ n) s) (termCode (testVariable γ n) t)) := by
  rw [testCode,twoArgs_eq]
  rfl

section
variable [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ+1).ToType) (U : B.Unary A)
  {s : skolemLanguage.{u}.Functions 2} (hs : Separates X s)
  (wit : HasWitnesses skolemLanguage X A)
include U hs wit

theorem binary_at (φ : language.Formula (Fin 2)) (u v : FinTerm γ n)
    (p : Fin n → a.ToType) (hp : StrictMono p) :
    testCode γ ⟨n,2,φ,![u,v]⟩ ∈ testTruth B A ↔
    @Formula.Realize language _ (structureOn (U.predImage a) (B.hull a)) _ φ
      ![B.atHull (put p u),B.atHull (put p v)] := by
  rw [testCode_mem_truth,Bank.truth_iff U hs wit φ ![u,v] p hp,map_two]
  rfl

theorem binary_sorted (φ : language.Formula (Fin 2)) (u v : CodeTerm a γ) :
    testCode γ (binaryTest φ u v) ∈ testTruth B A ↔
    @Formula.Realize language _ (structureOn (U.predImage a) (B.hull a)) _ φ
      ![B.atHull u,B.atHull v] := by
  let t := u.varFinsetLeft ∪ v.varFinsetLeft
  have mono : StrictMono (placeAt t) := fun _ _ h => (t.orderIsoOfFin rfl).strictMono h
  unfold binaryTest
  dsimp only
  rw [binary_at B U hs wit _ _ _ (placeAt t) mono,put_number,put_number]

theorem placed_iff (F' : Selectors A X) (hk : κ.IsInaccessible) (hg : γ < κ.ord)
    (ha : a < κ.ord) (φ : language.Formula (Fin 2)) (x' y : ZFSet.{u}) :
    Placed (V κ) (ω : Ordinal.{u}).toZFSet a.toZFSet (γ+1).toZFSet (selectorGraph F')
      (termDomain ω γ) (termDomain a γ) (testTruth B A) (syntaxCode φ) x' y ↔
      Hit (V κ) (testTruth B A) (syntaxMap a γ φ) (ZFSet.pair x' y) := by
  rw [hit_test B hk hg]
  constructor
  · rintro ⟨m,g,u,v,hm,hv,hr',hl,ht',h⟩
    obtain ⟨l,em⟩ := mem_ω.mp hm
    rw [em] at hv h
    obtain ⟨p,hp,hg'⟩ := (rising_iff hk ha g).mp ⟨hv,hr'⟩
    rw [hg'] at hl ht'
    obtain ⟨t,et,ex⟩ := (rename_iff F' hk hg ha p _ _).mp hl
    obtain ⟨w,ew,ey⟩ := (rename_iff F' hk hg ha p _ _).mp ht'
    rw [et,ew,← bin_code] at h
    exact ⟨put p t,put p w,ex.symm,ey.symm,
      (binary_sorted B U hs wit φ _ _).mpr ((binary_at B U hs wit φ t w p hp).mp h)⟩
  · rintro ⟨t,w,rfl,rfl,h⟩
    let l := t.varFinsetLeft ∪ w.varFinsetLeft
    let p := placeAt l
    have hp : StrictMono p := fun _ _ h => (l.orderIsoOfFin rfl).strictMono h
    let u := Bank.number l t Finset.subset_union_left
    let v := Bank.number l w Finset.subset_union_right
    let g : V κ := ⟨_,idx_mem hk ha p⟩
    have hv := (rising_iff hk ha g (n := l.card)).mpr ⟨p,hp,rfl⟩
    exact ⟨⟨_,nat_mem hk l.card⟩,g,
      ⟨_,termCode_mem hk (testVariable_mem hk hg l.card) u⟩,
      ⟨_,termCode_mem hk (testVariable_mem hk hg l.card) v⟩,
      numeral_mem_omega _,hv.1,hv.2,
      (rename_iff F' hk hg ha p _ _).mpr ⟨u,rfl,congrArg (bankTermCode a γ)
        (put_number l t Finset.subset_union_left).symm⟩,
      (rename_iff F' hk hg ha p _ _).mpr ⟨v,rfl,congrArg (bankTermCode a γ)
        (put_number l w Finset.subset_union_right).symm⟩,
      (bin_code φ u v) ▸ (show testCode γ ⟨l.card,2,φ,![u,v]⟩ ∈ testTruth B A from h)⟩
end

/-- Checking a supplied syntax table means checking every positive and
negative answer against increasing placements. No table is a fixed input. -/
def Faithful (Z om a b F' l t S c m : ZFSet.{u}) : Prop :=
  ∀ x y : Z, Hit Z S m (ZFSet.pair x.val y.val) ↔
    Placed Z om a b F' l t S c x.val y.val

theorem faithful_def {I : Type} (hk : κ.IsInaccessible) (o a' b f' l t s c m : I) :
    DefP (κ := κ) (fun v => Faithful (V κ) (v o).val (v a').val (v b).val (v f').val
      (v l).val (v t).val (v s).val (v c).val (v m).val) := by
  have p (j : I) := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inl (.inl j))
  have x := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inl (.inr 0))
  have y := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have h := DefP.hitPair hk (I := (I ⊕ Fin 1) ⊕ Fin 1)
    (.inl (.inl s)) (.inl (.inl m)) (.inl (.inr 0)) (.inr 0)
  exact (h.iff (placed_def hk (p o) (p a') (p b) (p f') (p l) (p t) (p s) (p c) x y)).all.all

abbrev Fixed := Fin 5 ⊕ Fin 4
abbrev Extended := (Fixed ⊕ Fin 1) ⊕ Fin 11

def restrictStage : StageVars → Extended := Sum.map (Sum.map Sum.inl id) id

def stagePlus (hk : κ.IsInaccessible) : language.Formula Extended :=
  let p (i : Fin 5) : Extended := .inl (.inl (.inl i))
  let u (i : Fin 4) : Extended := .inl (.inl (.inr i))
  let l : Extended := .inl (.inr 0)
  let w (i : Fin 11) : Extended := .inr i
  let verify (c : Fin 4) (t : Fin 11) :=
    (faithful_def hk (p 0) l (p 1) (u 0) (u 1) (w 8) (p 4) (u c) (w t)).choose
  (stageFormula hk).relabel restrictStage ⊓
    ((domainFormula hk).relabel ![l,p 1,u 0,w 8] ⊓
      ((domainFormula hk).relabel ![p 0,p 1,u 0,u 1] ⊓ (verify 2 9 ⊓ verify 3 10)))

def plusEnv (v : Fixed → ↥(V κ)) (l : V κ) (w : Fin 11 → ↥(V κ)) :
    Extended → ↥(V κ) := Sum.elim (Sum.elim v (fun _ => l)) w

def CheckAt (v : Fixed → ↥(V κ)) (l : V κ) (w : Fin 11 → ↥(V κ))
    (c : Fin 4) (t : Fin 11) :=
  Faithful (V κ) (v (.inl 0)).val l.val (v (.inl 1)).val (v (.inr 0)).val
    (v (.inr 1)).val (w 8).val (v (.inl 4)).val (v (.inr c)).val (w t).val

theorem stagePlus_iff (hk : κ.IsInaccessible) (v : Fixed → ↥(V κ)) (l : V κ)
    (w : Fin 11 → ↥(V κ)) :
    Holds κ (stagePlus hk) (plusEnv v l w) ↔
      Holds κ (stageFormula hk) (stageEnv (v ∘ Sum.inl) l w) ∧
      Holds κ (domainFormula hk) ![l,v (.inl 1),v (.inr 0),w 8] ∧
      Holds κ (domainFormula hk) ![v (.inl 0),v (.inl 1),v (.inr 0),v (.inr 1)] ∧
      CheckAt v l w 2 9 ∧ CheckAt v l w 3 10 := by
  let := structureOn ∅ (V κ)
  have stage : plusEnv v l w ∘ restrictStage = stageEnv (v ∘ Sum.inl) l w := by
    funext j
    rcases j with (j|j)|j <;> rfl
  have four (ρ : Fin 4 → Extended) :
      plusEnv v l w ∘ ρ = ![plusEnv v l w (ρ 0),plusEnv v l w (ρ 1),
        plusEnv v l w (ρ 2),plusEnv v l w (ρ 3)] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl
  simp only [Holds,stagePlus,Formula.realize_inf,Formula.realize_relabel,stage,four]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ((faithful_def hk _ _ _ _ _ _ _ _ _).choose_spec _)
      ((faithful_def hk _ _ _ _ _ _ _ _ _).choose_spec _))))

def everyStage (hk : κ.IsInaccessible) : language.Formula Fixed :=
  ((ordinalFormula.relabel (fun _ => .inr 0)).imp
    ((stagePlus hk).iExs (Fin 11))).iAlls (Fin 1)

theorem everyStage_iff (hk : κ.IsInaccessible) (v : Fixed → ↥(V κ)) :
    Holds κ (everyStage hk) v ↔ ∀ l : V κ, Holds κ ordinalFormula ![l] →
      ∃ w, Holds κ (stagePlus hk) (plusEnv v l w) := by
  let := structureOn ∅ (V κ)
  have eq (w : Fin 1 → ↥(V κ)) : w = fun _ => w 0 :=
    funext fun i => congrArg w (Subsingleton.elim i 0)
  simp only [Holds,everyStage,Formula.realize_iAlls,Formula.realize_imp,Formula.realize_relabel,
    Formula.realize_iExs]
  constructor
  · intro h l
    have e : (fun _ : Fin 1 => l) = ![l] := by funext i; rw [Fin.eq_zero i]; rfl
    intro hl
    exact h (fun _ => l) (by change ordinalFormula.Realize (fun _ => l); rwa [e])
  · intro h t ht'
    rw [eq t]
    apply h (t 0)
    have e : ![t 0] = (fun _ : Fin 1 => t 0) := by funext i; rw [Fin.eq_zero i]; rfl
    rw [e]
    exact ht'

theorem omega_small (hk : κ.IsInaccessible) : (ω : Ordinal.{u}) < κ.ord :=
  by rw [Cardinal.lt_ord,Ordinal.card_omega0]; exact hk.aleph0_lt

def fixedData (hk : κ.IsInaccessible) (hg : γ < κ.ord) (hP : A ∈ V κ)
    (S : V κ) : Fixed → ↥(V κ) :=
  Sum.elim (parameters hk hg hP S) ![⟨_,selectorGraph_mem F hk⟩,
    ⟨_,termDomain_mem hk hg (omega_small hk)⟩,⟨_,syntax_in_V hk equalityTest⟩,
    ⟨_,syntax_in_V hk membershipTest⟩]

theorem change_extract {Z S L P' D' R' e e' m m' : ZFSet.{u}}
    (he' : ∀ b c : Z, Hit Z S e (ZFSet.pair b.val c.val) ↔ Hit Z S e' (ZFSet.pair b.val c.val))
    (hm' : ∀ b c : Z, Hit Z S m (ZFSet.pair b.val c.val) ↔ Hit Z S m' (ZFSet.pair b.val c.val))
    (h : Extract Z S L e m P' D' R') : Extract Z S L e' m' P' D' R' := by
  refine ⟨fun z => (h.1 z).trans ?_,h.2.1,fun z => (h.2.2 z).trans ?_⟩
  · refine exists_congr fun i => exists_congr fun q =>
      and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => iff_congr Iff.rfl (he' j i)))
  · exact exists_congr fun i => exists_congr fun j => exists_congr fun q => exists_congr fun t =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hm' i j)))

section
variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
  [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  (C : Bank skolemLanguage.{u} (level A κ.ord) (γ+1).ToType)
  (S : SourceExpansion skolemLanguage (level A κ.ord) A level)
  (U : C.Unary A) (F' : Selectors A (level A κ.ord))
  (hk : κ.IsInaccessible) (hg : γ < κ.ord) (hP : A ∈ V κ)
  (laws : HullConclusions S C U)


include laws in
theorem stage_real (ha : a < κ.ord) :
    Holds κ (stagePlus hk) (plusEnv (fixedData F' hk hg hP ⟨_,testTruth_mem C A hk hg⟩) ⟨_,ord_mem ha⟩ (witnesses C hk hg ha)) := by
  apply (stagePlus_iff hk _ _ _).mpr
  exact ⟨actual_stage C laws hk hg hP ha,(domain_iff F' hk hg ha _).mpr rfl,
    (domain_iff F' hk hg (omega_small hk) _).mpr rfl,
    fun x y => (placed_iff C U S.sep_ok S.witness F' hk hg ha equalityTest x.val y.val).symm,
    fun x y => (placed_iff C U S.sep_ok S.witness F' hk hg ha membershipTest x.val y.val).symm⟩

include laws in
theorem every_real : Holds κ (everyStage hk) (fixedData F' hk hg hP ⟨_,testTruth_mem C A hk hg⟩) := by
  apply (everyStage_iff hk _).mpr
  intro l hl
  obtain ⟨b,⟨hb,eq⟩,_⟩ := (internal_ordinal κ l).mp hl
  rw [show l = ⟨_,ord_mem hb⟩ from Subtype.ext eq]
  exact ⟨_,stage_real C S U F' hk hg hP laws hb⟩

include S U in
/-- There are no premises on the witnesses, their term domains, their
placement tables, their quotient codes or their proposed collapse. -/
theorem stage_determined (ha : a < κ.ord) (w : Fin 11 → ↥(V κ))
    (hw : Holds κ (stagePlus hk) (plusEnv (fixedData F' hk hg hP ⟨_,testTruth_mem C A hk hg⟩) ⟨_,ord_mem ha⟩ w)) :
    (w 8).val = termDomain a γ ∧ (w 6).val = quotientGraph C a ∧
    (w 0).val = qDomain C a ∧ (w 1).val = qRelation C a ∧
    (w 2).val = C.hull a ∧ (w 7).val = collapseGraph C a := by
  obtain ⟨run,dom,_,ce,cm⟩ := (stagePlus_iff hk _ _ _).mp hw
  have hdom := (domain_iff F' hk hg ha (w 8)).mp dom
  obtain ⟨_,_,_,iso,_,ext,_⟩ := (realize_stage hk _ _ _).mp run
  have ext' : Extract (V κ) (testTruth C A) (w 8).val (w 9).val (w 10).val
      (w 6).val (w 0).val (w 1).val :=
    (realize_extract hk _ _ _ _ _ _ _).mp ext
  unfold CheckAt at ce cm
  rw [hdom] at ext' ce cm
  have ee (x y : V κ) : Hit (V κ) (testTruth C A) (w 9).val (ZFSet.pair x.val y.val) ↔
      Hit (V κ) (testTruth C A) (syntaxMap a γ equalityTest) (ZFSet.pair x.val y.val) :=
    (ce x y).trans (placed_iff C U S.sep_ok S.witness F' hk hg ha equalityTest x.val y.val)
  have mm (x y : V κ) : Hit (V κ) (testTruth C A) (w 10).val (ZFSet.pair x.val y.val) ↔
      Hit (V κ) (testTruth C A) (syntaxMap a γ membershipTest) (ZFSet.pair x.val y.val) :=
    (cm x y).trans (placed_iff C U S.sep_ok S.witness F' hk hg ha membershipTest x.val y.val)
  obtain ⟨hp,hd',hr'⟩ := (change_extract ee mm ext').unique
    (w 6).property (w 0).property (w 1).property (quotientGraph_mem C hk hg ha)
    (qDomain_mem C hk hg ha) (qRelation_mem C hk hg ha)
    (extract_model C hk hg ha U S.sep_ok S.witness)
  rw [show w 0 = ⟨_,qDomain_mem C hk hg ha⟩ from Subtype.ext hd',
    show w 1 = ⟨_,qRelation_mem C hk hg ha⟩ from Subtype.ext hr'] at iso
  exact ⟨hdom,hp,hd',hr',iso_unique iso (internal_iso C hk hg ha S.sep_ok)⟩

/-- The verified set passes a single first-order quantification over lengths.
Any passing witnesses yield the true level and the actual collapse.
The syntax tables for equality and membership are quantified. -/
def Determined (T' : V κ) : Prop :=
  let v := fixedData F' hk hg hP T'
  Holds κ (everyStage hk) v ∧
  ∀ (b : Ordinal.{u}) (hb : b < κ.ord) (w : Fin 11 → ↥(V κ)),
    Holds κ (stagePlus hk) (plusEnv v ⟨_,ord_mem hb⟩ w) →
      (w 8).val = termDomain b γ ∧ (w 6).val = quotientGraph C b ∧
      (w 0).val = qDomain C b ∧ (w 1).val = qRelation C b ∧
      (w 2).val = C.hull b ∧ (w 7).val = collapseGraph C b ∧
      (w 2).val = level A (w 2).val.rank ∧ (w 2).val.rank < κ.ord ∧
      WellFounded (fun i j : (w 0).val => ZFSet.pair i.val j.val ∈ (w 1).val) ∧
      Holds κ (termLawsFormula hk)
        ![⟨_,prior_mem C hk hg hb⟩,⟨_,moves_mem C hk hg hb⟩,w 6,w 7] ∧
      Holds κ (checkFormula hk) ![w 0,w 1,w 2,⟨_,hP⟩,⟨_,links_mem C hk hg hb⟩,T']

include S U in
theorem determine (obs : LevelObservation level) (checks : Checks C S U hk hg hP) :
    Determined C F' hk hg hP ⟨_,theory_mem C hk hg⟩ := by
  obtain ⟨ls,_,_,_,_,_,_,t,_,eq,et,_⟩ := checks
  have he : (⟨_,theory_mem C hk hg⟩ : V κ) = ⟨_,testTruth_mem C A hk hg⟩ :=
    Subtype.ext (eq.symm.trans et)
  rw [he]
  refine ⟨every_real C S U F' hk hg hP ls,fun b hb w hw => ?_⟩
  obtain ⟨h8,h6,h0,h1,h2,h7⟩ := stage_determined C S U F' hk hg hP hb w hw
  refine ⟨h8,h6,h0,h1,h2,h7,?_,?_,?_,?_,?_⟩
  · rw [h2]
    have eq' := ls.2.2.2.1 b
    have h := (congrArg ZFSet.rank eq').trans (obs.rank_eq A _)
    exact eq'.trans (congrArg (level A) h.symm)
  · rw [h2]
    exact ZFSet.mem_vonNeumann.mp (ls.2.2.2.2.1 b hb).1
  · rw [h0,h1]
    exact qRelation_wf C b
  · rw [show w 6 = ⟨_,quotientGraph_mem C hk hg hb⟩ from Subtype.ext h6,
      show w 7 = ⟨_,collapseGraph_mem C hk hg hb⟩ from Subtype.ext h7]
    exact internal_laws C ls hk hg hb
  · rw [show w 0 = ⟨_,qDomain_mem C hk hg hb⟩ from Subtype.ext h0,
      show w 1 = ⟨_,qRelation_mem C hk hg hb⟩ from Subtype.ext h1,
      show w 2 = ⟨_,small_hull C hk hg hb⟩ from Subtype.ext h2]
    exact internal_check C hk hg hb hP U S.sep_ok S.witness (ls.2.1 b)
end


/-! ## Verification of the complete evaluation graph on the source cut -/

def CallEnv (Z g s y v : ZFSet.{u}) : Prop :=
  ∀ p : Z, p.val ∈ v ↔ p.val = ZFSet.pair (freeKey 0) y ∨
    ∃ i t z : Z, ZFSet.pair i.val t.val ∈ s ∧ ZFSet.pair t.val z.val ∈ g ∧
      p.val = ZFSet.pair (ZFSet.pair (numeral 0) (insert i.val i.val)) z.val

theorem callEnv_def {I : Type} {g s y v : (I → ↥(V κ)) → ZFSet.{u}}
    (hk : κ.IsInaccessible) (hg : DefF g) (hs : DefF s) (hy : DefF y) (hv : DefF v) :
    DefP (fun r => CallEnv (V κ) (g r) (s r) (y r) (v r)) := by
  have p := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have f (j : Fin 3) := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 3) (.inr j)
  have k := (DefF.numeral_const (I := I ⊕ Fin 1) hk 0).pair (DefF.numeral_const hk 0) hk
  have head := p.eq (k.pair hy.lift hk)
  have z := ((DefF.numeral_const hk 0).pair ((f 0).insert (f 0) hk) hk).pair (f 2) hk
  have test := (((f 0).pair (f 1) hk).mem (hs.lift.reindex Sum.inl)).and
    ((((f 1).pair (f 2) hk).mem (hg.lift.reindex Sum.inl)).and
      ((p.reindex Sum.inl).eq z))
  refine ((p.mem hv.lift).iff (head.or test.exs)).all.congr fun r => forall_congr' fun x =>
    iff_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,w 2,h⟩,fun ⟨i,t,y,h⟩ => ⟨![i,t,y],h⟩⟩

theorem callEnv_iff (hk : κ.IsInaccessible) (hd : D ∈ V κ)
    (ts : Fin n → ZFSet.{u}) (ht : ∀ j, ts j ∈ V κ)
    (ys : Fin n → ↥D) {g : ZFSet.{u}}
    (read : ∀ j z, ZFSet.pair (ts j) z ∈ g ↔ (ys j).val = z)
    (y : D) (v : V κ) :
    CallEnv (V κ) g (argumentGraph ts) y.val v.val ↔
      v.val = env (Fin.cons y ys) (default : Fin 0 → ↥D) := by
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  have succ (j : Fin n) : natCode.{u} j.succ.val = insert (natCode j.val) (natCode j.val) := by
    unfold natCode
    rw [Fin.val_succ, Nat.cast_succ, Ordinal.toZFSet_add_one]
  have hm (p : V κ) :
      p.val ∈ env (Fin.cons y ys) (default : Fin 0 → ↥D) ↔
      p.val = ZFSet.pair (freeKey 0) y.val ∨ ∃ i t z : V κ,
        ZFSet.pair i.val t.val ∈ argumentGraph ts ∧ ZFSet.pair t.val z.val ∈ g ∧
        p.val = ZFSet.pair (ZFSet.pair (numeral 0) (insert i.val i.val)) z.val := by
    constructor
    · intro hp
      obtain ⟨j,hj⟩ := mem_graph.mp hp
      cases j with
      | inr j => exact Fin.elim0 j
      | inl j =>
        cases j using Fin.cases with
        | zero => exact Or.inl hj.symm
        | succ i =>
          refine Or.inr ⟨⟨_,nat_mem hk i.val⟩,⟨_,ht i⟩,⟨_,tr.mem_trans (ys i).property hd⟩,
            (mem_argumentGraph i _).mpr rfl,(read i _).mpr rfl,?_⟩
          change p.val = ZFSet.pair (ZFSet.pair (numeral 0) (insert (natCode i.val) (natCode i.val))) (ys i).val
          rw [← succ]
          simp only [Sum.elim_inl,Fin.cons_succ] at hj
          exact hj.symm
    · rintro (he|⟨i,t,z,hi,ht',he⟩)
      · exact mem_graph.mpr ⟨.inl 0,he.symm⟩
      obtain ⟨j,hj⟩ := mem_graph.mp hi
      obtain ⟨hi',ht''⟩ := ZFSet.pair_inj.mp hj
      rw [← ht''] at ht'
      rw [he,← hi',← (read j.down _).mp ht',← succ]
      refine mem_graph.mpr ⟨.inl j.down.succ,?_⟩
      simp only [Sum.elim_inl,Fin.cons_succ]
      rfl
  constructor
  · intro h
    apply ZFSet.ext
    intro p
    exact ⟨fun hp => let t : V κ := ⟨p,tr.mem_trans hp v.property⟩
                     (hm t).mpr ((h t).mp hp),
      fun hp => let t : V κ := ⟨p,tr.mem_trans hp (env_small hk hd (Fin.cons y ys))⟩
                (h t).mpr ((hm t).mp hp)⟩
  · intro eq p
    rw [eq]
    exact hm p

def Evaluates (Z b F' l D' P' pts g : ZFSet.{u}) : Prop :=
  VectorOf Z l D' g ∧
  (∀ i y : Z, ZFSet.pair i.val y.val ∈ pts → ZFSet.pair (vcode 0 i.val) y.val ∈ g) ∧
  (∀ i : Z, i.val ∈ b → ZFSet.pair (vcode 1 i.val) i.val ∈ g) ∧
  ∀ n c p s y v : Z, ZFSet.pair (ZFSet.pair n.val c.val) p.val ∈ F' →
    VectorOf Z n.val l s.val → y.val ∈ D' → CallEnv Z g s.val y.val v.val →
    ValidAt Z D' P' (key (insert n.val n.val) (numeral 0) p.val v.val) tags →
    ZFSet.pair (fcode n.val c.val s.val) y.val ∈ g

theorem evaluates_def (hk : κ.IsInaccessible) :
    DefP (fun v : Fin 7 → ↥(V κ) => Evaluates (V κ) (v 0).val (v 1).val (v 2).val
      (v 3).val (v 4).val (v 5).val (v 6).val) := by
  have a (i : Fin 7) := DefF.var (κ := κ) i
  have i := DefF.var (κ := κ) (I := Fin 7 ⊕ Fin 1) (.inr 0)
  have y := DefF.var (κ := κ) (I := (Fin 7 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have var' (k : ℕ) := (DefF.numeral_const hk 0).pair ((DefF.numeral_const hk k).pair i hk) hk
  have points := (((i.lift.pair y hk).mem (a 5).lift.lift).imp
    (((var' 0).lift.pair y hk).mem (a 6).lift.lift)).all.all
  have names := ((i.mem (a 0).lift).imp (((var' 1).pair i hk).mem (a 6).lift)).all
  have t (j : Fin 6) := DefF.var (κ := κ) (I := Fin 7 ⊕ Fin 6) (.inr j)
  have u (j : Fin 7) := (a j).reindex (Sum.inl (β := Fin 6))
  have label := (((t 0).pair (t 1) hk).pair (t 2) hk).mem (u 1)
  have vs := vector_def hk (t 0) (u 2) (t 3)
  have args := callEnv_def hk (u 6) (t 3) (t 4) (t 5)
  have rw' := ((t 0).insert (t 0) hk).key (DefF.numeral_const hk 0) (t 2) (t 5) hk
  have sat := DefP.sat hk (u 3) (u 4) rw'
  have node := (DefF.numeral_const hk 1).pair ((t 0).pair ((t 1).pair (t 3) hk) hk) hk
  have step := (label.imp (vs.imp (((t 4).mem (u 3)).imp
    (args.imp (sat.imp ((node.pair (t 4) hk).mem (u 6))))))).alls
  refine ((vector_def hk (a 2) (a 3) (a 6)).and (points.and (names.and step))).congr
    fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact ⟨fun h n c p s y v => h ![n,c,p,s,y,v],
    fun h w => h (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)⟩


theorem vector_func {l d' g : V κ} :
    VectorOf (V κ) l.val d'.val g.val ↔ ZFSet.IsFunc l.val d'.val g.val := by
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  constructor
  · rintro ⟨entries,out⟩
    have prod : g.val ⊆ ZFSet.prod l.val d'.val := by
      intro p hp
      obtain ⟨i,y,hi,hy,he⟩ := entries ⟨_,tr.mem_trans hp g.property⟩ hp
      exact ZFSet.mem_prod.mpr ⟨_,hi,_,hy,he⟩
    refine ⟨prod,?_⟩
    intro i hi
    obtain ⟨y,hy,h⟩ := out ⟨_,tr.mem_trans hi l.property⟩ hi
    exact ⟨y.val,hy,fun z hz => h ⟨z,tr.mem_trans
      (ZFSet.pair_mem_prod.mp (prod hz)).2 d'.property⟩ hz⟩
  · rintro ⟨prod,out⟩
    constructor
    · intro p hp
      obtain ⟨i,hi,y,hy,he⟩ := ZFSet.mem_prod.mp (prod hp)
      exact ⟨⟨_,tr.mem_trans hi l.property⟩,⟨_,tr.mem_trans hy d'.property⟩,hi,hy,he⟩
    · intro i hi
      obtain ⟨y,hy,h⟩ := out _ hi
      exact ⟨⟨_,tr.mem_trans (ZFSet.pair_mem_prod.mp (prod hy)).2 d'.property⟩,hy,fun z => h z.val⟩

section
variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
  [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  (C : Bank skolemLanguage.{u} (level A κ.ord) (γ+1).ToType)
  (obs : LevelObservation level) (gen : Generated level C)
  (hk : κ.IsInaccessible) (hg : γ < κ.ord)

def points := ordGraph fun i => (C.point (initial i)).val

include obs gen hk in
theorem points_mem : points C ∈ V κ := by
  refine ordGraph_mem hk (omega_small hk) (cut_mem C obs) ?_
  intro i
  apply obs.toZFSet_subset A (C.point omegaIndex).val.rank
  rw [(gen.ord _).toZFSet_rank_eq]
  exact gen.increasing _ _ (initial_lt i)

def cutEval (t : CodeTerm ω γ) : ↥(cut C) :=
  ⟨C.eval initial t, Bank.eval_before gen.ord gen.increasing obs gen.cuts t initial omegaIndex
    (fun j _ => initial_lt j)⟩

theorem readCut (t : CodeTerm ω γ) (z : ZFSet.{u}) :
    ZFSet.pair (bankTermCode ω γ t) z ∈ evalGraph C ↔ (cutEval C obs gen t).val = z :=
  graph_read (termCode_injective (variableCode_injective ω γ)) _ t z

end

theorem evaluations_iff {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
    (L : Selectors A (level A κ.ord)) :
    letI := L.interpret
    ∀ (C : Bank skolemLanguage.{u} (level A κ.ord) (γ+1).ToType)
      (_obs : LevelObservation level) (_gen : Generated level C)
      (_el : Elementary A (cut C) A (level A κ.ord))
      (_hk : κ.IsInaccessible) (_hg : γ < κ.ord) (_hP : A ∈ V κ) (g : V κ),
      Evaluates (V κ) (γ+1).toZFSet (selectorGraph L) (termDomain ω γ) (cut C) A
        (points C) g.val ↔ g.val = evalGraph C := by
  let := L.interpret
  intro C obs gen el hk hg hP g
  let ev := cutEval C obs gen
  let code := bankTermCode.{u} ω γ
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  have hd := cut_mem C obs
  have hl := termDomain_mem hk hg (omega_small hk)
  have hc (t : CodeTerm ω γ) : code t ∈ V κ := tr.mem_trans (ZFSet.mem_range_self t) hl
  have succ (j : ℕ) : insert (numeral.{u} j) (numeral j) = numeral (j+1) := by
    unfold numeral
    rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
  have step {j : ℕ} (b : skolemLanguage.{u}.Functions j) (ts : Fin j → CodeTerm ω γ)
      (y : cut C) :
      ValidAt (V κ) (cut C) A (key (insert (numeral j) (numeral j)) (numeral 0)
        (syntaxCode (graphFormula L b.down))
        (env (Fin.cons y (ev ∘ ts)) (default : Fin 0 → ↥(cut C)))) tags ↔
        (ev (.func b ts)).val = y.val := by
    rw [succ]
    have hs := (selector_at_cut L C obs gen el hk hP b.down (ev ∘ ts)).2 y
    simp only [Holds,realize_sat] at hs
    exact hs.trans ⟨fun h => (congrArg Subtype.val h).symm,fun h => Subtype.ext h.symm⟩
  constructor
  · rintro ⟨funct,pts,labels,app⟩
    have hf := (vector_func (l := ⟨_,hl⟩) (d' := ⟨_,hd⟩) (g := g)).mp funct
    have read (t : CodeTerm ω γ) : ∀ z, ZFSet.pair (code t) z ∈ g.val ↔ (ev t).val = z := by
      induction t with
      | var i =>
        have h : ZFSet.pair (code (.var i)) (ev (.var i)).val ∈ g.val := by
          cases i with
          | inl j =>
            exact pts ⟨_,position_mem (omega_small hk) j⟩
              ⟨_,tr.mem_trans (ev (.var (.inl j))).property hd⟩
              ((pair_mem_ordGraph _ j _).mpr rfl)
          | inr j =>
            change ZFSet.pair (vcode 1 (j : Ordinal).toZFSet) (C.param j).val ∈ g.val
            rw [gen.names]
            exact labels ⟨_,position_mem ((Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg) j⟩
              (Ordinal.toZFSet_mem_toZFSet_iff.mpr j.toOrd.property)
        exact fun z => ⟨fun hz => (hf.2 _ (ZFSet.mem_range_self _)).unique h hz,fun hz => hz ▸ h⟩
      | func b ts ih =>
        let y := ev (.func b ts)
        have hh : ZFSet.pair (code (.func b ts)) y.val ∈ g.val :=
          app ⟨_,nat_mem hk _⟩ ⟨_,syntax_in_V hk b.down⟩ ⟨_,syntax_in_V hk (graphFormula L b.down)⟩
            ⟨_,argumentGraph_mem hk (fun i => hc (ts i))⟩ ⟨_,tr.mem_trans y.property hd⟩
            ⟨_,env_small hk hd (Fin.cons y (ev ∘ ts))⟩
            ((pair_mem_selectorGraph L b.down _).mpr rfl)
            ((vector_iff hk (b := ⟨_,hl⟩) (g := ⟨_,argumentGraph_mem hk (fun i => hc (ts i))⟩)).mpr
              ⟨_,fun i => ZFSet.mem_range_self (ts i),rfl⟩) y.property
            ((callEnv_iff hk hd (code ∘ ts) (fun i => hc (ts i)) (ev ∘ ts) ih y
              ⟨_,env_small hk hd (Fin.cons y (ev ∘ ts))⟩).mpr rfl) ((step b ts y).mpr rfl)
        exact fun z => ⟨fun hz => (hf.2 _ (ZFSet.mem_range_self _)).unique hh hz,fun hz => hz ▸ hh⟩
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      obtain ⟨t,ht,y,_,rfl⟩ := ZFSet.mem_prod.mp (hf.1 hp)
      obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp ht
      exact (readCut C obs gen t y).mpr ((read t y).mp hp)
    · intro hp
      obtain ⟨t,rfl⟩ := mem_graph.mp hp
      exact (read t _).mpr rfl
  · intro he
    rw [he]
    refine ⟨(vector_func (l := ⟨_,hl⟩) (d' := ⟨_,hd⟩)
      (g := ⟨_,evalGraph_mem C obs gen hk hg⟩)).mpr (evalGraph_func C obs gen),?_,?_,?_⟩
    · intro i y hi
      obtain ⟨j,hj,hv⟩ := pair_mem_graph.mp hi
      rw [← hj]
      exact (readCut C obs gen (.var (.inl j)) _).mpr hv
    · intro i hi
      obtain ⟨j,hj⟩ := index_of_mem hi
      rw [← hj]
      exact (readCut C obs gen (.var (.inr j)) _).mpr (gen.names j)
    · intro n c p s y v lab vec hy hv sat
      obtain ⟨b,eq,hp⟩ := pair_mem_graph.mp lab
      obtain ⟨hn,hc'⟩ := ZFSet.pair_inj.mp eq
      rw [← hn] at vec sat ⊢
      rw [← hc']
      rw [← hp] at sat
      obtain ⟨args,mem,hs⟩ := (vector_iff hk (g := s) (b := ⟨_,hl⟩)).mp vec
      choose ts ht' using fun j => ZFSet.mem_range.mp (mem j)
      rw [hs,← funext ht'] at hv ⊢
      rw [(callEnv_iff hk hd (code ∘ ts) (fun i => hc (ts i)) (ev ∘ ts)
        (fun i => readCut C obs gen (ts i)) ⟨_,hy⟩ v).mp hv] at sat
      exact (readCut C obs gen (.func b.2 ts) _).mpr ((step b.2 ts ⟨_,hy⟩).mp sat)


/-- The evaluation graph is bound. The source data added to the length test
are the original cut and the restriction of the points to ω. -/
abbrev SourceVars := Fixed ⊕ Fin 2

def sourceData (v : Fixed → ↥(V κ)) (D' g : V κ) :
    SourceVars → ↥(V κ) := Sum.elim v ![D',g]

theorem relabelTest {I J : Type} {B : (I → ↥(V κ)) → Prop}
    (hb : DefP B) (ρ : I → J) : DefP (fun v => B (v ∘ ρ)) := by
  let := structureOn ∅ (V κ)
  refine ⟨hb.choose.relabel ρ,fun v => ?_⟩
  rw [Formula.realize_relabel]
  exact hb.choose_spec _

theorem source_def (hk : κ.IsInaccessible) :
    DefP (fun v : SourceVars → ↥(V κ) => ∃ g : V κ,
      Evaluates (V κ) (v (.inl (.inl 1))).val (v (.inl (.inr 0))).val
        (v (.inl (.inr 1))).val (v (.inr 0)).val (v (.inl (.inl 2))).val (v (.inr 1)).val g.val ∧
      ∀ c : V κ, c.val ∈ (v (.inl (.inl 4))).val ↔ c.val ∈ (v (.inl (.inl 3))).val ∧
        Accepts (V κ) (v (.inr 0)).val (v (.inl (.inl 2))).val g.val c.val) := by
  let o (j : Fin 5) : SourceVars ⊕ Fin 1 := .inl (.inl (.inl j))
  let t (j : Fin 4) : SourceVars ⊕ Fin 1 := .inl (.inl (.inr j))
  let u (j : Fin 2) : SourceVars ⊕ Fin 1 := .inl (.inr j)
  let z : SourceVars ⊕ Fin 1 := .inr 0
  exact ((relabelTest (evaluates_def hk) ![o 1,t 0,t 1,u 0,o 2,u 1,z]).and
    (relabelTest (recognizes_def hk) ![u 0,o 2,z,o 3,o 4])).ex

def blueprintFormula (hk : κ.IsInaccessible) : language.Formula SourceVars :=
  (source_def hk).choose ⊓ (everyStage hk).relabel Sum.inl

theorem blueprint_iff {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
    (L : Selectors A (level A κ.ord)) :
    letI := L.interpret
    ∀ (C : Bank skolemLanguage.{u} (level A κ.ord) (γ+1).ToType)
      (S : SourceExpansion skolemLanguage (level A κ.ord) A level) (U : C.Unary A)
      (hk : κ.IsInaccessible) (hg : γ < κ.ord) (hP : A ∈ V κ)
      (obs : LevelObservation level) (checks : Checks C S U hk hg hP) (Z : V κ),
      Holds κ (blueprintFormula hk)
        (sourceData (fixedData L hk hg hP Z) ⟨_,cut_mem C obs⟩ ⟨_,points_mem C obs checks.1.1 hk⟩) ↔
      Z.val = theory C := by
  let := L.interpret
  intro C S U hk hg hP obs checks Z
  let := structureOn ∅ (V κ)
  let g : V κ := ⟨_,evalGraph_mem C obs checks.1.1 hk hg⟩
  have read := recognizes_iff C obs checks.1.1 hk hg hP Z
  unfold Holds recognizes at read
  rw [(recognizes_def hk).choose_spec] at read
  simp only [Holds,blueprintFormula,Formula.realize_inf,Formula.realize_relabel,
    (source_def hk).choose_spec]
  constructor
  · rintro ⟨⟨w,hw,hr⟩,_⟩
    have he : w = g := Subtype.ext
      ((evaluations_iff L C obs checks.1.1 checks.2.1 hk hg hP w).mp hw)
    rw [he] at hr
    exact read.mp hr
  · intro hz
    refine ⟨⟨g,(evaluations_iff L C obs checks.1.1 checks.2.1 hk hg hP g).mpr rfl,read.mpr hz⟩,?_⟩
    rw [show Z = ⟨_,theory_mem C hk hg⟩ from Subtype.ext hz]
    exact (determine C S U L hk hg hP obs checks).1


/-! ## The catalogue of finite tests is checked inside Vκ -/

def SlotAt (Z m k x : ZFSet.{u}) : Prop :=
  ∃ i : Z, (i.val ∈ m ∧ x = ZFSet.pair (numeral 0) i.val) ∨
    (i.val ∈ k ∧ x = ZFSet.pair (numeral 1) i.val)

def Branch (Z m S k c : ZFSet.{u}) : Prop :=
  ∃ a b : Z,
    c = node (numeral 0) (numeral 0) (numeral 0) ∨
    ((c = node (numeral 1) a.val b.val ∨ c = node (numeral 2) a.val b.val) ∧
      SlotAt Z m k a.val ∧ SlotAt Z m k b.val) ∨
    (c = node (numeral 3) a.val a.val ∧ SlotAt Z m k a.val) ∨
    (c = node (numeral 4) a.val b.val ∧ ZFSet.pair k a.val ∈ S ∧ ZFSet.pair k b.val ∈ S) ∨
    (c = node (numeral 5) (ZFSet.pair (numeral 1) k) b.val ∧ ZFSet.pair (insert k k) b.val ∈ S)

def Tree (Z m c : ZFSet.{u}) : Prop :=
  ∃ S : Z, (∀ k x : Z, ZFSet.pair k.val x.val ∈ S.val → Branch Z m S.val k.val x.val) ∧
    ZFSet.pair (numeral 0) c ∈ S.val

section
variable {I : Type} {d s i c : (I → ↥(V κ)) → ZFSet.{u}}

theorem slotAt_def (hk : κ.IsInaccessible) (hd : DefF d) (hi : DefF i) (hc : DefF c) :
    DefP (fun v => SlotAt (V κ) (d v) (i v) (c v)) := by
  have j := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  exact (((j.mem hd.lift).and (hc.lift.eq ((DefF.numeral_const hk 0).pair j hk))).or
    ((j.mem hi.lift).and (hc.lift.eq ((DefF.numeral_const hk 1).pair j hk)))).ex

theorem branch_def (hk : κ.IsInaccessible) (hd : DefF d) (hs : DefF s) (hi : DefF i) (hc : DefF c) :
    DefP (fun v => Branch (V κ) (d v) (s v) (i v) (c v)) := by
  have u := (DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)).lift
  have v := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t (j : ℕ) := DefF.numeral_const (I := (I ⊕ Fin 1) ⊕ Fin 1) hk j
  have a' := hi.lift.lift
  have test := hc.lift.lift
  have l := slotAt_def hk hd.lift.lift a' u
  have z := test.eq ((t 0).node (t 0) (t 0) hk)
  have e := ((test.eq ((t 1).node u v hk)).or (test.eq ((t 2).node u v hk))).and
    (l.and (slotAt_def hk hd.lift.lift a' v))
  have p := (test.eq ((t 3).node u u hk)).and l
  have r := (test.eq ((t 4).node u v hk)).and (((a'.pair u hk).mem hs.lift.lift).and
    ((a'.pair v hk).mem hs.lift.lift))
  have q := (test.eq ((t 5).node ((t 1).pair a' hk) v hk)).and
    (((a'.insert a' hk).pair v hk).mem hs.lift.lift)
  exact (z.or (e.or (p.or (r.or q)))).ex.ex

theorem tree_def (hk : κ.IsInaccessible) (hd : DefF d) (hc : DefF c) :
    DefP (fun v => Tree (V κ) (d v) (c v)) := by
  have a' := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have b := (DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).lift
  have y := DefF.var (κ := κ) (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have guard := (((b.pair y hk).mem a'.lift.lift).imp
    (branch_def hk hd.lift.lift.lift a'.lift.lift b y)).all.all
  exact (guard.and (((DefF.numeral_const hk 0).pair hc.lift hk).mem a')).ex

end

theorem slotAt_iff (hk : κ.IsInaccessible) :
    SlotAt (V κ) (numeral m) (numeral k) x ↔ ∃ t : language.Term (Fin m ⊕ Fin k), operand t = x := by
  constructor
  · rintro ⟨j,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · obtain ⟨l,hj⟩ := mem_nat.mp h
      rw [hj]; exact ⟨.var (.inl l),rfl⟩
    · obtain ⟨l,hj⟩ := mem_nat.mp h
      rw [hj]; exact ⟨.var (.inr l),rfl⟩
  · rintro ⟨t,rfl⟩
    cases t with
    | func b => exact Empty.elim b
    | var j =>
      cases j with
      | inl l => exact ⟨⟨_,nat_mem hk l.val⟩,.inl ⟨mem_nat.mpr ⟨l,rfl⟩,rfl⟩⟩
      | inr l => exact ⟨⟨_,nat_mem hk l.val⟩,.inr ⟨mem_nat.mpr ⟨l,rfl⟩,rfl⟩⟩

theorem tree_iff (hk : κ.IsInaccessible) (z : V κ) :
    Tree (V κ) (numeral m) z.val ↔ ∃ φ : language.Formula (Fin m), syntaxCode φ = z.val := by
  have suc (j : ℕ) : insert (numeral.{u} j) (numeral j) = numeral (j+1) := by
    unfold numeral
    rw [Nat.cast_succ,Ordinal.toZFSet_add_one]
  constructor
  · rintro ⟨S,hs,hz⟩
    have sound (c : V κ) (j : ℕ) (h : ZFSet.pair (numeral j) c.val ∈ S.val) :
        ∃ φ : language.BoundedFormula (Fin m) j, syntaxCode φ = c.val := by
      induction c using (InvImage.wf (fun t : V κ => t.val.rank) wellFounded_lt).induction
          generalizing j with
      | h c ih =>
        obtain ⟨u,v,r⟩ := hs ⟨_,nat_mem hk j⟩ c h
        rcases r with eq|⟨eq,hu,hv⟩|⟨eq,hu⟩|⟨eq,hu,hv⟩|⟨eq,hv⟩
        · exact ⟨.falsum,eq.symm⟩
        · obtain ⟨p,hp⟩ := (slotAt_iff hk).mp hu
          obtain ⟨q,hq⟩ := (slotAt_iff hk).mp hv
          rcases eq with eq|eq
          · exact ⟨.equal p q,by rw [syntaxCode,hp,hq,eq]⟩
          · exact ⟨.rel Rel.mem ![p,q],by change node _ (operand p) (operand q) = _; rw [hp,hq,eq]⟩
        · obtain ⟨p,hp⟩ := (slotAt_iff hk).mp hu
          exact ⟨.rel Rel.pred ![p],by change node _ (operand p) (operand p) = _; rw [hp,eq]⟩
        · have lt := World.below (numeral 4) u.val v.val
          rw [← eq] at lt
          obtain ⟨p,hp⟩ := ih u lt.1 j hu
          obtain ⟨q,hq⟩ := ih v lt.2 j hv
          exact ⟨.imp p q,by rw [syntaxCode,hp,hq,eq]⟩
        · have lt := (World.below (numeral 5) (boundKey j) v.val).2
          change c.val = node _ (boundKey j) v.val at eq
          rw [← eq] at lt
          change ZFSet.pair (insert (numeral j) (numeral j)) v.val ∈ S.val at hv
          rw [suc] at hv
          obtain ⟨p,hp⟩ := ih v lt (j+1) hv
          exact ⟨.all p,by rw [syntaxCode,hp,eq]⟩
    exact sound z 0 hz
  · rintro ⟨φ,eφ⟩
    let S := ZFSet.sep (fun p => ∃ (j : ℕ) (ψ : language.BoundedFormula (Fin m) j),
      ZFSet.pair (numeral j) (syntaxCode ψ) = p)
      (ZFSet.prod (ω : Ordinal.{u}).toZFSet (ZFSet.vonNeumann (ω : Ordinal.{u})))
    have small : S ∈ V κ := ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset
      (prod_mem hk (omega_mem hk) (ZFSet.vonNeumann_mem_of_lt (omega_small hk)))
    have entry {j} (ψ : language.BoundedFormula (Fin m) j) :
        ZFSet.pair (numeral j) (syntaxCode ψ) ∈ S :=
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨numeral_mem_omega j,syntaxCode_mem ψ⟩,j,ψ,rfl⟩
    refine ⟨⟨_,small⟩,?_,by rw [← eφ]; exact entry φ⟩
    intro j c h
    change ZFSet.pair j.val c.val ∈ S at h
    unfold S at h
    obtain ⟨l,ψ,he⟩ := (ZFSet.mem_sep.mp h).2
    obtain ⟨hj,hc⟩ := ZFSet.pair_inj.mp he
    change Branch (V κ) (numeral m) S j.val c.val
    rw [← hj,← hc]
    have op (t : language.Term (Fin m ⊕ Fin l)) : operand t ∈ V κ := by
      cases t with
      | func b => exact Empty.elim b
      | var i => cases i <;> exact pair_mem hk (nat_mem hk _) (nat_mem hk _)
    have sl (t : language.Term (Fin m ⊕ Fin l)) :=
      (slotAt_iff hk).mpr (Exists.intro t rfl)
    let zero : V κ := ⟨_,nat_mem hk 0⟩
    cases ψ with
    | falsum => exact ⟨zero,zero,.inl rfl⟩
    | equal u v => exact ⟨⟨_,op u⟩,⟨_,op v⟩,.inr (.inl ⟨.inl rfl,sl u,sl v⟩)⟩
    | rel r t =>
      cases r
      · exact ⟨⟨_,op (t 0)⟩,⟨_,op (t 1)⟩,.inr (.inl ⟨.inr rfl,sl _,sl _⟩)⟩
      · exact ⟨⟨_,op (t 0)⟩,zero,.inr (.inr (.inl ⟨rfl,sl _⟩))⟩
    | imp u v => exact ⟨⟨_,syntax_in_V hk u⟩,⟨_,syntax_in_V hk v⟩,
        .inr (.inr (.inr (.inl ⟨rfl,entry u,entry v⟩)))⟩
    | all u => exact ⟨zero,⟨_,syntax_in_V hk u⟩,
        .inr (.inr (.inr (.inr ⟨rfl,by rw [suc]; exact entry u⟩)))⟩


theorem finite_terms (n : ℕ) :
    x ∈ termDomain n γ ↔ ∃ t : FinTerm γ n, termCode (testVariable γ n) t = x := by
  constructor
  · intro hx
    obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp hx
    clear hx
    induction t with
    | var i =>
      cases i with
      | inr j => exact ⟨.var (.inr j),rfl⟩
      | inl j =>
        obtain ⟨i,h⟩ := mem_nat.mp (show (j : Ordinal).toZFSet ∈ numeral n from
          Ordinal.toZFSet_mem_toZFSet_iff.mpr j.toOrd.property)
        exact ⟨.var (.inl i),congrArg (vcode 0) h.symm⟩
    | func b u ih =>
      choose ts he using ih
      refine ⟨.func b ts,?_⟩
      simp only [bankTermCode,termCode] at he ⊢
      rw [funext he]
  · rintro ⟨t,rfl⟩
    induction t with
    | var i =>
      cases i with
      | inr j => exact ZFSet.mem_range.mpr ⟨.var (.inr j),rfl⟩
      | inl i =>
        obtain ⟨j,h⟩ := index_of_mem (show numeral.{u} i.val ∈ numeral n from mem_nat.mpr ⟨i,rfl⟩)
        exact ZFSet.mem_range.mpr ⟨.var (.inl j),congrArg (vcode 0) h⟩
    | func b u ih =>
      choose ts he using fun j => ZFSet.mem_range.mp (ih j)
      refine ZFSet.mem_range.mpr ⟨.func b ts,?_⟩
      simp only [bankTermCode,termCode] at he ⊢
      rw [funext he]

def IsTest (hk : κ.IsInaccessible) (om b f' z : V κ) : Prop :=
  ∃ a' m' c t' s : V κ, a'.val ∈ om.val ∧ m'.val ∈ om.val ∧
    Tree (V κ) m'.val c.val ∧ Holds κ (domainFormula hk) ![a',b,f',t'] ∧
    VectorOf (V κ) m'.val t'.val s.val ∧ z.val = key a'.val m'.val c.val s.val

theorem isTest_def (hk : κ.IsInaccessible) :
    DefP (fun v : Fin 4 → ↥(V κ) => IsTest hk (v 0) (v 1) (v 2) (v 3)) := by
  have a' (j : Fin 4) := DefF.var (κ := κ) (I := Fin 4 ⊕ Fin 5) (.inl j)
  have f' (j : Fin 5) := DefF.var (κ := κ) (I := Fin 4 ⊕ Fin 5) (.inr j)
  have domain : DefP (fun v : Fin 4 ⊕ Fin 5 → ↥(V κ) =>
      Holds κ (domainFormula hk) ![v (.inr 0),v (.inl 1),v (.inl 2),v (.inr 3)]) := by
    let := structureOn ∅ (V κ)
    refine ⟨(domainFormula hk).relabel ![.inr 0,.inl 1,.inl 2,.inr 3],fun v => ?_⟩
    rw [Formula.realize_relabel]
    have eq : v ∘ ![.inr 0,.inl 1,.inl 2,.inr 3] = ![v (.inr 0),v (.inl 1),v (.inl 2),v (.inr 3)] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => rw [Fin.eq_zero j]; rfl
    rw [eq]
  have key' := (a' 3).eq ((f' 0).key (f' 1) (f' 2) (f' 4) hk)
  have entries := (vector_def hk (f' 1) (f' 3) (f' 4)).and key'
  have test := ((f' 0).mem (a' 0)).and (((f' 1).mem (a' 0)).and
    ((tree_def hk (f' 1) (f' 2)).and (domain.and entries)))
  refine test.exs.congr fun _ => ?_
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,w 2,w 3,w 4,h⟩,
    fun ⟨u,v,c,t,s,h⟩ => ⟨![u,v,c,t,s],h⟩⟩

theorem isTest_iff (hk : κ.IsInaccessible) (hg : γ < κ.ord) (z : V κ) :
    IsTest hk ⟨_,omega_mem hk⟩
      ⟨_,ord_mem ((Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg)⟩
      ⟨_,selectorGraph_mem F hk⟩ z ↔ z.val ∈ testUniverse γ := by
  constructor
  · rintro ⟨i,j,c,t,s,hi,hj,hc,hd,hv,he⟩
    obtain ⟨n,hn⟩ := mem_ω.mp hi
    obtain ⟨l,hl⟩ := mem_ω.mp hj
    have sn := (Ordinal.natCast_lt_omega0 n).trans (omega_small hk)
    rw [show i = ⟨_,ord_mem sn⟩ from Subtype.ext hn] at hd
    have ht' := (domain_iff F hk hg sn t).mp hd
    rw [hl] at hc hv
    obtain ⟨φ,hφ⟩ := (tree_iff hk c).mp hc
    obtain ⟨args,mem,eq⟩ := (vector_iff hk (b := t) (g := s)).mp hv
    rw [ht'] at mem
    choose ts es using fun u => (finite_terms n).mp (mem u)
    rw [hn,hl,← hφ,eq,← funext es] at he
    exact ZFSet.mem_range.mpr ⟨⟨n,l,φ,ts⟩,he.symm⟩
  · intro hz
    obtain ⟨⟨n,l,φ,ts⟩,he⟩ := ZFSet.mem_range.mp hz
    have sn := (Ordinal.natCast_lt_omega0 n).trans (omega_small hk)
    let t : V κ := ⟨_,termDomain_mem hk hg sn⟩
    let s : V κ := ⟨_,argumentGraph_mem hk (fun j => termCode_mem hk
      (testVariable_mem hk hg n) (ts j))⟩
    exact ⟨⟨_,nat_mem hk n⟩,⟨_,nat_mem hk l⟩,⟨_,syntax_in_V hk φ⟩,t,s,numeral_mem_omega _,
      numeral_mem_omega _,(tree_iff hk _).mpr ⟨φ,rfl⟩,(domain_iff F hk hg sn t).mpr rfl,
      (vector_iff hk (b := t) (g := s)).mpr ⟨_,fun j => (finite_terms n).mpr ⟨ts j,rfl⟩,rfl⟩,he.symm⟩


theorem omega_test {I : Type} {o : (I → ↥(V κ)) → ZFSet.{u}}
    (hk : κ.IsInaccessible) (ho : DefF o) :
    DefP (fun v => o v = (ω : Ordinal).toZFSet) := by
  have u := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have s := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have j := DefF.var (κ := κ) (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have ind := ((DefF.numeral_const hk 0).mem s).and
    (((j.mem s.lift).imp ((j.insert j hk).mem s.lift)).all)
  refine ((u.mem ho.lift).iff (ind.imp (u.lift.mem s)).all).all.congr fun v => ?_
  have h (x : V κ) : x.val ∈ (ω : Ordinal).toZFSet ↔
      ∀ y : V κ, numeral 0 ∈ y.val ∧ (∀ a' : V κ, a'.val ∈ y.val →
        insert a'.val a'.val ∈ y.val) → x.val ∈ y.val := by
    constructor
    · intro hx y hy
      obtain ⟨l,hl⟩ := mem_ω.mp hx
      rw [hl]
      clear hl
      induction l with
      | zero => exact hy.1
      | succ i ih => rw [next_num]; exact hy.2 ⟨_,nat_mem hk i⟩ ih
    · intro hx
      apply hx ⟨_,omega_mem hk⟩
      refine ⟨numeral_mem_omega _,?_⟩
      intro a' ha'
      obtain ⟨j,hj⟩ := mem_ω.mp ha'
      rw [hj,← next_num]
      exact numeral_mem_omega _
  exact ⟨fun t => ext_in (ho.1 v) (omega_mem hk) (fun z => (t z).trans (h z).symm),
    fun he z => (show z.val ∈ o v ↔ z.val ∈ (ω : Ordinal).toZFSet by rw [he]).trans (h z)⟩

/-- Five auxiliaries in order: ω, all tests, all ω terms, equality and membership. -/
def Certified (hk : κ.IsInaccessible) (b f' : V κ) (w : Fin 5 → ↥(V κ)) : Prop :=
  (w 0).val = (ω : Ordinal).toZFSet ∧ (w 3).val = syntaxCode equalityTest ∧
    (w 4).val = syntaxCode membershipTest ∧
    Holds κ (domainFormula hk) ![w 0,b,f',w 2] ∧
    ∀ z : V κ, z.val ∈ (w 1).val ↔ IsTest hk (w 0) b f' z

abbrev Work := Fin 6 ⊕ Fin 5

theorem certified_def (hk : κ.IsInaccessible) :
    DefP (fun v : Work → ↥(V κ) => Certified hk (v (.inl 0)) (v (.inl 1)) (v ∘ Sum.inr)) := by
  have u (j : Fin 5) := DefF.var (κ := κ) (I := Work) (.inr j)
  have t (j : ℕ) := DefF.numeral_const (I := Work) hk j
  have x' (j : ℕ) := (t 0).pair (t j) hk
  have c (j : ℕ) := (t j).node (x' 0) (x' 1) hk
  have domain : DefP (fun v : Work → ↥(V κ) =>
      Holds κ (domainFormula hk) ![v (.inr 0),v (.inl 0),v (.inl 1),v (.inr 2)]) := by
    let := structureOn ∅ (V κ)
    refine ⟨(domainFormula hk).relabel ![.inr 0,.inl 0,.inl 1,.inr 2],fun v => ?_⟩
    rw [Formula.realize_relabel]
    have eq : v ∘ ![.inr 0,.inl 0,.inl 1,.inr 2] = ![v (.inr 0),v (.inl 0),v (.inl 1),v (.inr 2)] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => rw [Fin.eq_zero j]; rfl
    rw [eq]
  have z := DefF.var (κ := κ) (I := Work ⊕ Fin 1) (.inr 0)
  have cat := ((z.mem (u 1).lift).iff (relabelTest (isTest_def hk)
    ![.inl (.inr 0),.inl (.inl 0),.inl (.inl 1),.inr 0])).all
  exact (omega_test hk (u 0)).and (((u 3).eq (c 1)).and (((u 4).eq (c 2)).and (domain.and cat)))

def auxiliary (hk : κ.IsInaccessible) (hg : γ < κ.ord) : Fin 5 → ↥(V κ) :=
  ![⟨_,omega_mem hk⟩,⟨_,testUniverse_mem hk hg⟩,⟨_,termDomain_mem hk hg (omega_small hk)⟩,
    ⟨_,syntax_in_V hk equalityTest⟩,⟨_,syntax_in_V hk membershipTest⟩]

theorem certified_iff (hk : κ.IsInaccessible) (hg : γ < κ.ord) (w : Fin 5 → ↥(V κ)) :
    Certified hk ⟨_,ord_mem ((Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg)⟩
      ⟨_,selectorGraph_mem F hk⟩ w ↔ w = auxiliary hk hg := by
  constructor
  · rintro ⟨ho,he,hm,hd,hu⟩
    rw [show w 0 = ⟨_,omega_mem hk⟩ from Subtype.ext ho] at hd hu
    have eq := (domain_iff F hk hg (omega_small hk) (w 2)).mp hd
    have ht' := ext_in (w 1).property (testUniverse_mem hk hg)
      (fun z => (hu z).trans (isTest_iff F hk hg z))
    funext i
    cases i using Fin.cases with
    | zero => exact Subtype.ext ho
    | succ i =>
      cases i using Fin.cases with
      | zero => exact Subtype.ext ht'
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Subtype.ext eq
        | succ i =>
          cases i using Fin.cases with
          | zero => exact Subtype.ext he
          | succ i => rw [Fin.eq_zero i]; exact Subtype.ext hm
  · rintro rfl
    exact ⟨rfl,rfl,rfl,(domain_iff F hk hg (omega_small hk) _).mpr rfl,
      fun z => (isTest_iff F hk hg z).symm⟩

def routing : SourceVars → Work :=
  Sum.elim (Sum.elim ![.inr 0,.inl 0,.inl 2,.inr 1,.inl 3]
    ![.inl 1,.inr 2,.inr 3,.inr 4]) ![.inl 4,.inl 5]

/-- Free entries are the name bound, selector syntax, predicate, proposed theory,
source cut and sequence of the first ω points. No catalogue or evaluation is supplied. -/
def templateFormula (hk : κ.IsInaccessible) : language.Formula (Fin 6) :=
  ((certified_def hk).choose ⊓ (blueprintFormula hk).relabel routing).iExs (Fin 5)

theorem template_iff {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
    (L : Selectors A (level A κ.ord)) :
    letI := L.interpret
    ∀ (C : Bank skolemLanguage.{u} (level A κ.ord) (γ+1).ToType)
      (S : SourceExpansion skolemLanguage (level A κ.ord) A level) (U : C.Unary A)
      (hk : κ.IsInaccessible) (hg : γ < κ.ord) (hP : A ∈ V κ)
      (obs : LevelObservation level) (checks : Checks C S U hk hg hP) (Z : V κ),
      Holds κ (templateFormula hk)
        ![⟨_,ord_mem ((Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg)⟩,
          ⟨_,selectorGraph_mem L hk⟩,⟨_,hP⟩,Z,⟨_,cut_mem C obs⟩,⟨_,points_mem C obs checks.1.1 hk⟩] ↔
      Z.val = theory C := by
  let := L.interpret
  intro C S U hk hg hP obs checks Z
  let := structureOn ∅ (V κ)
  let b : V κ := ⟨_,ord_mem ((Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg)⟩
  let f' : V κ := ⟨_,selectorGraph_mem L hk⟩
  let d' : V κ := ⟨_,cut_mem C obs⟩
  let g : V κ := ⟨_,points_mem C obs checks.1.1 hk⟩
  let v : Fin 6 → ↥(V κ) := ![b,f',⟨_,hP⟩,Z,d',g]
  have eq : Sum.elim v (auxiliary hk hg) ∘ routing =
      sourceData (fixedData L hk hg hP Z) d' g := by
    funext i
    rcases i with (i|i)|i
    · revert i
      simp only [Fin.forall_fin_succ]
      exact ⟨rfl,rfl,rfl,rfl,rfl,fun i => Fin.elim0 i⟩
    · revert i
      simp only [Fin.forall_fin_succ]
      exact ⟨rfl,rfl,rfl,rfl,fun i => Fin.elim0 i⟩
    · revert i
      exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩
  change (templateFormula hk).Realize v ↔ _
  simp only [templateFormula,Formula.realize_iExs,Formula.realize_inf,
    (certified_def hk).choose_spec,Formula.realize_relabel]
  have read := blueprint_iff L C S U hk hg hP obs checks Z
  constructor
  · rintro ⟨w,hw,h⟩
    rw [(certified_iff L hk hg w).mp hw,eq] at h
    exact read.mp h
  · intro h
    refine ⟨auxiliary hk hg,(certified_iff L hk hg _).mpr rfl,?_⟩
    rw [eq]
    exact read.mpr h

/-- Expose the two original embeddings and the actual bank throughout. -/
def PackedResult (R : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hk : κ.IsInaccessible) (hg : γ < κ.ord) (ha : A ∈ V κ) : Prop :=
  let X := levels A κ.ord
  let P := TwoTracks.pack R r γ A
  ∃ (p : Index.{u} ↪ ↥(levels P κ.ord)) (q : Index.{u} ↪ ↥X),
    TailType P p ∧ (∀ c, (q c).val = (p c).val) ∧ EarlyPoints levels A γ κ.ord q ∧
    ∃ F : Selectors A X, letI := F.interpret
    ∃ (E : SourceExpansion skolemLanguage X A levels)
      (B : Bank skolemLanguage X (γ+1).ToType) (U : B.Unary A),
      B.point = q ∧ cut (level := levels) (A := A) (κ := κ) B = levels A (p omegaIndex).val.rank ∧ U.symbol = E.pred ∧
      selectorGraph F ∈ V κ ∧
      ∃ checks : Checks (level := levels) (A := A) (κ := κ) B E U hk hg ha,
      (∀ Z : V κ, Holds κ (templateFormula hk)
        ![⟨_,ord_mem ((Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hg)⟩,
          ⟨_,selectorGraph_mem F hk⟩,⟨_,ha⟩,Z,
          ⟨_,cut_mem (level := levels) (A := A) (κ := κ) B observed⟩,
          ⟨_,points_mem (level := levels) (A := A) (κ := κ) B observed checks.1.1 hk⟩] ↔
        Z.val = theory (level := levels) (A := A) (κ := κ) B) ∧
      Determined (level := levels) (A := A) (κ := κ) B F hk hg ha
        ⟨_,theory_mem (level := levels) (A := A) (κ := κ) B hk hg⟩

theorem packed (hk : κ.IsInaccessible)
    (good : ∀ P ⊆ κ.ord.toZFSet, Good levels P κ.ord)
    (R : d.ToType → d.ToType → Prop) (r : d.ToType) (hd : d < κ.ord)
    (sub : A ⊆ γ.toZFSet) (hg : γ < κ.ord) (ha : A ∈ V κ) :
    PackedResult R r hk hg ha := by
  obtain ⟨_,_,_,_,bound,small⟩ := TwoTracks.bounded_pack R r hk hd hg sub
  let W : World.{u} := ⟨levels,TwoTracks.pack R r γ A,κ,TwoTracks.packBound d γ,
    observed,hk,good,bound,small⟩
  obtain ⟨p,q,_,tail,same,early,_,F,S,points,values,gen,⟨U,sym⟩,_,_⟩ :=
    W.packedSkolemCuts R r sub rfl
  let := F.interpret
  refine ⟨p,q,tail,same,early,F,S,_,U,points,?_,sym,selectorGraph_mem F hk,?_⟩
  · exact congrArg (fun x : ZFSet.{u} => levels A x.rank) (values omegaIndex)
  · have elem := early.elem omegaIndex
    rw [← points] at elem
    have checks := verified _ observed gen elem S U hk hg ha sub
    exact ⟨checks,template_iff F _ S U hk hg ha observed checks,determine _ S U F hk hg ha observed checks⟩

/-- No extra track needs to be supplied for a general bounded set of ordinals. -/
theorem bounded (hk : κ.IsInaccessible)
    (good : ∀ P ⊆ κ.ord.toZFSet, Good levels P κ.ord)
    (sub : A ⊆ γ.toZFSet) (hg : γ < κ.ord) :
    ∃ (ha : A ∈ V κ) (r : (1 : Ordinal.{u}).ToType),
      PackedResult (fun _ _ => False) r hk hg ha := by
  have h1 : (1 : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord,Ordinal.card_one]
    exact Cardinal.one_lt_aleph0.trans hk.aleph0_lt
  exact ⟨_,Ordinal.ToType.mk ⟨0,show (0 : Ordinal.{u}) < 1 from zero_lt_one⟩,
    packed hk good _ _ h1 sub hg (ZFSet.mem_vonNeumann_of_subset sub (ord_mem hg))⟩

/-- The same coded order works on every limit collapse, without selecting
the underlying points a second time. -/
def OnRoot (a : Ordinal.{u}) (j : a.ToType) (D : a.ToType → a.ToType → Prop)
    (z : ZFSet.{u}) (hk : κ.IsInaccessible) (P : ZFSet.{u}) (δ : Ordinal.{u})
    (hδ : δ < κ.ord) (hP : P ∈ V κ) : Prop :=
  PackedResult D j hk hδ hP ∧
  (∃ M : World.{u}, M.level = levels ∧ M.A = P ∧ M.κ = κ ∧ Repointing M δ z) ∧
  ∀ [skolemLanguage.{u}.Structure ↥(levels P κ.ord)]
    (S : SourceExpansion skolemLanguage (levels P κ.ord) P levels)
    (B : Bank skolemLanguage (levels P κ.ord) (δ+1).ToType) (U : B.Unary P),
    Checks B S U hk hδ hP →
      (∀ l : LimitIndex κ,
        let b := (B.hull l.val.val).rank
        b < κ.ord ∧ B.hull l.val.val = levels P b ∧ z ∈ B.hull l.val.val ∧
        levels z b ⊆ B.hull l.val.val ∧
        Elementary z (levels z b) z (levels z κ.ord)) ∧
      ZFSet.iUnion (fun l : LimitIndex κ => levels z (B.hull l.val.val).rank) =
        levels z κ.ord

theorem on_root (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord)
    {a : Ordinal.{u}} (e : a.ToType ≃ ↥T) (j : a.ToType) (D : a.ToType → a.ToType → Prop)
    (trans : T.IsTransitive) (edges : ∀ i l, D i l ↔ (e i).val ∈ (e l).val)
    {δ : Ordinal.{u}} (hδ : δ < κ.ord) (hP : P ∈ V κ)
    (sub : P ⊆ δ.toZFSet) (ha : a < κ.ord)
    (eq : P = ordinalTrack D j) :
    OnRoot a j D (e j).val hk P δ hδ hP := by
  let M : World.{u} := ⟨levels,P,κ,δ,observed,hk,good,sub,hδ⟩
  refine ⟨packed hk good D j ha sub hδ hP,⟨M,rfl,rfl,rfl,repoint M e D trans edges j eq δ⟩,?_⟩
  intro witness S B U checks
  have hulls := root_union e D j hk good sub hδ B S U checks.1 trans edges eq
  exact hulls

/-- A genuine set package for a marked presentation. The syntax maps mentioned
in AtLength are the concrete maps on the indicated ordinal, not additional
existence hypotheses. This is an external specification of the sets and of
the formulas they realize in Vκ. -/
def Presented (hk : κ.IsInaccessible) (x : V κ) : Prop :=
  ∃ (T : ZFSet.{u}) (_hT : T ∈ V κ), T.IsTransitive ∧ x.val ∈ T ∧
    (∀ M : ZFSet.{u}, M.IsTransitive → x.val ∈ M → T ⊆ M) ∧
    ∃ (a : Ordinal.{u}) (ha : a < κ.ord), a = T.card.ord ∧
    ∃ (e : a.ToType ≃ ↥T) (j : a.ToType) (D : a.ToType → a.ToType → Prop),
      (e j).val = x.val ∧ (∀ k l, D k l ↔ (e k).val ∈ (e l).val) ∧
      Holds κ wfFormula ![⟨_,ord_mem ha⟩,⟨_,ordRelation_mem hk ha D⟩] ∧
      (∀ y : V κ, Holds κ rootFormula
        ![⟨_,ord_mem ha⟩,⟨_,ordRelation_mem hk ha D⟩,⟨_,position_mem ha j⟩,y] ↔ y = x) ∧
    ∃ (P : ZFSet.{u}) (δ : Ordinal.{u}) (hδ : δ < κ.ord) (hP : P ∈ V κ),
      P = ordinalTrack D j ∧ δ = tag (a*a) a ∧ P ⊆ δ.toZFSet ∧
      ordGraph (fun i => (e i).val) ∈ levels P κ.ord ∧ T ∈ levels P κ.ord ∧
      (∀ y : levels P κ.ord, @Formula.Realize language _ (structureOn P (levels P κ.ord)) _
        rootTest.{u} ![y] ↔ y.val = (e j).val) ∧
      (∀ (Arena : ZFSet.{u}) (hY : Arena ∈ V κ) (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
        (v : Fin m → ↥Arena) (w : Fin k → ↥Arena),
        Holds κ (markedFormula hk) (markedInputs hk ha hP x hY φ v w) ↔
          @BoundedFormula.Realize language _ (structureOn x.val Arena) _ _ φ v w) ∧
      OnRoot a j D (e j).val hk P δ hδ hP

/-- The ordinal presentation and the packed sequence are chosen just once.
All interpretation and term facts above concern this very bank. -/
theorem presented_all (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord) (z : V κ) : Presented hk z := by
  obtain ⟨T',hT,trans,hz,least,a,ha,width,e,j,D,hj,edges,_,_,hδ,sub,hP,_,_⟩ :=
    bounded_ordinalTrack hk z.property
  let P := ordinalTrack D j
  let δ := tag (a*a) a
  let M : World.{u} := ⟨levels,P,κ,δ,observed,hk,good,sub,hδ⟩
  have dec := ordinal_decode e D edges hk ha hT trans j hz hj
  obtain ⟨graph,member,_,unique⟩ := actual_root M e D trans edges j rfl
  have h := on_root hk good e j D trans edges hδ hP sub ha rfl
  refine ⟨T',hT,trans,hz,least,a,ha,width,e,j,D,hj,edges,dec.1,?_,P,δ,hδ,hP,rfl,rfl,sub,
    graph,member,unique,?_,h⟩
  · intro y
    exact (dec.2.2 y).trans Subtype.ext_iff.symm
  · intro Arena' hy m k φ v w
    exact (marked_satisfaction e D edges hk ha hT trans j hz hj hP rfl z hy φ v w).trans
      (and_iff_right rfl)

/-! ## Joint recognition of the marked set and its actual structural theory -/

abbrev LinkedVars := Fin 6 ⊕ Fin 4

/-- The predicate slot used by the structural theory is the track read by
the decoder. The relation and distinguished index are existentially bound. -/
def linkedFormula (hk : κ.IsInaccessible) : language.Formula LinkedVars :=
  let a' (j : Fin 4) : LinkedVars ⊕ Fin 2 := .inl (.inr j)
  let d' : LinkedVars ⊕ Fin 2 := .inr 0
  let r' : LinkedVars ⊕ Fin 2 := .inr 1
  (templateFormula hk).relabel Sum.inl ⊓
    (((trackFormula hk).relabel ![.inl (.inl 2),a' 1,a' 2,d',r']) ⊓
      rootFormula.relabel ![a' 0,d',r',a' 3]).iExs (Fin 2)

def linkedEnv (b f' P' S D' pts a' e g y : V κ) : LinkedVars → ↥(V κ) :=
  Sum.elim ![b,f',P',S,D',pts] ![a',e,g,y]

theorem linked_iff (hk : κ.IsInaccessible) (b f' P' S D' pts a' e g y : V κ) :
    Holds κ (linkedFormula hk) (linkedEnv b f' P' S D' pts a' e g y) ↔
    Holds κ (templateFormula hk) ![b,f',P',S,D',pts] ∧
      ∃ E j : V κ, Holds κ (trackFormula hk) ![P',e,g,E,j] ∧
        Holds κ rootFormula ![a',E,j,y] := by
  let := structureOn ∅ (V κ)
  have four {I : Type} (v : I → ↥(V κ)) (i j l r' : I) :
      v ∘ ![i,j,l,r'] = ![v i,v j,v l,v r'] := by
    rw [funext_iff]
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  have five {I : Type} (v : I → ↥(V κ)) (i j l r' s : I) :
      v ∘ ![i,j,l,r',s] = ![v i,v j,v l,v r',v s] := by
    rw [funext_iff]
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  simp only [Holds,linkedFormula,Formula.realize_inf,Formula.realize_relabel,
    Formula.realize_iExs,four,five]
  exact and_congr Iff.rfl ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,h⟩,fun ⟨u,v,h⟩ => ⟨![u,v],h⟩⟩

/-- In the same interpretation the original witnesses determine both outputs.
Tests of translated formulas apply when the given tuple lies in the root class. -/
def Linked (hk : κ.IsInaccessible) (z : V κ) : Prop :=
  ∃ (a' δ : Ordinal.{u}) (ha : a' < κ.ord) (hd' : δ < κ.ord)
    (D' : a'.ToType → a'.ToType → Prop) (j : a'.ToType) (P' : ZFSet.{u}) (hp : P' ∈ V κ),
    P' = ordinalTrack D' j ∧ δ = tag (a'*a') a' ∧
    ∃ (L : Selectors P' (levels P' κ.ord)), letI := L.interpret
    ∃ (S : SourceExpansion skolemLanguage (levels P' κ.ord) P' levels)
      (C : Bank skolemLanguage (levels P' κ.ord) (δ+1).ToType) (U : C.Unary P')
      (checks : Checks C S U hk hd' hp),
      let sigmaSet : V κ := ⟨_,theory_mem (level := levels) (A := P') (κ := κ) C hk hd'⟩
      Determined (level := levels) (A := P') (κ := κ) C L hk hd' hp sigmaSet ∧
      (∀ y Z : V κ, Holds κ (linkedFormula hk)
        (linkedEnv ⟨_,ord_mem ((Cardinal.isSuccLimit_ord hk.aleph0_lt.le).add_one_lt hd')⟩
          ⟨_,selectorGraph_mem L hk⟩ ⟨_,hp⟩ Z
          ⟨_,cut_mem (level := levels) (A := P') (κ := κ) C observed⟩
          ⟨_,points_mem (level := levels) (A := P') (κ := κ) C observed checks.1.1 hk⟩
          ⟨_,ord_mem ha⟩ ⟨_,edgeAddresses_mem hk ha⟩ ⟨_,rootAddresses_mem hk ha⟩ y) ↔
          y = z ∧ Z = sigmaSet) ∧
      ∀ {m' n' : ℕ} (φ : language.Formula (Fin m')) (ts : Fin m' → FinTerm δ n')
        (p : Fin n' → Index.{u}), StrictMono p → ∀ v : Fin m' → ↥(levels z.val κ.ord),
          (∀ h, (v h).val = ((ts h).realize (Sum.elim (C.point ∘ p) C.param)).val) →
          (testCode δ ⟨n',m',atRoot.{u} φ,ts⟩ ∈ sigmaSet.val ↔
            @Formula.Realize language _ (structureOn z.val (levels z.val κ.ord)) _ φ v)

theorem linked_all (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord) (z : V κ) : Linked hk z := by
  obtain ⟨T',_,trans,_,_,a',ha,_,e,j,D',hj,edges,_,dec,
    P',δ,hd',hp,track',bound,sub,_,_,_,_,root⟩ := presented_all hk good z
  obtain ⟨_,_,_,_,_,L,h⟩ := root.1
  let := L.interpret
  obtain ⟨S,C,U,_,_,_,_,checks,accept,det⟩ := h
  refine ⟨a',δ,ha,hd',D',j,P',hp,track',bound,L,S,C,U,checks,det,?_,?_⟩
  · intro y Z
    rw [linked_iff,accept]
    constructor
    · rintro ⟨ht',E,i,htrack,hroot⟩
      obtain ⟨hE,hi⟩ := (realize_track hk ha D' j hp track' E i).mp htrack
      rw [show E = ⟨_,ordRelation_mem hk ha D'⟩ from Subtype.ext hE,
        show i = ⟨_,position_mem ha j⟩ from Subtype.ext hi] at hroot
      exact ⟨(dec y).mp hroot,Subtype.ext ht'⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,⟨_,ordRelation_mem hk ha D'⟩,⟨_,position_mem ha j⟩,
        (realize_track hk ha D' j hp track' _ _).mpr ⟨rfl,rfl⟩,(dec _).mpr rfl⟩
  · let M : World.{u} := ⟨levels,P',κ,δ,observed,hk,good,sub,hd'⟩
    obtain ⟨incl,read⟩ := root_truth M e D' trans edges j track'
    rw [← hj]
    intro m' n' φ ts p hmo v hv
    exact marked_terms C U S.sep_ok S.witness incl read
      ⟨_,theory_mem (level := levels) (A := P') (κ := κ) C hk hd'⟩
      (theory_read C observed checks.1.1 S U hk hd' hp checks.2.1) φ ts p hmo v hv


end IU.CardinalFoundation.CutTemplate
