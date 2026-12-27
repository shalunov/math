import IUActualSharpCertificate

/-! Geometry of Measure Extensions, §13.B.4, geo:card-l:initial.
The criterion uses a definable unbounded class of good indiscernibles for the
true relative universe and its set of finite types. All quantifiers in the
final sentence range over the actual membership structure. -/

noncomputable section
namespace IU.CardinalFoundation.Silver

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside CutTemplate
open scoped Ordinal Cardinal
universe u
variable {κ : Cardinal.{u}} {I : Type} {m n : ℕ}

theorem cut_for_root (hk : κ.IsInaccessible)
    {C : ZFSet.{u} → Prop} {P δ a T g : Cell κ} (cl : GoodClass κ C P.val)
    (hd : δ.val.IsOrdinal) (ha : a.val.IsOrdinal) (ht : T.val ∈ levels P.val κ.ord)
    (hg : g.val ∈ levels P.val κ.ord) :
    ∃ c : Ordinal.{u}, C c.toZFSet ∧ FixedAt P δ a T g c := by
  have lim := Cardinal.isSuccLimit_ord hk.aleph0_lt.le
  obtain ⟨t,lt,t'⟩ := (observed.limit_iff P.val lim _).mp ht
  obtain ⟨u,lu,u'⟩ := (observed.limit_iff P.val lim _).mp hg
  have lo := max_lt (ZFSet.mem_vonNeumann.mp δ.prop) (ZFSet.mem_vonNeumann.mp a.prop)
  obtain ⟨c,_,h,hc⟩ := cl.2.1 _ (max_lt lo (max_lt lt lu))
  obtain ⟨l,r⟩ := max_lt_iff.mp h
  obtain ⟨d,e⟩ := max_lt_iff.mp l
  obtain ⟨i,j⟩ := max_lt_iff.mp r
  have hδ := (observed.toZFSet_mem_iff P.val).mpr d
  have hₐ := (observed.toZFSet_mem_iff P.val).mpr e
  rw [hd.toZFSet_rank_eq] at hδ
  rw [ha.toZFSet_rank_eq] at hₐ
  exact ⟨c,hc,hδ,hₐ,observed.monotone _ i.le t',observed.monotone _ j.le u'⟩

theorem build_sharp (hk : κ.IsInaccessible) (p : Data κ) (x P δ a e i T g : Cell κ)
    (smallP : GoodClass κ (Points hk p) P.val)
    (smallX : GoodClass κ (Points hk p) x.val) (root : Marked x P δ a e i T g)
    (ht : T.val ∈ levels P.val κ.ord) (hg : g.val ∈ levels P.val κ.ord) :
    ∃ s : Cell κ, SharpMeaning hk x s := by
  obtain ⟨c,hc,fixed⟩ := cut_for_root hk smallP root.1 root.2.2.2.ordinal ht hg
  obtain ⟨b,R,reps⟩ := representatives_exist hk smallX hc
  have hb := class_lt smallX.1 reps.2.1
  have mem (y : ZFSet.{u}) := diagram_mem hk y (levels y c) R.val ⟨_,small hk y hb⟩
  exact ⟨⟨_,mem x.val⟩,p,c,b,R,P,δ,a,e,i,T,g,⟨_,mem P.val⟩,reps,root,fixed,
    ⟨smallP,rfl⟩,smallX,rfl⟩

theorem presented_sharp (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord)
    (x : Cell κ) : ∃ s : Cell κ, SharpMeaning hk x s := by
  obtain ⟨T,hT,tr,hx,least,a,ha,_,f,j,R,hj,edges,_,_,P,δ,hδ,hP,track,_,bound,
    graph,tmem,_,_,root⟩ := presented_all hk good x
  obtain ⟨_,_,_,_,_,F,run⟩ := root.1
  let := F.interpret
  obtain ⟨S,B,U,_,_,_,_,checks,_,det⟩ := run
  let p := fixedData F hk hδ hP ⟨_,theory_mem (level := levels) (A := P) (κ := κ) B hk hδ⟩
  have eq : Points hk p = Heights B := point_class_eq B S U checks.1 hk hδ hP F _ det
  have clP : GoodClass κ (Points hk p) P := by rw [eq]; exact real_class B S U checks.1 hk
  have clX : GoodClass κ (Points hk p) x.val := by
    rw [eq,← hj]
    exact root_class B S U hk good bound hδ hP f j R tr edges track root checks
  have closure : T = carrier x.val := ZFSet.ext fun _ =>
    ⟨fun h => least _ (Presentation.transitive _) (Presentation.root_mem _) h,
     fun h => Presentation.least tr hx h⟩
  exact build_sharp hk p x ⟨_,hP⟩ ⟨_,ord_mem hδ⟩ ⟨_,ord_mem ha⟩ ⟨_,ordRelation_mem hk ha R⟩
    ⟨_,position_mem ha j⟩ ⟨_,hT⟩ ⟨_,ordIsoGraph_mem f hk ha hT⟩ clP clX
    ⟨ZFSet.isOrdinal_toZFSet δ,bound,closure,ordinal_decoded f R edges hk ha hT tr j hx hj⟩
    tmem graph

/-- Any specified bound is below a whole fixed block of the diagram. -/
theorem bounded_sharp (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord)
    {P : ZFSet.{u}} {δ : Ordinal.{u}} (sub : P ⊆ δ.toZFSet) (hd : δ < κ.ord) :
    ∃ (p : Data κ) (c b : Ordinal.{u}) (R t : Cell κ),
      δ < c ∧ Representatives (Points hk p) c b R.val ∧
      EM κ (Points hk p) P c b R.val t.val ∧
      ∀ j ≤ δ, j.toZFSet ∈ levels P c := by
  obtain ⟨hP,_,_,_,_,_,_,F,run⟩ := CutTemplate.bounded hk good sub hd
  let := F.interpret
  obtain ⟨S,B,U,_,_,_,_,checks,_,det⟩ := run
  let p := fixedData F hk hd hP ⟨_,theory_mem (level := levels) (A := P) (κ := κ) B hk hd⟩
  have cl : GoodClass κ (Points hk p) P := by
    rw [show Points hk p = Heights B from point_class_eq B S U checks.1 hk hd hP F _ det]
    exact real_class B S U checks.1 hk
  obtain ⟨c,_,lt,hc⟩ := cl.2.1 _ hd
  obtain ⟨b,R,reps⟩ := representatives_exist hk cl hc
  have hb := class_lt cl.1 reps.2.1
  exact ⟨p,c,b,R,⟨_,diagram_mem hk P (levels P c) R.val ⟨_,small hk P hb⟩⟩,lt,reps,⟨cl,rfl⟩,
    fun _ hj => (observed.toZFSet_mem_iff P).mpr (hj.trans_lt lt)⟩

/-- The target language has one binary relation and no other nonlogical symbols. -/
abbrev membership : Language.{0,0} := ⟨fun _ => Empty,fun j => PLift (j = 2)⟩

@[instance_reducible]
def memberStructure (Z : ZFSet.{u}) : membership.Structure ↥Z where
  funMap := fun {_} f => nomatch f
  RelMap := fun {n} r v =>
    let w : Fin 2 → ↥Z := (show n = 2 from r.down) ▸ v
    (w 0).val ∈ (w 1).val

def pureTerm (t : language.Term I) : membership.Term I :=
  .var (Relative.Internal.Interpretation.slot t)

def eraseAux : ∀ {k : ℕ}, language.BoundedFormula I k → membership.BoundedFormula I k
  | _, .falsum => .falsum
  | _, .equal s t => .equal (pureTerm s) (pureTerm t)
  | _, .rel Rel.mem ts => .rel ⟨rfl⟩ (fun i => pureTerm (ts i))
  | _, .rel Rel.pred _ => .falsum
  | _, .imp φ ψ => .imp (eraseAux φ) (eraseAux ψ)
  | _, .all φ => .all (eraseAux φ)

theorem eraseAux_iff (Z : ZFSet.{u}) (φ : language.BoundedFormula I n)
    (v : I → ↥Z) (w : Fin n → ↥Z) :
    @BoundedFormula.Realize membership _ (memberStructure Z) _ _ (eraseAux φ) v w ↔
    @BoundedFormula.Realize language _ (structureOn ∅ Z) _ _ φ v w := by
  let := memberStructure Z
  let := structureOn ∅ Z
  have term {k : ℕ} (s : language.Term (I ⊕ Fin k)) (f : I ⊕ Fin k → ↥Z) :
      (pureTerm s).realize f = s.realize f := by
    cases s with
    | var => rfl
    | func i => exact Empty.elim i
  induction φ with
  | falsum => rfl
  | equal s t =>
    change ((pureTerm s).realize (Sum.elim v w) = (pureTerm t).realize (Sum.elim v w)) ↔ _
    rw [term,term];rfl
  | rel R t =>
    cases R with
    | mem =>
      change ((pureTerm (t 0)).realize (Sum.elim v w)).val ∈
        ((pureTerm (t 1)).realize (Sum.elim v w)).val ↔ _
      rw [term,term];rfl
    | pred =>
      change False ↔ ((t 0).realize (Sum.elim v w)).val ∈ (∅ : ZFSet)
      exact ⟨False.elim, ZFSet.notMem_empty _⟩
  | imp _ _ l r => exact imp_congr (l w) (r w)
  | all _ ih =>
    rw [eraseAux,BoundedFormula.realize_all,BoundedFormula.realize_all]
    exact forall_congr' fun _ => ih _

def sharpFormula (hk : κ.IsInaccessible) : membership.Formula (Fin 2) :=
  eraseAux (sharpTest hk)

theorem sharpFormula_iff (hk : κ.IsInaccessible) (x s : Cell κ) :
    @Formula.Realize membership _ (memberStructure (V κ)) _ (sharpFormula hk) ![x,s] ↔
      SharpMeaning hk x s :=
  (eraseAux_iff _ (sharpTest hk) ![x,s] default).trans (sharp_iff hk x s)

/-- A sentence with no predicate or set parameters. -/
def everySetHasASharp (hk : κ.IsInaccessible) : membership.Sentence :=
  let place : Fin 2 → (Empty ⊕ Fin 1) ⊕ Fin 1 := ![.inl (.inr 0),.inr 0]
  (((sharpFormula hk).relabel place).iExs (Fin 1)).iAlls (Fin 1)

theorem sentence_iff (hk : κ.IsInaccessible) :
    @Sentence.Realize membership (V κ) (memberStructure (V κ)) (everySetHasASharp hk) ↔
      ∀ x : Cell κ, ∃ s : Cell κ, SharpMeaning hk x s := by
  let := memberStructure (V κ)
  let r : Fin 2 → (Empty ⊕ Fin 1) ⊕ Fin 1 := ![.inl (.inr 0),.inr 0]
  have eq (x s : Values κ (Fin 1)) :
      Sum.elim (Sum.elim (default : Values κ Empty) x) s ∘ r = ![x 0,s 0] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rw [Fin.eq_zero j];rfl
  simp only [Sentence.Realize,everySetHasASharp,Formula.realize_iAlls,Formula.realize_iExs,
    Formula.realize_relabel]
  change (∀ x : Values κ (Fin 1), ∃ s : Values κ (Fin 1), (sharpFormula hk).Realize
    (Sum.elim (Sum.elim (default : Values κ Empty) x) s ∘ r)) ↔ _
  simp only [eq,sharpFormula_iff]
  constructor
  · intro h x
    obtain ⟨s,hs⟩ := h ![x]
    exact ⟨s 0,hs⟩
  · intro h v
    obtain ⟨s,hs⟩ := h (v 0)
    exact ⟨![s],hs⟩


/- Consequences for every passing candidate. No generating bank occurs here. -/

theorem segments {C : ZFSet.{u} → Prop} {P : ZFSet.{u}} (hk : κ.IsInaccessible)
    (cl : GoodClass κ C P) (δ l : Ordinal.{u}) (hδ : δ < κ.ord) (hl : l < κ.ord) :
    ∃ (f : l.ToType → Ordinal.{u}) (G : Cell κ), StrictMono f ∧
      G.val = ordGraph (fun i => (f i).toZFSet) ∧
      ∀ i, δ < f i ∧ C (f i).toZFSet ∧
        Elementary P (levels P (f i)) P (levels P κ.ord) := by
  let J := {b : Ordinal.{u} // δ < b ∧ C b.toZFSet}
  have size : #l.ToType < κ := by rw [Cardinal.mk_toType];exact Cardinal.lt_ord.mp hl
  have larger (i : l.ToType) (f : (j : l.ToType) → j < i → J) :
      ∃ k : J, ∀ j, ∀ h : j < i, f j h < k := by
    let g (j : Set.Iio i) := (f j.val j.prop).val
    have hsize : #(Set.Iio i) < κ :=
      (Cardinal.mk_le_of_injective (Subtype.val_injective (p := (· < i)))).trans_lt size
    have lt : (⨆ j, g j) < κ.ord :=
      Ordinal.iSup_lt_of_lt_cof (hsize.trans_le hk.le_cof_ord) fun j =>
        class_lt cl.1 (f j.val j.prop).prop.2
    obtain ⟨k,_,h,c⟩ := cl.2.1 _ (max_lt hδ lt)
    obtain ⟨dk,m⟩ := max_lt_iff.mp h
    exact ⟨⟨_,dk,c⟩,fun j hj => (Ordinal.le_iSup g ⟨j,hj⟩).trans_lt m⟩
  let step (i : l.ToType) (f : (j : l.ToType) → j < i → J) := (larger i f).choose
  let f : l.ToType → J := wellFounded_lt.fix step
  have inc : StrictMono f := by
    intro i j h
    conv_rhs => unfold f;rw [WellFounded.fix_eq]
    exact (larger j (fun k _ => f k)).choose_spec i h
  let z (j) := (f j).val.toZFSet
  have sm : ordGraph z ∈ V κ := graph_mem hk size
    (fun i => position_mem hl i) (fun i => (cl.1 _ (f i).prop.2).1)
  exact ⟨fun i => (f i).val,⟨_,sm⟩,fun _ _ h => inc h,rfl,
    fun i => ⟨(f i).prop.1,(f i).prop.2,(cl.2.2 _ (f i).prop.2).1⟩⟩

theorem all_cuts {C : ZFSet.{u} → Prop} {P : ZFSet.{u}} (hk : κ.IsInaccessible)
    (cl : GoodClass κ C P) (x : ZFSet.{u}) :
    x ∈ levels P κ.ord ↔ ∃ b : Ordinal.{u}, C b.toZFSet ∧ x ∈ levels P b := by
  constructor
  · intro hx
    obtain ⟨a,lt,h⟩ :=
      (observed.limit_iff P (Cardinal.isSuccLimit_ord hk.aleph0_lt.le) _).mp hx
    obtain ⟨b,_,lt',q⟩ := cl.2.1 _ lt
    exact ⟨b,q,observed.monotone _ lt'.le h⟩
  · rintro ⟨b,hb,h⟩
    exact observed.monotone _ (class_lt cl.1 hb).le h

theorem closed_term {C : ZFSet.{u} → Prop} {P : ZFSet.{u}} (cl : GoodClass κ C P)
    {c : Ordinal.{u}} (hc : C c.toZFSet)
    {L : Language.{u,u}} [L.Structure ↥(levels P κ.ord)]
    (G : FunctionGraphs L (levels P κ.ord) P)
    (t : L.Term I) (v : I → ↥(levels P κ.ord)) (early : ∀ j, (v j).val ∈ levels P c) :
    (t.realize v).val ∈ levels P c := by
  induction t with
  | var j => exact early j
  | func k _ ih =>
    have el := (cl.2.2 _ hc).1
    exact FunctionGraphs.closed G el.choose el.choose_spec k _ ih

theorem unbounded_term {C : ZFSet.{u} → Prop} {P : ZFSet.{u}} (cl : GoodClass κ C P)
    {c : Ordinal.{u}} (hc : C c.toZFSet)
    {L : Language.{u,u}} [L.Structure ↥(levels P κ.ord)]
    (G : FunctionGraphs L (levels P κ.ord) P)
    (t : L.Term I) (v : I → ↥(levels P κ.ord)) (early : ∀ j, (v j).val ∈ levels P c)
    (ord : (t.realize v).val.IsOrdinal) : (t.realize v).val ∈ c.toZFSet := by
  have lt := ZFSet.rank_lt_of_mem (closed_term cl hc G t v early)
  rw [observed.rank_eq] at lt
  simpa only [ord.toZFSet_rank_eq] using Ordinal.toZFSet_mem_toZFSet_iff.mpr lt

theorem remarkable_term {C : ZFSet.{u} → Prop} {P : ZFSet.{u}} (cl : GoodClass κ C P)
    {c : Ordinal.{u}} (hc : C c.toZFSet)
    {L : Language.{u,u}} [L.Structure ↥(levels P κ.ord)]
    (G : FunctionGraphs L (levels P κ.ord) P)
    (t : L.Term (Fin n)) (v w : Fin n → ↥(levels P κ.ord))
    (aligned : Align C (levels P c) (Subtype.val ∘ v) (Subtype.val ∘ w))
    (low : (t.realize v).val ∈ c.toZFSet) : t.realize v = t.realize w := by
  have hc' : (t.realize v).val ∈ levels P c := by
    obtain ⟨b,lt,eq⟩ := Ordinal.mem_toZFSet_iff.mp low
    rw [← eq]
    exact (observed.toZFSet_mem_iff P).mpr lt
  obtain ⟨φ,r⟩ := FunctionGraphs.graph G t (J := Fin (n+1)) Fin.succ 0
  let u (f : Fin n → ↥(levels P κ.ord)) := Fin.cons (α := fun _ => ↥(levels P κ.ord)) (t.realize v) f
  have ok : Align C (levels P c) (Subtype.val ∘ u v) (Subtype.val ∘ u w) := by
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact .inl ⟨hc',rfl⟩
      | succ j => simpa only [u,Function.comp_apply,Fin.cons_succ] using aligned.1 j
    · intro i j hi hj
      cases i using Fin.cases with
      | zero => exact (hi hc').elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (hj hc').elim
        | succ j =>
          simp only [u,Function.comp_apply,Fin.cons_succ] at hi hj ⊢
          exact aligned.2 i j hi hj
  have h := (cl.2.2 c hc).2 φ (u v) (u w) ok
  rw [r,r] at h
  have cut (f) : u f ∘ Fin.succ = f := by funext i; simp [u]
  rw [cut,cut] at h
  exact h.mp rfl

/-- Extract an actual ω₁ sequence from a passing class above any prescribed
bound. There is no assumption about the generators used to name the class. -/
theorem early_in_class {C : ZFSet.{u} → Prop} {P : ZFSet.{u}} (hk : κ.IsInaccessible)
    (cl : GoodClass κ C P) {δ : Ordinal.{u}} (hd : δ < κ.ord) :
    ∃ q : Index.{u} ↪ ↥(levels P κ.ord), EarlyPoints levels P δ κ.ord q ∧
      ∀ i, C (q i).val := by
  have ho : (ω₁ : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord,Ordinal.card_omega,← Cardinal.succ_aleph0]
    exact hk.isSuccLimit.succ_lt hk.aleph0_lt
  obtain ⟨f,_,inc,_,pts⟩ := segments hk cl δ ω₁ hd ho
  let q : Index.{u} ↪ ↥(levels P κ.ord) :=
    ⟨fun i => ⟨(f i).toZFSet,(observed.toZFSet_mem_iff P).mpr (class_lt cl.1 (pts i).2.1)⟩,
      fun _ _ e => inc.injective (Ordinal.toZFSet_injective (congrArg Subtype.val e))⟩
  have eq (j) : (q j).val.rank = f j := Ordinal.rank_toZFSet _
  have point (j) : C (q j).val := (pts j).2.1
  refine ⟨q,⟨fun _ _ e => Ordinal.toZFSet_mem_toZFSet_iff.mpr (inc e),?_,
    fun _ => ZFSet.isOrdinal_toZFSet _,fun i => by rw [eq];exact (pts i).1,
    fun i => by rw [eq];exact (pts i).2.2⟩,point⟩
  intro i l g h hg hh cg ch m φ v w match'
  have out (k) (e : i ≤ k) : (q k).val ∉ levels P (f i) :=
    fun t => (inc.monotone e).not_gt ((observed.toZFSet_mem_iff P).mp t)
  have move (j) (hj : (v j).val ∉ levels P (f i)) :
      ∃ k, v j = q (g k) ∧ w j = q (h k) :=
    (match' j).resolve_left fun z => hj (observed.toZFSet_subset P (f i) z.2)
  apply (cl.2.2 _ (pts i).2.1).2 φ v w
  constructor
  · intro j
    rcases match' j with ⟨e,m⟩|⟨k,u,z⟩
    · exact Or.inl ⟨observed.toZFSet_subset P (f i) m,congrArg Subtype.val e.symm⟩
    · simp only [Function.comp_apply,u,z]
      exact Or.inr ⟨out _ (cg k),out _ (ch k),point _,point _⟩
  · intro j k hj hk'
    obtain ⟨r,u,z⟩ := move j hj
    obtain ⟨s,p,t⟩ := move k hk'
    simp only [Function.comp_apply,u,z,p,t]
    change (f (g r)).toZFSet ∈ (f (g s)).toZFSet ↔ (f (h r)).toZFSet ∈ (f (h s)).toZFSet
    rw [Ordinal.toZFSet_mem_toZFSet_iff,Ordinal.toZFSet_mem_toZFSet_iff,
      inc.lt_iff_lt,inc.lt_iff_lt,hg.lt_iff_lt,hh.lt_iff_lt]

/-- Reconstruct a checked term blueprint from the accepted class itself.
The underlying set of ordinals is fixed up to and including δ. -/
def BankFor (hk : κ.IsInaccessible) (C : ZFSet.{u} → Prop) (P : Cell κ)
    (c : Ordinal.{u}) {δ : Ordinal.{u}} (hd : δ < κ.ord) : Prop :=
  ∃ F : Selectors P.val (levels P.val κ.ord), letI := F.interpret
    ∃ (S : SourceExpansion skolemLanguage (levels P.val κ.ord) P.val levels)
      (B : Bank skolemLanguage (levels P.val κ.ord) (δ+1).ToType) (U : B.Unary P.val),
      (∀ j, C (B.point j).val ∧ c < (B.point j).val.rank) ∧ Generated levels B ∧ Checks B S U hk hd P.prop ∧
        Determined (level := levels) (A := P.val) (κ := κ) B F hk hd P.prop
          ⟨_,theory_mem (level := levels) (A := P.val) (κ := κ) B hk hd⟩

theorem class_bank (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord)
    {C : ZFSet.{u} → Prop} (P : Cell κ) (cl : GoodClass κ C P.val)
    {δ : Ordinal.{u}} (hd : δ < κ.ord) (bound : P.val ⊆ δ.toZFSet) :
    ∀ c : Ordinal.{u}, δ < c → c < κ.ord → BankFor hk C P c hd := by
  intro c lt hc
  obtain ⟨q,h,pts⟩ := early_in_class hk cl hc
  have early : EarlyPoints levels P.val δ κ.ord q :=
    ⟨h.increasing,h.tail,h.ord,fun j => lt.trans (h.early j),h.elem⟩
  let M : Internal.World.{u} := ⟨levels,P.val,κ,δ,observed,hk,good,bound,hd⟩
  obtain ⟨F,S,points,_,_,gen,⟨U,_⟩,_⟩ := M.generatedAtPoints bound hd q q (fun _ => rfl) early
  let := F.interpret
  have elem := early.elem omegaIndex
  rw [← points] at elem
  have checks := verified _ observed gen elem S U hk hd P.prop bound
  exact ⟨F,S,_,U,fun j => ⟨pts j,h.early j⟩,gen,checks,
    determine _ S U F hk hd P.prop observed checks⟩

/-- Read every finite first-order query on the class, including repeated or
permuted slots, from the actual set of codes. -/
def Complete (κ : Cardinal.{u}) (C : ZFSet.{u} → Prop) (x s : ZFSet.{u})
    (c b : Ordinal.{u}) (R : ZFSet.{u}) : Prop :=
  ∀ (m n : ℕ) (f : Fin m → Ordinal.{u}), StrictMono f →
    (∀ i, c ≤ f i) → (∀ i, C (f i).toZFSet) →
    ∀ w : Fin n → ↥(levels x κ.ord),
      (∀ j, (w j).val ∈ levels x c ∨ ∃ i, (w j).val = (f i).toZFSet) →
      ∃ v : Fin n → ↥(levels x b), Fits (levels x c) R v ∧
        Align C (levels x c) (Subtype.val ∘ v) (Subtype.val ∘ w) ∧
        ∀ φ : language.Formula (Fin n),
          (Code φ v ∈ s ↔
            @Formula.Realize language _ (structureOn x (levels x κ.ord)) _ φ w) ∧
          (Code φ.not v ∈ s ↔ Code φ v ∉ s)

theorem em_complete {C : ZFSet.{u} → Prop} {P R s : ZFSet.{u}} {c b : Ordinal.{u}}
    (rep : Representatives C c b R) (h : EM κ C P c b R s) : Complete κ C P s c b R := by
  intro m n f inc above pts w slots
  obtain ⟨v,hv,al,r⟩ := diagram_complete h.1 rep f inc above pts w slots
  refine ⟨v,hv,al,?_⟩
  rw [h.2]
  exact fun φ => ⟨r φ,diagram_neg _ _ _ _ φ v hv⟩

/-- Soundness does not assume that the submitted data are those used by
the construction. A passing class recovers a checked term bank above the
fixed block. Its term checks include all internal lengths. -/
theorem candidate_iff (hk : κ.IsInaccessible)
    (good : ∀ Q ⊆ κ.ord.toZFSet, Good levels Q κ.ord) (x s : Cell κ) :
    @Formula.Realize membership _ (memberStructure (V κ)) _ (sharpFormula hk) ![x,s] ↔
    ∃ (p : Data κ) (c b : Ordinal.{u}) (R P δ a e i T g t : Cell κ),
      let C := Points hk p
      Representatives C c b R.val ∧ Marked x P δ a e i T g ∧ FixedAt P δ a T g c ∧
      EM κ C P.val c b R.val t.val ∧ EM κ C x.val c b R.val s.val ∧
      (∀ j ≤ δ.val.rank, j.toZFSet ∈ levels P.val c) ∧
      (∀ y ∈ carrier x.val, y ∈ levels P.val c) ∧
      Complete κ C x.val s.val c b R.val ∧ Complete κ C P.val t.val c b R.val ∧
      BankFor hk C P c (ZFSet.mem_vonNeumann.mp δ.prop) := by
  rw [sharpFormula_iff]
  constructor
  · rintro ⟨p,c,b,R,P,δ,a,e,i,T,g,t,r,m,d,h,k⟩
    have lt : δ.val.rank < c := by
      have le := ZFSet.rank_lt_of_mem d.1
      rwa [observed.rank_eq] at le
    have bd : P.val ⊆ δ.val.rank.toZFSet := by rw [m.1.toZFSet_rank_eq];exact m.2.1
    refine ⟨p,c,b,R,P,δ,a,e,i,T,g,t,r,m,d,h,k,
      fun _ j => (observed.toZFSet_mem_iff _).mpr (j.trans_lt lt),?_,
      em_complete r k,em_complete r h,
      class_bank hk good P h.1 _ bd c lt (class_lt h.1.1 r.1)⟩
    rw [← m.2.2.1]
    exact fun _ hy => (observed.transitive _ _).mem_trans hy d.2.2.1
  · rintro ⟨p,c,b,R,P,δ,a,e,i,T,g,t,r,m,d,h,k,_⟩
    exact ⟨p,c,b,R,P,δ,a,e,i,T,g,t,r,m,d,h,k⟩

/-- The smaller concrete upper cardinal. The only hypotheses are
inaccessibility and the printed good sequences for all ordinal predicates. -/
theorem geo_card_l_initial (hk : κ.IsInaccessible)
    (good : ∀ B ⊆ κ.ord.toZFSet, Good levels B κ.ord) :
    @Sentence.Realize membership (V κ) (memberStructure (V κ)) (everySetHasASharp hk) :=
  (sentence_iff hk).mpr (presented_sharp hk good)

end IU.CardinalFoundation.Silver
