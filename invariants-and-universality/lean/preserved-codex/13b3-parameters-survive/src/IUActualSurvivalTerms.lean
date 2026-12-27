import IUActualSurvivalPoints

/-!
# Signed diagrams and actual term models from an arbitrary passing class

All formulas use the original membership and unary predicate structure.
An application of a parameter-free functional formula has its output in
slot zero. The fixed inputs may contain every earlier ordinal. Moving slots
can be repeated, interleaved with fixed ones, and supplied in any order.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark CutTemplate
open Silver (Align Code Representatives DiagramSet Fits diagram_read diagram_neg)
universe u v

variable {θ c b : Ordinal.{u}} {A R : ZFSet.{u}} {C : ZFSet.{u} → Prop} {n m : ℕ}

/-- A graph in the original language, with unique output on every tuple. -/
def Graph (A : ZFSet.{u}) (θ : Ordinal.{u}) (φ : language.Formula (Fin (n+1)))
    (f : (Fin n → ↥(levels A θ)) → ↥(levels A θ)) : Prop :=
  ∀ v y, @Formula.Realize language _ (structureOn A (levels A θ)) _ φ (Fin.cons y v) ↔ y = f v

theorem graph_of_term {L : Language.{u,u}} [L.Structure ↥(levels A θ)]
    (G : FunctionGraphs L (levels A θ) A) (t : L.Term (Fin n)) :
    ∃ φ, Graph A θ φ (fun v => t.realize v) := by
  obtain ⟨φ,g⟩ := G.graph t (J := Fin (n+1)) Fin.succ 0
  refine ⟨φ,fun v y => ?_⟩
  have e : Fin.cons (α := fun _ => ↥(levels A θ)) y v ∘ Fin.succ = v := by
    funext j
    simp
  simpa only [Fin.cons_zero,e] using g (Fin.cons y v)

variable {φ : language.Formula (Fin (n+1))}
  {f : (Fin n → ↥(levels A θ)) → ↥(levels A θ)}

theorem Points.closed_graph (cl : Points θ A C) (hc : C c.toZFSet)
    (g : Graph A θ φ f) (w : Fin n → ↥(levels A θ))
    (before : ∀ i, (w i).val ∈ levels A c) : (f w).val ∈ levels A c := by
  obtain ⟨y,hy,r⟩ := Schemas.witness (cl.2.2 _ hc).1 φ w before
    ⟨_,(g w _).mpr rfl⟩
  exact (g _ _).mp r ▸ hy

theorem Points.ordinal_graph (cl : Points θ A C) (hc : C c.toZFSet)
    (g : Graph A θ φ f) (w : Fin n → ↥(levels A θ))
    (before : ∀ i, (w i).val ∈ levels A c) (ho : (f w).val.IsOrdinal) :
    (f w).val.rank < c ∧ (f w).val ∈ c.toZFSet := by
  have h := ZFSet.rank_lt_of_mem (cl.closed_graph hc g w before)
  rw [observed.rank_eq] at h
  refine ⟨h,?_⟩
  simpa only [ho.toZFSet_rank_eq] using Ordinal.toZFSet_mem_toZFSet_iff.mpr h

/-- Pin the previously obtained value as one additional fixed parameter. -/
theorem Points.remarkable_graph (cl : Points θ A C) (hc : C c.toZFSet)
    (g : Graph A θ φ f) (x y : Fin n → ↥(levels A θ))
    (al : Align C (levels A c) (Subtype.val ∘ x) (Subtype.val ∘ y))
    (low : (f x).val ∈ levels A c) : f x = f y := by
  let p (w : Fin n → ↥(levels A θ)) :=
    Fin.cons (α := fun _ => ↥(levels A θ)) (f x) w
  have a : Align C (levels A c) (Subtype.val ∘ p x) (Subtype.val ∘ p y) := by
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact .inl ⟨low,rfl⟩
      | succ i => simpa only [p,Function.comp_apply,Fin.cons_succ] using al.1 i
    · intro i j hi hj
      cases i using Fin.cases with
      | zero => exact (hi low).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (hj low).elim
        | succ j =>
          simp only [p,Function.comp_apply,Fin.cons_succ] at hi hj ⊢
          exact al.2 i j hi hj
  exact (g y _).mp (((cl.2.2 c hc).2 φ _ _ a).mp ((g x _).mpr rfl))

theorem Points.term_laws (cl : Points θ A C) (hc : C c.toZFSet)
    {L : Language.{u,u}} [L.Structure ↥(levels A θ)]
    (G : FunctionGraphs L (levels A θ) A) (t : L.Term (Fin n)) :
    (∀ w : Fin n → ↥(levels A θ), (∀ i, (w i).val ∈ levels A c) →
      (t.realize w).val ∈ levels A c ∧
      ((t.realize w).val.IsOrdinal → (t.realize w).val.rank < c)) ∧
    ∀ x y : Fin n → ↥(levels A θ),
      Align C (levels A c) (Subtype.val ∘ x) (Subtype.val ∘ y) →
      (t.realize x).val ∈ c.toZFSet → t.realize x = t.realize y := by
  obtain ⟨_,g⟩ := graph_of_term G t
  refine ⟨fun w h => ⟨cl.closed_graph hc g w h,fun ho => (cl.ordinal_graph hc g w h ho).1⟩,?_⟩
  exact fun x y al low => cl.remarkable_graph hc g x y al (observed.toZFSet_subset A c low)

/-- Order the moving arguments by counting strictly smaller slots. The count
can have gaps when an argument is repeated, but preserves all comparisons. -/
def position (r : Fin n → Ordinal.{u}) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => r j < r i)).card

theorem position_lt (r : Fin n → Ordinal.{u}) (i j : Fin n) :
    position r i < position r j ↔ r i < r j := by
  have mono (a b : Fin n) (h : r a ≤ r b) :
      Finset.univ.filter (fun k => r k < r a) ⊆ Finset.univ.filter (fun k => r k < r b) :=
    fun _ z => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp z).2.trans_le h⟩
  refine ⟨fun l => lt_of_not_ge fun h => (Finset.card_le_card (mono j i h)).not_gt l,?_⟩
  intro h
  apply Finset.card_lt_card
  refine ⟨mono i j h.le,fun bad => ?_⟩
  exact (lt_irrefl (r i)) (Finset.mem_filter.mp
    (bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))).2

theorem Points.rep_sequence (cl : Points θ A C) (r : Representatives C c b R) :
    ∃ t : ℕ → Ordinal.{u}, t 0 = c ∧ StrictMono t ∧
      ∀ i, (t i).toZFSet ∈ R ∧ C (t i).toZFSet ∧ t i < b := by
  choose g hg using fun j : R => show ∃ k : R, j.val ∈ k.val from by
    obtain ⟨k,hk,lt⟩ := (r.2.2.2 _ j.prop).2.2.2
    exact ⟨⟨k,hk⟩,lt⟩
  let t (i : ℕ) := Nat.rec (motive := fun _ => ↥R) ⟨_,r.2.2.1⟩ (fun _ j => g j) i
  refine ⟨fun i => (t i).val.rank,Ordinal.rank_toZFSet _,
    strictMono_nat_of_lt_succ (fun i => ZFSet.rank_lt_of_mem (hg (t i))),?_⟩
  intro j
  obtain ⟨h,_,l,_⟩ := r.2.2.2 _ (t j).prop
  obtain ⟨a,_,e⟩ := cl.1 _ h
  have eq : (t j).val.rank.toZFSet = (t j).val := by rw [e,Ordinal.rank_toZFSet]
  dsimp only
  rw [← Ordinal.toZFSet_mem_toZFSet_iff,eq]
  exact ⟨(t j).prop,h,l⟩

theorem Points.diagram_transfer (cl : Points θ A C) (r : Representatives C c b R)
    (ψ : language.Formula (Fin n)) (v : Fin n → ↥(levels A b))
    (w : Fin n → ↥(levels A θ)) (hv : Fits (levels A c) R v)
    (al : Align C (levels A c) (Subtype.val ∘ v) (Subtype.val ∘ w)) :
    Code ψ v ∈ DiagramSet A (levels A c) R (levels A b) ↔
      @Formula.Realize language _ (structureOn A (levels A θ)) _ ψ w := by
  have el := (cl.2.2 b r.2.1).1
  have h := (cl.2.2 c r.1).2 ψ (inclusion el.choose ∘ v) w al
  exact (diagram_read _ _ _ _ ψ v hv).trans ((el.choose_spec ψ v).symm.trans h)

/-- A single tuple of representatives works for all formulas and both
signs, including arity zero. No enumeration of the support is supplied. -/
theorem Points.diagram_complete (cl : Points θ A C) (r : Representatives C c b R)
    (w : Fin n → ↥(levels A θ)) (slots : ∀ j, (w j).val ∈ levels A c ∨ C (w j).val) :
    ∃ v : Fin n → ↥(levels A b), Fits (levels A c) R v ∧
      Align C (levels A c) (Subtype.val ∘ v) (Subtype.val ∘ w) ∧
      ∀ ψ : language.Formula (Fin n),
        (Code ψ v ∈ DiagramSet A (levels A c) R (levels A b) ↔
          @Formula.Realize language _ (structureOn A (levels A θ)) _ ψ w) ∧
        (Code ψ.not v ∈ DiagramSet A (levels A c) R (levels A b) ↔
          Code ψ v ∉ DiagramSet A (levels A c) R (levels A b)) := by
  obtain ⟨t,h0,mono,ht⟩ := cl.rep_sequence r
  have cb : c < b := h0 ▸ (ht 0).2.2
  let l (i : Fin n) := (w i).val.rank
  let k (i : Fin n) := position l i
  have slot (i : Fin n) : ∃ z : levels A b, (z.val ∈ levels A c ∧ (w i).val = z.val) ∨
      (z.val = (t (k i)).toZFSet ∧ (w i).val ∉ levels A c ∧ C (w i).val ∧
        (l i).toZFSet = (w i).val) := by
    by_cases h : (w i).val ∈ levels A c
    · exact ⟨⟨_,observed.monotone A cb.le h⟩,.inl ⟨h,rfl⟩⟩
    have p := (slots i).resolve_left h
    obtain ⟨a,_,e⟩ := cl.1 _ p
    exact ⟨⟨_,(observed.toZFSet_mem_iff A).mpr (ht (k i)).2.2⟩,
      .inr ⟨rfl,h,p,by unfold l; rw [e,Ordinal.rank_toZFSet]⟩⟩
  choose v hv using slot
  have fits : Fits (levels A c) R v := by
    intro i
    rcases hv i with h|⟨e,_⟩
    · exact .inl h.1
    · exact .inr (e.symm ▸ (ht _).1)
  have al : Align C (levels A c) (Subtype.val ∘ v) (Subtype.val ∘ w) := by
    constructor
    · intro i
      rcases hv i with h|⟨e,lo,p,_⟩
      · exact .inl h
      right
      rw [Function.comp_apply,e,observed.toZFSet_mem_iff]
      exact ⟨not_lt_of_ge (h0 ▸ mono.monotone (Nat.zero_le (k i))),lo,(ht _).2.1,p⟩
    · intro i j hi hj
      obtain ⟨ei,_,_,li⟩ := (hv i).resolve_left (fun z => hi z.1)
      obtain ⟨ej,_,_,lj⟩ := (hv j).resolve_left (fun z => hj z.1)
      change (v i).val ∈ (v j).val ↔ (w i).val ∈ (w j).val
      rw [ei,ej,Ordinal.toZFSet_mem_toZFSet_iff,mono.lt_iff_lt,← li,← lj,
        Ordinal.toZFSet_mem_toZFSet_iff]
      exact position_lt l i j
  exact ⟨v,fits,al,fun ψ => ⟨cl.diagram_transfer r ψ v w fits al,diagram_neg _ _ _ _ ψ v fits⟩⟩

variable {I : Type v} [LinearOrder I]

/-- A mixed variable is an arbitrary earlier object or an index. -/
abbrev Letter (A : ZFSet.{u}) (c : Ordinal.{u}) (I : Type v) := ↥(levels A c) ⊕ I

/-- An order pattern refers only to the index order and the fixed objects.
It contains no map into the indiscernibles. -/
def Matches (R : ZFSet.{u}) (s : Fin n → Letter A c I) (v : Fin n → ↥(levels A b)) : Prop :=
  (∀ j, Sum.elim (fun x => (v j).val = x.val) (fun _ => (v j).val ∈ R) (s j)) ∧
  ∀ i j k l, s i = .inr k → s j = .inr l → ((v i).val ∈ (v j).val ↔ k < l)

def Reads (A : ZFSet.{u}) (c b : Ordinal.{u}) (R D : ZFSet.{u})
    (s : Fin n → Letter A c I) (ψ : language.Formula (Fin n)) : Prop :=
  ∃ v : Fin n → ↥(levels A b), Matches R s v ∧ Code ψ v ∈ D

variable (cl : Points θ A C) (rep : Representatives C c b R)
  {e : I → Ordinal.{u}} (inc : StrictMono e)
  (high : ∀ j, c ≤ e j) (pts : ∀ j, C (e j).toZFSet)

def letterValue (cl : Points θ A C) (hc : C c.toZFSet)
    {e : I → Ordinal.{u}} (pts : ∀ j, C (e j).toZFSet) : Letter A c I → ↥(levels A θ) :=
  Sum.elim (inclusion (cl.2.2 c hc).1.choose) (fun i => ⟨_,cl.mem _ (pts i)⟩)

include inc high in
theorem matches_iff (s : Fin n → Letter A c I) (v : Fin n → ↥(levels A b)) :
    Matches R s v ↔ Fits (levels A c) R v ∧
      Align C (levels A c) (Subtype.val ∘ v) (Subtype.val ∘ (letterValue cl rep.1 pts ∘ s)) := by
  have non (i : I) : (e i).toZFSet ∉ levels A c :=
    fun h => (high i).not_gt ((observed.toZFSet_mem_iff A).mp h)
  have fresh (i) (hi : (v i).val ∈ R) : (v i).val ∉ levels A c := by
    obtain ⟨p,lo,_⟩ := rep.2.2.2 _ hi
    obtain ⟨j,_,eq⟩ := cl.1 _ p
    rw [eq,observed.toZFSet_mem_iff]
    exact fun l => lo (eq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  constructor
  · rintro ⟨slots,order⟩
    constructor
    · intro j
      have z := slots j
      cases h : s j with
      | inl x =>
        rw [h] at z
        exact .inl ((show (v j).val = x.val from z).symm ▸ x.prop)
      | inr k => rw [h] at z; exact .inr z
    constructor
    · intro j
      have z := slots j
      simp only [Function.comp_apply]
      cases h : s j with
      | inl x =>
        rw [h] at z
        have eq : (v j).val = x.val := z
        exact .inl ⟨eq.symm ▸ x.prop,eq.symm⟩
      | inr k =>
        rw [h] at z
        exact .inr ⟨fresh _ z,non k,(rep.2.2.2 _ z).1,pts k⟩
    · intro i j hi hj
      have moving (k) (hk : (v k).val ∉ levels A c) : ∃ x, s k = .inr x := by
        cases h : s k with
        | inr x => exact ⟨x,rfl⟩
        | inl x =>
          have z := slots k
          rw [h] at z
          exact (hk ((show (v k).val = x.val from z).symm ▸ x.prop)).elim
      obtain ⟨k,u⟩ := moving i hi
      obtain ⟨l,w⟩ := moving j hj
      simp only [Function.comp_apply,u,w]
      exact (order i j k l u w).trans (Ordinal.toZFSet_mem_toZFSet_iff.trans inc.lt_iff_lt).symm
  · rintro ⟨fit,al⟩
    have moving (i k) (h : s i = .inr k) : (v i).val ∉ levels A c := by
      have a := al.1 i
      simp only [Function.comp_apply,h] at a
      rcases a with ⟨hv,hx⟩ | u
      · change (e k).toZFSet = (v i).val at hx
        exact (non k (hx.symm ▸ hv)).elim
      · exact u.1
    constructor
    · intro j
      have a := al.1 j
      simp only [Function.comp_apply] at a
      cases h : s j with
      | inl x =>
        rw [h] at a
        rcases a with u|t
        · exact u.2.symm
        · exact (t.2.1 x.prop).elim
      | inr k => exact (fit j).resolve_left (moving j k h)
    · intro i j k l u w
      have a := al.2 i j (moving i k u) (moving j l w)
      simp only [Function.comp_apply,u,w] at a
      exact a.trans (Ordinal.toZFSet_mem_toZFSet_iff.trans inc.lt_iff_lt)

include inc high in
theorem Points.reads_iff (s : Fin n → Letter A c I) (ψ : language.Formula (Fin n)) :
    Reads A c b R (DiagramSet A (levels A c) R (levels A b)) s ψ ↔
      @Formula.Realize language _ (structureOn A (levels A θ)) _ ψ
        (letterValue cl rep.1 pts ∘ s) := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨fit,al⟩ := (matches_iff cl rep inc high pts s v).mp hv
    exact (cl.diagram_transfer rep ψ v _ fit al).mp h
  · intro h
    have slot (j) : (letterValue cl rep.1 pts (s j)).val ∈ levels A c ∨
        C (letterValue cl rep.1 pts (s j)).val := by
      cases s j with
      | inl x => exact .inl x.prop
      | inr i => exact .inr (pts i)
    obtain ⟨v,fit,al,ok⟩ := cl.diagram_complete rep _ slot
    exact ⟨v,(matches_iff cl rep inc high pts s v).mpr ⟨fit,al⟩,(ok ψ).1.mpr h⟩

/-- Bind the outputs of two applications, which may have different
arities. The combined list of their inputs is the only free tuple. -/
def pairQuery (p : language.Formula (Fin (n+1))) (q : language.Formula (Fin (m+1)))
    (ψ : language.Formula (Fin 2)) : language.Formula (Fin (n+m)) :=
  let l : Fin (n+1) → Fin (n+m) ⊕ Fin 2 :=
    Fin.cons (.inr 0) (fun i => .inl (Fin.castAdd m i))
  let r : Fin (m+1) → Fin (n+m) ⊕ Fin 2 :=
    Fin.cons (.inr 1) (fun i => .inl (Fin.natAdd n i))
  (p.relabel l ⊓ (q.relabel r ⊓ ψ.relabel Sum.inr)).iExs (Fin 2)

theorem pairQuery_iff {q : language.Formula (Fin (m+1))}
    {t : (Fin m → ↥(levels A θ)) → ↥(levels A θ)}
    (g : Graph A θ φ f) (h : Graph A θ q t)
    (ψ : language.Formula (Fin 2)) (x : Fin n → ↥(levels A θ)) (y : Fin m → ↥(levels A θ)) :
    @Formula.Realize language _ (structureOn A (levels A θ)) _ (pairQuery φ q ψ) (Fin.append x y) ↔
    @Formula.Realize language _ (structureOn A (levels A θ)) _ ψ ![f x,t y] := by
  let l : Fin (n+1) → Fin (n+m) ⊕ Fin 2 :=
    Fin.cons (.inr 0) (fun i => .inl (Fin.castAdd m i))
  let r : Fin (m+1) → Fin (n+m) ⊕ Fin 2 :=
    Fin.cons (.inr 1) (fun i => .inl (Fin.natAdd n i))
  have el (w : Fin 2 → ↥(levels A θ)) :
      Sum.elim (Fin.append x y) w ∘ l = Fin.cons (w 0) x := by
    funext i
    cases i using Fin.cases <;> simp [l]
  have er (w : Fin 2 → ↥(levels A θ)) :
      Sum.elim (Fin.append x y) w ∘ r = Fin.cons (w 1) y := by
    funext i
    cases i using Fin.cases <;> simp [r]
  have ev (w : Fin 2 → ↥(levels A θ)) : Sum.elim (Fin.append x y) w ∘ Sum.inr = w := rfl
  let := structureOn A (levels A θ)
  unfold l at el
  unfold r at er
  rw [pairQuery,Formula.realize_iExs]
  unfold Graph at g h
  simp only [Formula.realize_inf,Formula.realize_relabel,el,er,ev,g,h]
  constructor
  · rintro ⟨w,hw,ht,ok⟩
    have eq : w = ![f x,t y] := by
      funext i
      cases i using Fin.cases with
      | zero => exact hw
      | succ i =>
        rw [Subsingleton.elim i 0]
        exact ht
    exact eq ▸ ok
  · exact fun ok => ⟨![f x,t y],rfl,rfl,ok⟩

/-- The graph is required to be functional, with no invariance, closure
or well-foundedness field. -/
structure Expression (A : ZFSet.{u}) (θ c : Ordinal.{u}) (I : Type v) where
  arity : ℕ
  slots : Fin arity → Letter A c I
  graph : language.Formula (Fin (arity+1))
  fn : (Fin arity → ↥(levels A θ)) → ↥(levels A θ)
  valid : Graph A θ graph fn

def Expression.ofTerm {L : Language.{u,u}} [L.Structure ↥(levels A θ)]
    (G : FunctionGraphs L (levels A θ) A) (t : L.Term (Fin n)) (s : Fin n → Letter A c I) :
    Expression A θ c I :=
  ⟨n,s,(graph_of_term G t).choose,fun v => t.realize v,(graph_of_term G t).choose_spec⟩

def Expression.eval (t : Expression A θ c I) (ρ : Letter A c I → ↥(levels A θ)) :=
  t.fn (ρ ∘ t.slots)

def Query (b : Ordinal.{u}) (R D : ZFSet.{u}) (t s : Expression A θ c I)
    (ψ : language.Formula (Fin 2)) : Prop :=
  Reads A c b R D (Fin.append t.slots s.slots) (pairQuery t.graph s.graph ψ)

include inc high in
theorem Points.query_iff (t s : Expression A θ c I) (ψ : language.Formula (Fin 2)) :
    Query b R (DiagramSet A (levels A c) R (levels A b)) t s ψ ↔
      @Formula.Realize language _ (structureOn A (levels A θ)) _ ψ
        ![t.eval (letterValue cl rep.1 pts),s.eval (letterValue cl rep.1 pts)] := by
  let ρ := letterValue cl rep.1 pts
  have app : ρ ∘ Fin.append t.slots s.slots = Fin.append (ρ ∘ t.slots) (ρ ∘ s.slots) := by
    funext i
    cases i using Fin.addCases <;> simp
  rw [Query,cl.reads_iff rep inc high pts,app]
  exact pairQuery_iff t.valid s.valid ψ _ _

def Expression.skolem (F : Selectors A (levels A θ))
    (t : skolemLanguage.{u}.Term (Fin n)) (s : Fin n → Letter A c I) : Expression A θ c I :=
  @Expression.ofTerm θ c A n I skolemLanguage F.interpret F.graphs t s

def membershipQuery : language.Formula (Fin 2) :=
  Relations.formula₂ Rel.mem (.var 0) (.var 1)

def equalityQuery : language.Formula (Fin 2) :=
  (Term.var 0).equal (.var 1)

include inc high in
/-- The diagram computes both relations for a family of arbitrary
finite expressions. It does so using only their joint order patterns.
In particular even the diagram-defined membership itself is well-founded. -/
theorem Points.term_model {J : Type*} (family : J → Expression A θ c I) :
    let D := DiagramSet A (levels A c) R (levels A b)
    let val := fun j => ((family j).eval (letterValue cl rep.1 pts)).val
    (∀ i j, (Query b R D (family i) (family j) membershipQuery ↔ val i ∈ val j) ∧
      (Query b R D (family i) (family j) equalityQuery ↔ val i = val j)) ∧
    WellFounded (fun i j => val i ∈ val j) ∧
    WellFounded (fun i j => Query b R D (family i) (family j) membershipQuery) := by
  let D := DiagramSet A (levels A c) R (levels A b)
  let val := fun j => ((family j).eval (letterValue cl rep.1 pts)).val
  let := structureOn A (levels A θ)
  have read (i j) :
      (Query b R D (family i) (family j) membershipQuery ↔ val i ∈ val j) ∧
      (Query b R D (family i) (family j) equalityQuery ↔ val i = val j) := by
    unfold D
    rw [cl.query_iff rep inc high pts,cl.query_iff rep inc high pts]
    constructor
    · rw [membershipQuery,Formula.realize_rel₂]
      rfl
    · rw [equalityQuery,Formula.realize_equal,Term.realize_var,Term.realize_var]
      exact Subtype.val_inj.symm
  have wf : WellFounded (fun i j => val i ∈ val j) := InvImage.wf val ZFSet.mem_wf
  exact ⟨read,wf,Subrelation.wf (fun h => (read _ _).1.mp h) wf⟩

/-- For an embedding meeting the earlier part of the class, fix its
indices below c as literal ordinal names. Only the tail moves. -/
def splitLetter (c : Ordinal.{u}) (A : ZFSet.{u}) (e : I → Ordinal.{u}) :
    Letter A c I → Letter A c {i // c ≤ e i} :=
  Sum.elim Sum.inl (fun i => if h : c ≤ e i then .inr ⟨i,h⟩ else
    .inl ⟨_,(observed.toZFSet_mem_iff A).mpr (lt_of_not_ge h)⟩)

def Expression.split (t : Expression A θ c I) (e : I → Ordinal.{u}) :
    Expression A θ c {i // c ≤ e i} :=
  ⟨t.arity,splitLetter c A e ∘ t.slots,t.graph,t.fn,t.valid⟩

omit [LinearOrder I] in
theorem split_eval (t : Expression A θ c I) :
    (t.split e).eval (letterValue cl rep.1 (fun i : {j // c ≤ e j} => pts i.val)) =
      t.eval (letterValue cl rep.1 pts) := by
  unfold Expression.eval Expression.split
  apply congrArg t.fn
  funext j
  change letterValue cl rep.1 (fun i : {j // c ≤ e j} => pts i.val)
    (splitLetter c A e (t.slots j)) = letterValue cl rep.1 pts (t.slots j)
  unfold splitLetter
  cases t.slots j with
  | inl x => rfl
  | inr i =>
    rw [Sum.elim_inr]
    split <;> rfl

include inc in
theorem Points.term_model_all {J : Type*} (family : J → Expression A θ c I) :
    let D := DiagramSet A (levels A c) R (levels A b)
    let val := fun j => ((family j).eval (letterValue cl rep.1 pts)).val
    let query := fun i j => Query b R D ((family i).split e) ((family j).split e)
    (∀ i j, (query i j membershipQuery ↔ val i ∈ val j) ∧
      (query i j equalityQuery ↔ val i = val j)) ∧
    WellFounded (fun i j => val i ∈ val j) ∧
    WellFounded (fun i j => query i j membershipQuery) := by
  let e' (i : {j // c ≤ e j}) := e i.val
  have inc' : StrictMono e' := fun _ _ h => inc h
  have spec := cl.term_model rep inc' (fun i => i.prop) (fun i => pts i.val)
    (fun i => (family i).split e)
  simpa only [split_eval cl rep pts] using spec

end IU.CardinalFoundation.Survival
