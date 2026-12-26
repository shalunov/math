import IU311OrdinaryWhole

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311OrdinalReadout IU311Omit IU311BoardLaw IU311ActualSupport IU311UnaryBlocks
open IU311BooleanCells IU311OrdinaryWhole
open scoped Classical IU311FiniteSymbols Topology

namespace IU311LiteralOrdinary

universe u

noncomputable def rangeCode {a : ℕ} {T : Type u} (g : Tuple a → T) (hg : readable g) :
    range g ↪ ℕ := by
  let h : Countable (range g) := hg.1
  letI : Encodable (range g) := Encodable.ofCountable _
  exact ⟨Encodable.encode,Encodable.encode_injective⟩

noncomputable def code {a : ℕ} {T : Type u} (g : Tuple a → T) (hg : readable g) (t : Tuple a) : ℕ :=
  rangeCode g hg ⟨g t,mem_range_self t⟩

theorem code_readable {a : ℕ} {T : Type u} {g : Tuple a → T} (hg : readable g) :
    readable (code g hg) := by
  refine ⟨to_countable _,?_⟩
  intro i
  by_cases h : ∃ o : range g, rangeCode g hg o = i
  · obtain ⟨o,ho⟩ := h
    have eq : fiberRead (code g hg) i = fiberRead g o.val := by
      ext v
      constructor
      · rintro ⟨t,ht,et⟩
        exact ⟨t,ht,congrArg Subtype.val ((rangeCode g hg).injective (et.trans ho.symm))⟩
      · rintro ⟨t,ht,et⟩
        exact ⟨t,ht,(congrArg (rangeCode g hg) (Subtype.ext et)).trans ho⟩
    rw [eq]
    exact hg.2 o.val
  · have eq : fiberRead (code g hg) i = ∅ := by
      ext v
      constructor
      · rintro ⟨t,_,et⟩
        exact (h ⟨⟨g t,mem_range_self t⟩,et⟩).elim
      · exact False.elim
    rw [eq]
    exact MeasurableSet.empty

theorem code_injective_on_values {a : ℕ} {T : Type u} {g : Tuple a → T} (hg : readable g)
    {s t : Tuple a} (h : code g hg s = code g hg t) : g s = g t :=
  congrArg Subtype.val ((rangeCode g hg).injective h)

def arity : ℕ → ℕ
  | 0 => 1
  | a+1 => a+1

theorem arity_positive (a : ℕ) : 0 < arity a := by cases a <;> exact Nat.succ_pos _

def emptyTuple (T : Type*) : Fin 0 ↪ T := ⟨Fin.elim0,fun i => Fin.elim0 i⟩

theorem eq_emptyTuple {T : Type*} (s : Fin 0 ↪ T) : s = emptyTuple T :=
  Function.Embedding.ext fun i => Fin.elim0 i

def nil : Xh := ⟨∅,countable_empty⟩

noncomputable def promote {a : ℕ} (H : ListObservation a) : ListObservation (arity a) := by
  cases a with
  | zero =>
    refine ⟨fun _ => H.value (emptyTuple X),fun _ => H.lift Fin.elim0,measurable_const,?_⟩
    intro q t _
    exact H.computes (fun i => Fin.elim0 i)
  | succ a => exact H

def promoteTuple {T : Type*} {a : ℕ} (d : T) (s : Fin a ↪ T) : Fin (arity a) ↪ T := by
  cases a with
  | zero => exact ⟨fun _ => d,fun i j _ => @Subsingleton.elim (Fin 1) inferInstance i j⟩
  | succ a => exact s

theorem promote_value {a : ℕ} (H : ListObservation a) {T : Type*} (d : T) (e : T ↪ X)
    (s : Fin a ↪ T) : (promote H).value ((promoteTuple d s).trans e) = H.value (s.trans e) := by
  cases a with
  | zero => rw [eq_emptyTuple (s.trans e)]; rfl
  | succ a => rfl

theorem promote_union (a : ℕ) (s : Fin a ↪ Xh) :
    tupleUnion (promoteTuple nil s) = tupleUnion s := by
  cases a with
  | zero =>
    ext w
    constructor
    · intro hw
      obtain ⟨i,h⟩ := mem_iUnion.mp hw
      exact h.elim
    · intro hw
      obtain ⟨i,_⟩ := mem_iUnion.mp hw
      exact Fin.elim0 i
  | succ a => rfl

theorem promote_shape {a : ℕ} (s t : Fin a ↪ Xh) (h : shape s = shape t) :
    shape (promoteTuple nil s) = shape (promoteTuple nil t) := by
  cases a with
  | zero => rfl
  | succ a => exact h

theorem promote_marks {a : ℕ} (s t : Fin a ↪ Xh) (F : Finset Cantor)
    (h : ∀ r ∈ F, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val) :
    ∀ r ∈ F, ∀ i, r ∈ (promoteTuple nil s i).val ↔ r ∈ (promoteTuple nil t i).val := by
  cases a with
  | zero => intro r hr i; rfl
  | succ a => exact h

theorem decompose_promoted {a : ℕ} (H : ListObservation a) (e : Xh ↪ X) (w : Cantor)
    (t : Fin (arity a) ↪ Xh) (h : w ∈ ((promote H).value (t.trans e)).val) :
    ∃ s : Fin a ↪ Xh, w ∈ (H.value (s.trans e)).val ∧ tupleUnion s ⊆ tupleUnion t := by
  cases a with
  | zero =>
    refine ⟨emptyTuple Xh,?_,?_⟩
    · rw [eq_emptyTuple ((emptyTuple Xh).trans e)]
      exact h
    · intro r hr
      obtain ⟨i,_⟩ := mem_iUnion.mp hr
      exact Fin.elim0 i
  | succ a => exact ⟨t,h,subset_rfl⟩

variable {K : Type} {m : K → ℕ}

def listArity (m : K → ℕ) (k : K) : ℕ := arity (m k)

noncomputable def normalize (H : ∀ k, ListObservation (m k)) (k : K) :
    ListObservation (listArity m k) := promote (H k)

theorem normalized_core (H : ∀ k, ListObservation (m k)) (e : Xh ↪ X) :
    Core (normalize H) e = Core H e := by
  funext w
  ext r
  constructor
  · intro hr k s hs
    have lem : w ∈ out (normalize H) e k (promoteTuple nil s) := by
      change w ∈ ((promote (H k)).value ((promoteTuple nil s).trans e)).val
      rw [promote_value]
      exact hs
    exact promote_union (m k) s ▸ hr k (promoteTuple nil s) lem
  · intro hr k t ht
    obtain ⟨s,hs,hst⟩ := decompose_promoted (H k) e w t ht
    exact hst (hr k s hs)

theorem arity_one {a : ℕ} (h : a = 1) : arity a = 1 := by rw [h]; rfl

abbrev normCell (c : CellKey m) : CellKey (listArity m) :=
  ⟨c.1,fun i => ⟨(c.2.1 i).val,arity_one (c.2.1 i).property⟩,c.2.2⟩

def normKey (k : K ⊕ CellKey m) : K ⊕ CellKey (listArity m) :=
  Sum.map id normCell k

theorem promote_unary_value {a : ℕ} (H : ListObservation a) (h : a = 1) (x : X) :
    (promote H).value (unaryTuple (arity_one h) x) = H.value (unaryTuple h x) := by
  subst a
  rfl

theorem normSlot (H : ∀ k, ListObservation (m k)) (c : CellKey m) (x : X) (i : Fin c.1) :
    slotList (normalize H) (normCell c) x i = slotList H c x i :=
  promote_unary_value (H (c.2.1 i).val) (c.2.1 i).property x

theorem normalized_cell (H : ∀ k, ListObservation (m k)) (c : CellKey m) (x : X) :
    cellValue (normalize H) (normCell c) x = cellValue H c x := by
  apply Subtype.ext
  change Cell (fun i => (slotList (normalize H) (normCell c) x i).val) c.2.2 =
    Cell (fun i => (slotList H c x i).val) c.2.2
  exact congrArg (fun L => Cell L c.2.2)
    (funext fun i => congrArg Subtype.val (normSlot H c x i))

def adapt (k : K ⊕ CellKey m) (s : Fin (extendArity m k) ↪ Xh) :
    Fin (extendArity (listArity m) (normKey k)) ↪ Xh := by
  cases k with
  | inl i => exact promoteTuple nil s
  | inr c => exact s

theorem adapt_out (H : ∀ k, ListObservation (m k)) (e : Xh ↪ X) (k : K ⊕ CellKey m)
    (s : Fin (extendArity m k) ↪ Xh) :
    out (extendLists (normalize H)) e (normKey k) (adapt k s) = out (extendLists H) e k s := by
  cases k with
  | inl i =>
    exact congrArg Subtype.val (promote_value (H i) nil e s)
  | inr c =>
    exact congrArg Subtype.val (normalized_cell H c (e (s ⟨0,Nat.zero_lt_one⟩)))

theorem adapt_shape (k : K ⊕ CellKey m) {s t : Fin (extendArity m k) ↪ Xh}
    (h : shape s = shape t) : shape (adapt k s) = shape (adapt k t) := by
  cases k with
  | inl i => exact promote_shape s t h
  | inr c => exact h

theorem adapt_marks (k : K ⊕ CellKey m) {s t : Fin (extendArity m k) ↪ Xh}
    (F : Finset Cantor) (h : ∀ r ∈ F, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val) :
    ∀ r ∈ F, ∀ i, r ∈ (adapt k s i).val ↔ r ∈ (adapt k t i).val := by
  cases k with
  | inl i => exact promote_marks s t F h
  | inr c => exact h

theorem norm_one (k : K ⊕ CellKey m) (one : extendArity m k = 1) :
    extendArity (listArity m) (normKey k) = 1 := by
  cases k with
  | inl i => exact arity_one one
  | inr c => rfl

theorem promote_unary {a : ℕ} (h : a = 1) (s : Xh) :
    promoteTuple nil (unaryTuple h s) = unaryTuple (arity_one h) s := by
  subst a
  rfl

theorem adapt_unary (k : K ⊕ CellKey m) (one : extendArity m k = 1) (s : Xh) :
    adapt k (unaryTuple one s) = unaryTuple (norm_one k one) s := by
  cases k with
  | inl i => exact promote_unary one s
  | inr c => rfl

theorem adapt_unOut (H : ∀ k, ListObservation (m k)) (e : Xh ↪ X) (k : K ⊕ CellKey m)
    (one : extendArity m k = 1) :
    unOut (extendLists (normalize H)) e (normKey k) (norm_one k one) = unOut (extendLists H) e k one := by
  funext s
  unfold unOut
  rw [← adapt_unary k one s]
  exact adapt_out H e k _

structure PrintedLiteral {J K : Type} (n : J → ℕ) (T : J → Type u)
    (g : ∀ j, Tuple (n j) → T j) {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (e : Xh ↪ X) (M : Set Cantor) : Prop where
  cantor : Nonempty (Cantor ≃ₜ M)
  borel : ∃ L : Padded → Padded, Measurable L ∧
    ∀ q, denote (L q) = (e ⟨denote q,denote_countable q⟩).val
  shapes : ∀ (r : ℕ) (s : Fin r → Xh),
    insert ∅ (range (meetColumn (fun i => (e (s i)).val))) = shape s
  ordinals : ∀ j (s t : Fin (n j) ↪ Xh),
    shape s = shape t → g j (s.trans e) = g j (t.trans e)
  avoid : ∀ (k : K ⊕ CellKey m) (s : Fin (extendArity m k) ↪ Xh),
    Disjoint M (out (extendLists H) e k s)
  support : ∀ {w : Cantor},
    (∃ (k : K ⊕ CellKey m) (s : Fin (extendArity m k) ↪ Xh), w ∈ out (extendLists H) e k s) →
    ∃ F : Finset Cantor, (F : Set Cantor) = Core H e w ∧
      ∀ (k : K ⊕ CellKey m) (s t : Fin (extendArity m k) ↪ Xh), shape s = shape t →
        (∀ r ∈ F, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val) →
        (w ∈ out (extendLists H) e k s ↔ w ∈ out (extendLists H) e k t)
  unary : ∀ (k : K ⊕ CellKey m) (one : extendArity m k = 1),
    UnaryLaw (unOut (extendLists H) e k one) (Core H e)
  shared : ∀ (k j : K ⊕ CellKey m)
    (ok : extendArity m k = 1) (oj : extendArity m j = 1) (s t : Xh),
    unOut (extendLists H) e k ok s ∩ unOut (extendLists H) e j oj t =
      unOut (extendLists H) e k ok (meetInput s t) ∩ unOut (extendLists H) e j oj (meetInput s t)
  cells_cross : ∀ (r : ℕ) (forms : Fin r → UnaryKey m) (P Q : Finset (Fin r)),
    P ≠ Q → ∀ s t : Xh,
      Disjoint (cellValue H ⟨r,forms,P⟩ (e s)).val (cellValue H ⟨r,forms,Q⟩ (e t)).val

/-- The ordinary ZFC reading of printed §3.1.1, including literal nullary
operations and countable-range, Borel-fiber ordinal tests of arbitrary
universe. All conclusions hold on one physical injected copy. -/
theorem printed_3_1_1_ZFC {J K : Type} [Countable J] [Countable K]
    (n : J → ℕ) (T : J → Type u) (g : ∀ j, Tuple (n j) → T j)
    (hg : ∀ j, readable (g j)) (m : K → ℕ) (H : ∀ k, ListObservation (m k)) :
    ∃ (e : Xh ↪ X) (M : Set Cantor), PrintedLiteral n T g H e M := by
  obtain ⟨e,M,r⟩ := printed_3_1_1_ordinary n (fun _ => ℕ) (fun _ => 0)
    (fun j => code (g j) (hg j)) (fun j => code_readable (hg j))
    (listArity m) (fun k => arity_positive (m k)) (normalize H)
  refine ⟨e,M,⟨r.cantor,r.borel,r.shapes,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun j s t h => code_injective_on_values (hg j) (r.ordinals j s t h)
  · intro k s
    rw [← adapt_out H e k s]
    exact r.avoid (normKey k) (adapt k s)
  · rintro w ⟨k,s,occ⟩
    have eocc : w ∈ out (extendLists (normalize H)) e (normKey k) (adapt k s) := by
      rw [adapt_out H e k s]
      exact occ
    obtain ⟨F,eF,loc⟩ := r.support ⟨normKey k,adapt k s,eocc⟩
    refine ⟨F,eF.trans (congrFun (normalized_core H e) w),?_⟩
    intro j u v h hs
    simpa only [adapt_out] using loc (normKey j) (adapt j u) (adapt j v)
      (adapt_shape j h) (adapt_marks j F hs)
  · intro k one
    have h := r.unary (normKey k) (norm_one k one)
    rw [adapt_unOut H e k one,normalized_core H e] at h
    exact h
  · intro i j oi oj s t
    have h := r.shared (normKey i) (normKey j) (norm_one i oi) (norm_one j oj) s t
    rw [adapt_unOut H e i oi,adapt_unOut H e j oj] at h
    exact h
  · intro j forms P Q ne s t
    have h := r.cells_cross j (fun i => ⟨(forms i).val,arity_one (forms i).property⟩) P Q ne s t
    change Disjoint (cellValue (normalize H) (normCell ⟨j,forms,P⟩) (e s)).val
      (cellValue (normalize H) (normCell ⟨j,forms,Q⟩) (e t)).val at h
    simpa only [normalized_cell] using h

end IU311LiteralOrdinary

#print axioms IU311LiteralOrdinary.printed_3_1_1_ZFC
