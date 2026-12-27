import IUActualRelativeInterpretedTail

/-!
# Skolem closure at the original interpreted points

The selector structure is constructed on the decoded carrier. The point
embedding of its bank is the supplied q. A cut ordinal can be read from
the packed embedding p because the underlying sets agree pointwise.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.World

open FirstOrder FirstOrder.Language Mark IndiscernibleTerms
open scoped Ordinal
universe u

variable (W : World.{u}) {A : ZFSet.{u}} {γ d : Ordinal.{u}}
local notation "XA" => W.level A W.κ.ord

/-- Both definitions use the decoded predicate A. The marker itself
witnesses that the domain on which the selectors act is inhabited. -/
theorem decodedExpansion (hA : A ⊆ γ.toZFSet) (hγ : γ < W.κ.ord) :
    ∃ F : Selectors A XA, Nonempty (@SourceExpansion skolemLanguage XA A F.interpret W.level) := by
  have graph : LevelGraph W.level A XA := W.H.levelGraph W.inc W.good hA hγ
  have order : DefinableOrder A XA := W.H.definableOrder W.inc W.good hA hγ
  have nonempty : (W.level A W.κ.ord).Nonempty := ⟨_, (W.H.toZFSet_mem_iff A).mpr hγ⟩
  obtain ⟨F⟩ := Selectors.exists_of_order order nonempty
  exact ⟨F, F.expand W.H (Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le) rfl graph⟩

/-- The fixed names include the endpoint γ, even when γ is zero. -/
def pointName (A : ZFSet.{u}) (hγ : γ < W.κ.ord) (j : (γ+1).ToType) :
    W.level A W.κ.ord :=
  ⟨(j : Ordinal).toZFSet, (W.H.toZFSet_mem_iff A).mpr
    ((show (j : Ordinal) < γ+1 from j.toOrd.property).trans
      ((Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le).add_one_lt hγ))⟩

theorem pointName_spec (A : ZFSet.{u}) (hγ : γ < W.κ.ord) (j : (γ+1).ToType) :
    (W.pointName A hγ j).val = (j : Ordinal).toZFSet ∧
      (j : Ordinal).toZFSet ∈ W.level A W.κ.ord :=
  ⟨rfl, (W.pointName A hγ j).property⟩

theorem pointName_below (hγ : γ < W.κ.ord) {q : Index.{u} ↪ ↥XA}
    (early : EarlyPoints W.level A γ W.κ.ord q) (c : Index.{u}) (j : (γ+1).ToType) :
    (W.pointName A hγ j).val ∈ (q c).val := by
  have hj : (j : Ordinal) < Order.succ γ := by
    rw [Order.succ_eq_add_one]
    exact j.toOrd.property
  rw [← (early.ord c).toZFSet_rank_eq, (W.pointName_spec A hγ j).1]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Order.lt_succ_iff.mp hj).trans_lt (early.early c))

/-- A term may use only earlier points on its finite support. Its value
lies in the actual cut even when it is not an ordinal. The rank bound
becomes ordinal membership only for an ordinal value. -/
theorem evalAtPoint {F : Selectors A XA}
    {B : @Bank skolemLanguage XA F.interpret (γ+1).ToType}
    (G : @Generated W.level W.κ γ A skolemLanguage F.interpret B)
    {p : Index.{u} ↪ ↥W.X} {q : Index.{u} ↪ ↥XA}
    (same : ∀ c, (q c).val = (p c).val)
    (points : letI := F.interpret; B.point = q)
    (c : Index.{u}) {i : Ordinal.{u}} (cut : (p c).val = i.toZFSet)
    {a : Ordinal.{u}} (t : Terms skolemLanguage.{u} (γ+1).ToType a)
    (f : a.ToType → Index.{u}) (before : ∀ j ∈ t.varFinsetLeft, f j < c) :
    letI := F.interpret
    (B.eval f t).val ∈ W.level A i ∧ (B.eval f t).val.rank < i ∧
      ((B.eval f t).val.IsOrdinal → (B.eval f t).val ∈ (q c).val) := by
  let := F.interpret
  have eq : (q c).val = i.toZFSet := (same c).trans cut
  have mem := Bank.eval_before G.ord G.increasing W.H G.cuts t f c before
  rw [points, eq, Ordinal.rank_toZFSet] at mem
  have lt := ZFSet.rank_lt_of_mem mem
  rw [W.H.rank_eq] at lt
  refine ⟨mem, lt, fun ho => ?_⟩
  rw [eq, ← ho.toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lt

/-- Construct the expansion and bank with the supplied q. The cut used
for applications is the elementary cut furnished by early at that very
index. The evaluation statement accepts any original witness i for p c. -/
theorem generatedAtPoints (hA : A ⊆ γ.toZFSet) (hγ : γ < W.κ.ord)
    (p : Index.{u} ↪ ↥W.X) (q : Index.{u} ↪ ↥XA)
    (same : ∀ c, (q c).val = (p c).val)
    (early : EarlyPoints W.level A γ W.κ.ord q) :
    ∃ F : Selectors A XA, letI := F.interpret
    ∃ S : SourceExpansion skolemLanguage XA A W.level,
      let B := S.bank early.tail (W.pointName A hγ) (W.pointName_below hγ early)
      B.point = q ∧ (∀ c, (B.point c).val = (p c).val) ∧
      (∀ c j, (B.param j).val ∈ (q c).val) ∧
      Generated W.level B ∧ (∃ U : B.Unary A, U.symbol = S.pred) ∧
      ∀ c i, (p c).val = Ordinal.toZFSet i →
        ∀ {a : Ordinal.{u}} (t : Terms skolemLanguage.{u} (γ+1).ToType a)
          (f : a.ToType → Index.{u}), (∀ j ∈ t.varFinsetLeft, f j < c) →
          (B.eval f t).val ∈ W.level A i ∧ (B.eval f t).val.rank < i ∧
          ((B.eval f t).val.IsOrdinal → (B.eval f t).val ∈ (q c).val) := by
  obtain ⟨F, ⟨S⟩⟩ := W.decodedExpansion hA hγ
  let := F.interpret
  let names := W.pointName A hγ
  have low := W.pointName_below hγ early
  let B := S.bank early.tail names low
  have closed : B.ClosedCuts W.level A := by
    constructor
    · intro c j
      exact W.H.toZFSet_subset A (q c).val.rank
        (by rw [(early.ord c).toZFSet_rank_eq]; exact low c j)
    · intro c n k x hx
      obtain ⟨sub, elem⟩ := early.elem c
      exact FunctionGraphs.closed S.graphs sub elem k x hx
  have G : Generated W.level B :=
    ⟨fun j => (W.pointName_spec A hγ j).1, early.ord, early.increasing,
      S.tail early.tail names low, closed⟩
  refine ⟨F, S, rfl, same, low, G, ⟨S.unary early.tail names low, rfl⟩, ?_⟩
  intro c i cut a t f before
  exact W.evalAtPoint (F := F) G same rfl c cut t f before

/-- One use of the original packed sequence. A single i witnesses the
two elementary cuts, the point of the bank and the bound on term values. -/
theorem packedSkolemCuts (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    ∃ (p : Index.{u} ↪ ↥W.X) (q : Index.{u} ↪ ↥XA),
      (∀ k l, k < l → (p k).val ∈ (p l).val) ∧ TailType W.A p ∧
      (∀ c, (q c).val = (p c).val) ∧
      ∃ (early : EarlyPoints W.level A γ W.κ.ord q) (hγ : γ < W.κ.ord)
        (F : Selectors A XA), letI := F.interpret
      ∃ S : SourceExpansion skolemLanguage XA A W.level,
        let B := S.bank early.tail (W.pointName A hγ) (W.pointName_below hγ early)
        B.point = q ∧ (∀ c, (B.point c).val = (p c).val) ∧
        Generated W.level B ∧ (∃ U : B.Unary A, U.symbol = S.pred) ∧
        (∀ j : (γ+1).ToType, (B.param j).val = (j : Ordinal).toZFSet ∧
          (j : Ordinal).toZFSet ∈ XA ∧ ∀ c, (j : Ordinal).toZFSet ∈ (q c).val) ∧
        ∀ c, ∃ i < W.κ.ord, (p c).val = i.toZFSet ∧ (q c).val = i.toZFSet ∧
          (B.point c).val = i.toZFSet ∧ d < i ∧ γ < i ∧ A ∩ i.toZFSet = A ∧
          Elementary (W.A ∩ i.toZFSet) (W.level (W.A ∩ i.toZFSet) i) W.A W.X ∧
          Elementary A (W.level A i) A XA ∧
          ∀ {a : Ordinal.{u}} (t : Terms skolemLanguage.{u} (γ+1).ToType a)
            (f : a.ToType → Index.{u}), (∀ j ∈ t.varFinsetLeft, f j < c) →
            (B.eval f t).val ∈ W.level A i ∧ (B.eval f t).val.rank < i ∧
            ((B.eval f t).val.IsOrdinal → (B.eval f t).val ∈ (q c).val) := by
  obtain ⟨p, q, inc, tail, same, early, cuts⟩ := W.packedEarlyPoints E r hA hB
  have hγ : γ < W.κ.ord := by
    obtain ⟨i, hi, _, _, _, hg, _⟩ := cuts (Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩)
    exact hg.trans hi
  obtain ⟨F, S, points, values, low, G, unary, ev⟩ :=
    W.generatedAtPoints hA hγ p q same early
  let := F.interpret
  refine ⟨p, q, inc, tail, same, early, hγ, F, S, points, values, G, unary, ?_, ?_⟩
  · intro j
    refine ⟨G.names j, (W.pointName_spec A hγ j).2, fun c => ?_⟩
    rw [← G.names j]
    exact low c j
  · intro c
    obtain ⟨i, hi, hp, hq, hd, hg, cap, orig, decoded⟩ := cuts c
    rw [cap] at decoded
    exact ⟨i, hi, hp, hq, (values c).trans hp, hd, hg, cap, orig, decoded, ev c i hp⟩

end IU.CardinalFoundation.Relative.Internal.World
