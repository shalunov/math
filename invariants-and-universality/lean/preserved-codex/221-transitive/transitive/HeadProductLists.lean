import HeadPackOpen

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
variable [Infinite I]

def evaluateRows (e : Numbering A) (b : Tape → Tape) (r : I → Tape) (i j : ℕ) : Bool :=
  b (packRows (denseEquiv e) r) (Nat.pair i j)

theorem measurable_rows (e : Numbering A) {b : Tape → Tape} (hb : Measurable b) :
    Measurable (evaluateRows e b) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (Nat.pair i j)).comp (hb.comp (pack_meas (denseEquiv e)))

def internalRows (e : Numbering A) {b : Tape → Tape} (hb : IU821Internal.codedSelector M b) :
    MapM (maps A (reals Z)) (maps (naturals Z) (reals Z)) where
  fn r := splitReal (numIndex Z) (selectM hb Z (packM e r))
  coded := (splitCode (numIndex Z)).choose_spec.1.comp
    (r:=fun r => selectM hb Z (packM e r))
    ((selectM hb Z).coded.comp (r:=packM e) (pack_code e))

theorem rows_match (e : Numbering A) {b : Tape → Tape} (hb : IU821Internal.codedSelector M b)
    (r : Samples A) : arr (internalRows e hb r) = evaluateRows e b (arr r) :=
  split_spec (numIndex Z) (selectM hb Z (packM e r))

theorem conull_unpack (e : Numbering A) {E : ℕ → Set Tape} (he : openSequence M E)
    (bound : ∀ n, fairHaar (E n) ≤ (2⁻¹ : ℝ≥0∞)^n) :
    ∃ w : Cover M, Valid e .fair w ∧
      ∀ r, Good e .fair w r ↔ packRows (denseEquiv e) r ∉ ⋂ n, E n := by
  obtain ⟨w,hw⟩ := pack_opens e he
  obtain ⟨B,_,eq⟩ := he
  refine ⟨w,?_,?_⟩
  · intro n
    have hn : MeasurableSet (E n) := (eq n).symm ▸ (IU821Internal.basis_open (B n)).measurableSet
    rw [hw,← Measure.map_apply (pack_meas (denseEquiv e)) hn,pack_law]
    exact bound n
  · intro r
    simp only [Good,hw,Set.mem_preimage,Set.mem_iInter,not_forall]

/-- One actual internal graph and the same Borel evaluation on the
full product. The only correctness claim about the quotient is on
internal samples passing one common coded fair test. -/
theorem fair_product_lists (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ b : Tape → Tape, ∃ hb : IU821Internal.codedSelector M b,
      Measurable (evaluateRows e b) ∧
      (∀ r : Samples A, arr (internalRows e hb r) = evaluateRows e b (arr r)) ∧
      ∃ w : Cover M, Valid e .fair w ∧
        ∀ r : Samples A, Good e .fair w (arr r) → listsFor a f r (internalRows e hb r) := by
  obtain ⟨b,hb,E,he,bound,h⟩ := conull_tape_lists ad (compressed e) a cnt f
  obtain ⟨w,hw,v⟩ := conull_unpack e he bound
  refine ⟨b,hb,measurable_rows e hb.1,rows_match e hb,w,hw,fun r hr => ?_⟩
  have g := selector_rows (e:=compressed e) (a:=a) (f:=f) hb (x:=packM e r)
    (h (packM e r) ((v _).mp hr))
  unfold CompleteRows at g
  rw [split_pack] at g
  exact g

/-- Every listed member survives every rowwise finite change between
two points of the same good domain. No common bound on the changes
and no agreement of list order are assumed. -/
theorem fair_orbit_lists (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ b : Tape → Tape, ∃ hb : IU821Internal.codedSelector M b,
    ∃ w : Cover M, Valid e .fair w ∧
      (∀ r : Samples A, Good e .fair w (arr r) →
        ∀ z : R M, (∃ n, internalRows e hb r n = z) ↔ Quotient.mk S z = f (draw a r)) ∧
      ∀ r t : Samples A, Good e .fair w (arr r) → Good e .fair w (arr t) →
        (∀ i, {j | arr r i j ≠ arr t i j}.Finite) →
        ∀ n, ∃ m, internalRows e hb t m = internalRows e hb r n := by
  obtain ⟨b,hb,_,_,w,hw,l⟩ := fair_product_lists ad e a cnt f
  refine ⟨b,hb,w,hw,fun r hr z => (l r hr z).trans (cell_iff z),fun r t hr ht fin n => ?_⟩
  have h := (l r hr (internalRows e hb r n)).mp ⟨n,rfl⟩
  rw [finite_changes a r t fin] at h
  exact (l t ht _).mpr h

end InternalRHead
