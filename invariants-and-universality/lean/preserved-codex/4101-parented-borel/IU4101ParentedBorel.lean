import IU4101ParentedValueBank

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift IU4101NumericBorel
open IU4101EarlySemanticChain IU4101ThirdPrefixNames IU4101ThirdPrefixCircuit IU4101SemanticSuccessor
open IU4101CircuitExtension IU4101MaskEqualityCircuit IU4101ParentedSuccessorReadout IU4101ParentedValueBank IU4102.Native Classical
noncomputable section
namespace IU4101ParentedBorel
universe u
variable {M : Model.{u}} {C R : M.obj}
set_option maxHeartbeats 24000000
set_option maxRecDepth 11000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem index_none_at {Z r k : M.obj} :
    parentIndex Z r k = none ↔ ¬ ∃ n : N M, ParentCoord Z k r n.v := by
  unfold parentIndex
  split <;> simp_all

def Roots (Z r : M.obj) (q : N M) :=
  (¬ ∃ n : N M, ParentCoord Z (lo q).v r n.v) ∧
  (¬ ∃ n : N M, ParentCoord Z (hi q).v r n.v)

def Paths (Z r : M.obj) (q v : N M) :=
  ParentCoord Z (lo q).v r (lo v).v ∧ ParentCoord Z (hi q).v r (hi v).v

theorem roots_code (Z r : M.obj) : TestCode (Roots Z r) := by
  intro Γ A q dq
  refine ((IU823FO.D.exN (parent_coord_code (Z:=Z) (r:=r) dq.up.lo (Num.norm (V.last A)))).neg).and ?_
  exact (IU823FO.D.exN (parent_coord_code (Z:=Z) (r:=r) dq.up.hi (Num.norm (V.last A)))).neg

theorem paths_code (Z r : M.obj) : NumRel (Paths Z r) := by
  intro Γ A q v dq dv
  exact (parent_coord_code (Z:=Z) (r:=r) dq.lo dv.lo).and
    (parent_coord_code (Z:=Z) (r:=r) dq.hi dv.hi)

theorem parent_option_at {Z i r : M.obj} (pl : ParentPlan M.omega i Z)
    (b : ValueBank M) (D : M.obj) (q : N M) :
    parentValue b Z r D (lo q) = parentValue b Z r D (hi q) ↔
      Roots Z r q ∨ ∃ v, Paths Z r q v ∧ EqAt b D v := by
  unfold parentValue
  constructor
  · intro h
    cases kn : parentIndex Z r (lo q).v with
    | none =>
      cases lm : parentIndex Z r (hi q).v with
      | none => exact .inl ⟨index_none_at.mp kn,index_none_at.mp lm⟩
      | some m => simp [kn,lm] at h
    | some n =>
      cases lm : parentIndex Z r (hi q).v with
      | none => simp [kn,lm] at h
      | some m =>
        have eq : b.value D n = b.value D m := by simpa [kn,lm] using h
        refine .inr ⟨cp n m,?_⟩
        simpa only [Paths,EqAt,lo_cp,hi_cp] using
          And.intro (And.intro ((parentIndex_some pl).mp kn) ((parentIndex_some pl).mp lm)) eq
  · rintro (⟨hn,hm⟩|⟨v,⟨hn,hm⟩,e⟩)
    · simp only [index_none_at.mpr hn,index_none_at.mpr hm,Option.map_none]
    · simpa only [(parentIndex_some pl).mpr hn,(parentIndex_some pl).mpr hm,
        Option.map_some,Option.some.injEq,EqAt] using e

/-- The parent branch is not guessed or tested on the external real:
    the exact parent plane is coded once in the model; only the genuine
    earlier-rank equality gate is then queried on the varying source. -/
theorem addressed_equality_presented (P : RawPlan M) (basis : Refined P C R)
    {Z r i j : M.obj} (pl : ParentPlan M.omega i Z) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (b c : ValueBank M) (next : Presented R P.X (EqAt b)) (prior : Presented R P.X (EqAt c)) :
    Presented R P.X (EqAt (addressed b c Z r j)) := by
  have masks := equality_presented P basis b next ja sj
  have roots := Presented.static P basis (roots_code Z r)
  have kids := prior.exists_where (paths_code Z r)
  exact (masks.and (roots.or kids)).congr fun D _ q =>
    ((addressed_equality pl b c (lo q) (hi q)).trans
      (and_congr Iff.rfl (parent_option_at pl c D q))).symm

/-- Actual source equality of the three last rooted ranks, then the first
    physical parent without altering any source readout or replacing the
    model's omega by external natural numbers. -/
theorem first_six_equality_presented (P : RawPlan M) (basis : Refined P C R)
    {z i j r s t u Z : M.obj}
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (ra : M.mem r P.a) (sa : M.mem s P.a) (ta : M.mem t P.a) (ua : M.mem u P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (sr : IU4102.succ j r) (ss : IU4102.succ r s) (st : IU4102.succ s t) (su : IU4102.succ t u)
    (pl : ParentPlan M.omega t Z) :
    let b₃ := successor (initialTwo z i j) r
    let b₄ := successor b₃ s
    let b₅ := successor b₄ t
    Presented R P.X (EqAt b₄) ∧ Presented R P.X (EqAt b₅) ∧
      Presented R P.X (EqAt (addressed b₅ b₃ Z r u)) := by
  let b₃ := successor (initialTwo z i j) r
  let b₄ := successor b₃ s
  let b₅ := successor b₄ t
  have e₃ : Presented R P.X (EqAt b₃) := actual_third_raw_value_equality P basis za ia ja ra zv si sj sr
  have e₄ := equality_presented P basis b₃ e₃ sa ss
  have e₅ := equality_presented P basis b₄ e₄ ta st
  exact ⟨e₄,e₅,addressed_equality_presented P basis pl ua su b₅ b₃ e₅ e₃⟩

/-- A single actual fixed parent plane supplies both the original
    evaluated comparison and the original-basis Borel self-comparison
    circuit for rank 6. No separate copy or cut-specific recoding. -/
theorem actual_sixth_coded_compare {P : RawPlan M} (basis : Refined P C R)
    {C₀ L E Q W T A G K M' B F' S Y p z i j r s t u : M.obj}
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (ra : M.mem r P.a) (sa : M.mem s P.a) (ta : M.mem t P.a) (ua : M.mem u P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (sr : IU4102.succ j r) (ss : IU4102.succ r s) (st : IU4102.succ s t) (su : IU4102.succ t u) :
    let b₃ := successor (initialTwo z i j) r
    let b₄ := successor b₃ s
    let b₅ := successor b₄ t
    ∃ Z, IU4102.val T u Z ∧ Compare (addressed b₅ b₃ Z r u) B E u ∧
      Presented R P.X (EqAt (addressed b₅ b₃ Z r u)) := by
  obtain ⟨Z,e,c⟩ := actual_sixth_compare diagram scheduled tw lad ha za ia ja ra sa ta ua
    zv si sj sr ss st su
  have pl := diagram.toFixedBank.toFixedHardware.layout.plan _ _ _ e su
  exact ⟨Z,e,c,(first_six_equality_presented P basis za ia ja ra sa ta ua zv si sj sr ss st su pl).2.2⟩

end IU4101ParentedBorel
