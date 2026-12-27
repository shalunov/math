import IU4101ThreeSortRows

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101SignedBasis IU4101BottomWords IU4101BottomBoard IU4101BottomRecords IU4101TwoSortStage
open IU4101TwoSortOpenStep IU4101RectangleGuard IU4101RectangleRows IU4101TwoSortPhysical
open IU4101TwoSortCoverage IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction
open IU4101LookupPoolAlignment IU4101DualSuccessorPlacement IU4101ThreeSortPhysical IU4101ThreeSortRectangle
open IU4101ThirdRecords IU4101ThirdTopPlacement IU4101ThreeSortRows IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortOpenStep
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 7800000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

structure Exact3 (p z i j x q : M.obj) (r s : N M) (table : Real M) (L U T : N M) : Prop where
  base : Exact p z i x q r table L U
  top_diff : Distinct (packed2 z i j x) T
  top_valid : ∀ a : N M, a < lo T → Valid2 z i j x (look T a)
  top_edge : ∀ a b : N M, a < lo T → b < lo U →
    bit table (edgeIndex2 z i j x s (look U b) (look T a)) = requestBit (read M q j) a b

theorem Exact3.matches {p z i j x q : M.obj} {r s L U T : N M} {table : Real M}
    (h : Exact3 p z i j x q r s table L U T) (w : N M) :
    Matches3 p z i j x (lowerOf z q) (read M q i) (read M q j) r s w table L U T :=
  ⟨h.base.matches w,h.top_diff,h.top_valid,h.top_edge⟩

theorem initial_exact_restrict {p z i x q : M.obj} {r L U l u : N M} {table : Real M}
    (a : Initial L l) (b : Initial U u) (h : Exact p z i x q r table l u) :
    Exact p z i x q r table L U := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j k jh kh ne
    rw [← a.2 j jh,← a.2 k kh]
    exact h.lower_diff j k (tll jh a.1) (tll kh a.1) ne
  · intro j k jh kh ne
    rw [← b.2 j jh,← b.2 k kh]
    exact h.upper_diff j k (tll jh b.1) (tll kh b.1) ne
  · intro j jh
    rw [← b.2 j jh]
    exact h.upper_valid j (tll jh b.1)
  · intro j jh
    rw [← a.2 j jh]
    exact h.lower_read j (tll jh a.1)
  · intro j k jh kh
    rw [← b.2 j jh,← a.2 k kh]
    exact h.edge j k (tll jh b.1) (tll kh a.1)

theorem exact3_from_render (P : RawPlan M) {p K z i j x q : M.obj} {r s w L U T : N M}
    {table : Real M} (raw : IU311Internal.Raw M p K)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (qX : M.mem q P.X)
    (h : Matches3 p z i j x (lowerOf z q) (read M q i) (read M q j) r s w table L U T) :
    let y := render3 P.a z i j p x q r s table (frontier L) (frontier U) (frontier T)
    M.mem y P.X ∧ Exact3 p z i j x y r s table L U T := by
  let y := render3 P.a z i j p x q r s table (frontier L) (frontier U) (frontier T)
  obtain ⟨yx,read,h₁,h₂,_⟩ := render3_actual (x:=x) r s table
    (frontier_inside L) (frontier_inside U) (frontier_inside T) raw za ia ja zv si sj qX
  change M.mem y P.X at yx
  refine ⟨yx,⟨⟨h.base.lower_diff,h.base.upper_diff,h.base.upper_valid,?_,?_⟩,
    h.top_diff,h.top_valid,?_⟩⟩
  · intro a _
    rw [lower_of_read]
    exact read a
  · intro a b _ _
    symm
    exact exact_request_from_test _ _ _ _ _ ((rankone_test P ia si yx a b (0 : N M).v).symm.trans (h₁ a b))
  · intro a b _ _
    symm
    exact exact_request_from_test _ _ _ _ _ ((rankone_test P ja sj yx a b (0 : N M).v).symm.trans (h₂ a b))

/-- One actual original dense test, with both old semantic edge rectangles
    surviving. The intermediate two-rank search may pick further tentative
    rows; only its restriction to the original finite frontiers is kept. The
    final realization is through the genuine joint three-rank extension. -/
theorem next_three_sort_open_step (P : RawPlan M) {C B z i j G c D O Q p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (bank : RowBank P B z G c D O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned p))
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (r s w step : N M) (table : Real M) (lookup : UniformLookup table) (sectors : r ≠ s)
    {L U T : N M} (old : Exact3 (Aligned p) z i j x q r s table L U T)
    (qw : IU4102.row B w.v q) :
    ∃ l u t h : N M, ∃ y, Initial L l ∧ Initial U u ∧ Initial T t ∧ M.mem y P.X ∧
      Exact3 (Aligned p) z i j x y r s table l u t ∧ IU4102.row B h.v y ∧
      (∀ a, IU4102.row B h.v a → IU4102.row B w.v a ∧ M.mem a (read M O step.v)) := by
  let gw := edgeWord P j (read M q j) (lo T) (lo U)
  let guard := IU4101FiniteBasis.joinWord w gw
  have guardQ : IU4102.row B guard.v q :=
    (append_edge_guard P basis ja sj qX w (lo T) (lo U)).mpr ⟨qw,fun _ _ _ _ => rfl⟩
  have upper : UpperArm table := place_first_successor_with_lookup table lookup
  have lower : LowerArm table := place_bottom_with_lookup table lookup
  obtain ⟨l,u,h,b,il,iu,bX,exactOld,hit,cert⟩ :=
    next_open_step P basis za ia zv si chart dense bank sections raw qX r guard step
      table upper lower old.base guardQ
  have g := (append_edge_guard P basis ja sj bX w (lo T) (lo U)).mp (cert b hit).1
  have ex : Exact3 (Aligned p) z i j x b r s table L U T :=
    ⟨initial_exact_restrict il iu exactOld,old.top_diff,old.top_valid,fun a d ah dh =>
      (old.top_edge a d ah dh).trans (g.2 a d ah dh).symm⟩
  obtain ⟨l',u',t',il',iu',it',_,_,_,m,hit'⟩ :=
    finite_three_sort_row_extension basis za ia ja zv si sj raw bX h hit r s table lookup sectors (ex.matches _)
  let y := render3 P.a z i j (Aligned p) x b r s table (frontier l') (frontier u') (frontier t')
  have ee := exact3_from_render P (p:=Aligned p) (aligned_raw raw).1 za ia ja zv si sj bX m
  refine ⟨l',u',t',h,y,il',iu',it',ee.1,ee.2,hit',?_⟩
  intro a ah
  have r := cert a ah
  exact ⟨((basis.join w gw a).mp r.1).1,r.2⟩

end IU4101ThreeSortOpenStep
