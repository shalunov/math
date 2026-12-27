import IU4101ThreeSortCoverage

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101FiniteBasis IU4101SignedBasis IU4101RawPayload IU4101BottomBoard IU4101InternalEnumeration
open IU4101TwoSortPhysical IU4101RectangleRows IU4101RectangleGuard IU4101TwoSortOpenStep
open IU4101TwoSortStage IU4101DualSuccessorPlacement IU4101LookupPoolAlignment
open IU4101ThreeSortPhysical IU4101ThreeSortRectangle IU4101ThreeSortRows IU4101ThreeSortOpenStep
open IU4101ResidualScript IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortScript
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 8000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

private theorem test_of_read (P : RawPlan M) {q y i k n m : M.obj}
    (qX : M.mem q P.X) (yX : M.mem y P.X)
    (e : M.mem i P.a → read M q i = read M y i) :
    RawTest q i k n m ↔ RawTest y i k n m := by
  have qg := ((P.raw q).mp qX).family
  have yg := ((P.raw y).mp yX).family
  have eq (f : M.obj) : IU4102.val q i f ↔ IU4102.val y i f := by
    constructor
    · intro v
      have ia := (IU4103.typed qg v).1
      exact ((read_old qg v).symm.trans (e ia)).symm ▸ legal_read_old yg ia
    · intro v
      have ia := (IU4103.typed yg v).1
      exact ((read_old yg v).symm.trans (e ia).symm).symm ▸ legal_read_old qg ia
  unfold RawTest
  exact exists_congr fun f => exists_congr fun b' => and_congr (eq f) Iff.rfl

theorem residual_script_preserves_row3 (P : RawPlan M) {C B z i j p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (hL : HasPaths P → Unbounded P.L) (w r s : N M) (table : Real M) (L U T : N M) :
    let n := stageBound P (HasPaths P) w
    let b := residual P (natScript P q n) (bitScript P q n)
    IU4102.row B w.v (render3 P.a z i j p x b r s table (frontier L) (frontier U) (frontier T)) ↔
      IU4102.row B w.v (render3 P.a z i j p x q r s table (frontier L) (frontier U) (frontier T)) := by
  let n := stageBound P (HasPaths P) w
  let b := residual P (natScript P q n) (bitScript P q n)
  let y := render3 P.a z i j p x b r s table (frontier L) (frontier U) (frontier T)
  let v := render3 P.a z i j p x q r s table (frontier L) (frontier U) (frontier T)
  have bX : M.mem b P.X := residual_raw P _ _
  have yy := render3_actual (x:=x) r s table (frontier_inside L) (frontier_inside U) (frontier_inside T)
    raw za ia ja zv si sj bX
  have vv := render3_actual (x:=x) r s table (frontier_inside L) (frontier_inside U) (frontier_inside T)
    raw za ia ja zv si sj qX
  have yX : M.mem y P.X := yy.1
  have vX : M.mem v P.X := vv.1
  have agree := residual_agrees P (HasPaths P) hL q n
  have zi : z ≠ i := fun e => zv z ((e.symm ▸ si z).mpr (.inr rfl))
  have ij : i ≠ j := fun e => IU4101.irref P.H j (e ▸ (sj i).mpr (.inr rfl))
  have zj : z ≠ j := fun e => zv i (e.symm ▸ (sj i).mpr (.inr rfl))
  have ez : read M y z = read M v z := by
    unfold y v render3 render
    rw [patch_read_other za zj,patch_read_other za zj,patch_read_other za zi,patch_read_other za zi,
      patch_read_same za,patch_read_same za]
  have ei : read M y i = read M v i := by
    unfold y v render3 render
    rw [patch_read_other ia ij,patch_read_other ia ij,patch_read_same ia,patch_read_same ia]
  have ej : read M y j = read M v j := by
    unfold y v render3
    rw [patch_read_same ja,patch_read_same ja]
  change IU4102.row B w.v y ↔ IU4102.row B w.v v
  rw [basis.rows,basis.rows,and_iff_right yX,and_iff_right vX,AllTests,AllTests]
  have each (a : N M) (ah : a < lo w) :
      IU4102.row P.O (lo (pred (look w a))).v y ↔ IU4102.row P.O (lo (pred (look w a))).v v := by
    let u := lo (pred (look w a))
    by_cases co : ∃ l k m t, readCoord P u.v l k m t
    · obtain ⟨l,k,m,t,co⟩ := co
      have original := bound_spec P (HasPaths P) (fun h => h) hL u q b qX bX
        (agree_mono P (HasPaths P) (stage_bounded P (HasPaths P) ah) agree)
      rw [oldRow_test P co,oldRow_test P co,and_iff_right qX,and_iff_right bX] at original
      rw [oldRow_test P co,oldRow_test P co,and_iff_right yX,and_iff_right vX]
      by_cases lz : l = z
      · subst l
        exact test_of_read P yX vX (fun _ => ez)
      · by_cases li : l = i
        · subst l
          exact test_of_read P yX vX (fun _ => ei)
        · by_cases lj : l = j
          · subst l
            exact test_of_read P yX vX (fun _ => ej)
          · exact (test_of_read P yX bX (fun a => yy.2.2.2.2 _ a lz li lj)).trans
              (original.symm.trans (test_of_read P vX qX (fun a => vv.2.2.2.2 _ a lz li lj)).symm)
    · rw [oldRow_blank P u co,oldRow_blank P u co]
      exact iff_of_true yX vX
  have tests (a : N M) (ah : a < lo w) : Test C y (look w a) ↔ Test C v (look w a) := by
    unfold Test
    apply imp_congr_right
    intro _
    rw [basis.signed_rows,basis.signed_rows,and_iff_right yX,and_iff_right vX]
    unfold signed
    rw [each a ah]
  exact ⟨fun h a ah => (tests a ah).mp (h a ah),fun h a ah => (tests a ah).mpr (h a ah)⟩

/-- Genuine physical dense step with a finite numerical residual script.
    The guard compares actual signed readout on all three changed ranks
    and on all unmodified ranks; the residual real is not a search input. -/
theorem next_three_numeric (P : RawPlan M) {C B z i j G c D O Q p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (bank : RowBank P B z G c D O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned p))
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (hL : HasPaths P → Unbounded P.L) (r s w step : N M) (table : Real M)
    (lookup : UniformLookup table) (sectors : r ≠ s)
    {L U T : N M} (old : Exact3 (Aligned p) z i j x q r s table L U T)
    (qw : IU4102.row B w.v q) :
    ∃ l u t h f a : N M,
      let y := render3 P.a z i j (Aligned p) x (residual P f a) r s table (frontier l) (frontier u) (frontier t)
      Initial L l ∧ Initial U u ∧ Initial T t ∧ M.mem y P.X ∧
      Exact3 (Aligned p) z i j x y r s table l u t ∧ IU4102.row B h.v y ∧
      (∀ b, IU4102.row B h.v b → IU4102.row B w.v b ∧ M.mem b (read M O step.v)) := by
  obtain ⟨l,u,t,h,b,il,iu,it,bX,ex,hit,cert⟩ :=
    next_three_sort_open_step P basis za ia ja zv si sj chart dense bank sections raw qX
      r s w step table lookup sectors old qw
  obtain ⟨l',u',t',pl,pu,pt,_,_,_,mat,hit'⟩ :=
    finite_three_sort_row_extension basis za ia ja zv si sj raw bX h hit r s table lookup sectors (ex.matches _)
  let n := stageBound P (HasPaths P) h
  let f := natScript P b n
  let a := bitScript P b n
  let p' := residual P f a
  let y := render3 P.a z i j (Aligned p) x p' r s table (frontier l') (frontier u') (frontier t')
  have rowY : IU4102.row B h.v y :=
    (residual_script_preserves_row3 P basis za ia ja zv si sj (aligned_raw raw).1 bX hL h r s table l' u' t').mpr hit'
  have xr := render3_actual (x:=x) r s table (frontier_inside l') (frontier_inside u') (frontier_inside t')
    (aligned_raw raw).1 za ia ja zv si sj (residual_raw P f a)
  have yX : M.mem y P.X := xr.1
  refine ⟨l',u',t',h,f,a,initial_trans il pl,initial_trans iu pu,initial_trans it pt,yX,
    ⟨⟨mat.base.lower_diff,mat.base.upper_diff,mat.base.upper_valid,?_,?_⟩,mat.top_diff,mat.top_valid,?_⟩,
    rowY,cert⟩
  · intro d _
    rw [lower_of_read]
    exact xr.2.1 d
  · intro d k _ _
    symm
    exact exact_request_from_test _ _ _ _ _ ((rankone_test P ia si yX d k (0 : N M).v).symm.trans (xr.2.2.1 d k))
  · intro d k _ _
    symm
    exact exact_request_from_test _ _ _ _ _ ((rankone_test P ja sj yX d k (0 : N M).v).symm.trans (xr.2.2.2.1 d k))

end IU4101ThreeSortScript
