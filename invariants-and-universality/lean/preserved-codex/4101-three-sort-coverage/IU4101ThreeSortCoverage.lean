import IU4101ThreeSortOpenStep

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101SignedBasis IU4101BottomWords IU4101BottomBoard IU4101BottomRecords IU4101TwoSortStage
open IU4101TwoSortOpenStep IU4101RectangleGuard IU4101RectangleRows IU4101TwoSortPhysical
open IU4101TwoSortCoverage IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction
open IU4101LookupPoolAlignment IU4101DualSuccessorPlacement IU4101ThreeSortPhysical IU4101ThreeSortRectangle
open IU4101ThirdRecords IU4101ThirdTopPlacement IU4101ThreeSortRows IU4101ThreeSortOpenStep
open IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortCoverage
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 8000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem render3_extends_guard (P : RawPlan M) {C B z i j p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X) (w r s : N M) (table : Real M)
    {L U T l u t : N M}
    (hl : width3 P z i j w ≤ lo L) (hu : width3 P z i j w ≤ lo U) (ht : width3 P z i j w ≤ lo T)
    (old : Matches3 p z i j x (lowerOf z q) (read M q i) (read M q j) r s (width3 P z i j w) table L U T)
    (il : Initial L l) (iu : Initial U u) (it : Initial T t) :
    let y := render3 P.a z i j p x q r s table (frontier l) (frontier u) (frontier t)
    IU4102.row B w.v y ↔ IU4102.row B w.v q := by
  let y := render3 P.a z i j p x q r s table (frontier l) (frontier u) (frontier t)
  obtain ⟨yx,read,h₁,h₂,rest⟩ := render3_actual (x:=x) r s table
    (frontier_inside l) (frontier_inside u) (frontier_inside t) raw za ia ja zv si sj qX
  change M.mem y P.X at yx
  change IU4102.row B w.v y ↔ IU4102.row B w.v q
  refine rows_of_three_rectangles P basis za ia ja zv si sj qX yx w ?_ ?_ ?_ rest
  · intro a ah
    rw [lower_of_read z y a,read a]
    have aL := tll ah hl
    unfold frontier
    rw [il.2 a aL]
    exact old.base.lower_near a aL
  · intro a b ah bh
    have aU := tll ah hu
    have bL := tll bh hl
    have h := exact_request_from_test _ _ _ _ _ ((rankone_test P ia si yx a b (0 : N M).v).symm.trans (h₁ a b))
    apply h.trans
    unfold frontier
    rw [iu.2 a aU,il.2 b bL]
    exact old.base.edge a b aU bL
  · intro a b ah bh
    have aT := tll ah ht
    have bU := tll bh hu
    have h := exact_request_from_test _ _ _ _ _ ((rankone_test P ja sj yx a b (0 : N M).v).symm.trans (h₂ a b))
    apply h.trans
    unfold frontier
    rw [it.2 a aT,iu.2 b bU]
    exact old.top_edge a b aT bU

/-- Each actual requested value is eventually present. Only values absent
    from the respective finite roster are added; all added locations are
    beyond the original signed guard and the same physical carrier is used. -/
theorem cover_three (P : RawPlan M) {C B z i j p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (r s w n : N M) (table : Real M) (lookup : UniformLookup table) (sectors : r ≠ s)
    {L U T : N M} (old : Exact3 (Aligned p) z i j x q r s table L U T)
    (qw : IU4102.row B w.v q) (a b d : N M) (bv : Valid z i x b) (dv : Valid2 z i j x d) :
    ∃ l u t : N M, ∃ y, Initial L l ∧ Initial U u ∧ Initial T t ∧ M.mem y P.X ∧
      Exact3 (Aligned p) z i j x y r s table l u t ∧ IU4102.row B w.v y ∧
      n ≤ lo l ∧ n ≤ lo u ∧ n ≤ lo t ∧
      Occurs (outputAt (Aligned p) z x) l a ∧ Occurs (packedRecord z i x) u b ∧
      Occurs (packed2 z i j x) t d := by
  let W := width3 P z i j w
  obtain ⟨l₀,u₀,t₀,il,iu,it,lb,ub,tb,h⟩ := fill_rectangle3 raw lookup sectors
    (lower_of_real z q) (old.matches W) (cp W n)
  obtain ⟨l,pl,ld,_,cl⟩ := fill_one (V:=fun _ => True) h.base.lower_diff (fun _ _ => trivial) (t:=a) trivial
  obtain ⟨u,pu,ud,uv,cu⟩ := fill_one h.base.upper_diff h.base.upper_valid bv
  obtain ⟨t,pt,td,tv,ct⟩ := fill_one h.top_diff h.top_valid dv
  let y := render3 P.a z i j (Aligned p) x q r s table (frontier l) (frontier u) (frontier t)
  have yr := render3_actual (x:=x) r s table (frontier_inside l) (frontier_inside u) (frontier_inside t)
    (aligned_raw raw).1 za ia ja zv si sj qX
  have yx : M.mem y P.X := yr.1
  have wq := (render3_extends_guard P basis za ia ja zv si sj (aligned_raw raw).1 qX w r s table
    (ll (cpL W n) lb) (ll (cpL W n) ub) (ll (cpL W n) tb) h pl pu pt).mpr qw
  refine ⟨l,u,t,y,initial_trans il pl,initial_trans iu pu,initial_trans it pt,yx,?_,wq,
    ll (cpR W n) (ll lb pl.1),ll (cpR W n) (ll ub pu.1),ll (cpR W n) (ll tb pt.1),cl,cu,ct⟩
  refine ⟨⟨ld,ud,uv,?_,?_⟩,td,tv,?_⟩
  · intro a _
    rw [lower_of_read]
    exact yr.2.1 a
  · intro a b _ _
    symm
    exact exact_request_from_test _ _ _ _ _ ((rankone_test P ia si yx a b (0 : N M).v).symm.trans (yr.2.2.1 a b))
  · intro a b _ _
    symm
    exact exact_request_from_test _ _ _ _ _ ((rankone_test P ja sj yx a b (0 : N M).v).symm.trans (yr.2.2.2.1 a b))

end IU4101ThreeSortCoverage
