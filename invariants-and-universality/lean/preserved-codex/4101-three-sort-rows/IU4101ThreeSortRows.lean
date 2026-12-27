import IU4101ThreeSortRectangle

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101FiniteBasis IU4101SignedBasis IU4101BottomBoard IU4101BottomRecords
open IU4101RectangleRows IU4101TwoSortStage IU4101TwoSortPhysical IU4101LookupPoolAlignment
open IU4101ThreeSortPhysical IU4101ThreeSortRectangle IU4101DualSuccessorPlacement IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortRows
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

private theorem raw_successor_typed (P : RawPlan M) {q i j k n m : M.obj} (qX : M.mem q P.X)
    (sj : IU4102.succ i j) (e : RawTest q j k n m) : M.mem k M.omega ∧ M.mem n M.omega := by
  have raw := (P.raw q).mp qX
  obtain ⟨f,b,v,v',r⟩ := e
  have d := raw.successor j i f v sj
  exact ⟨(IU4103.typed d v').1,(IU4103.typed d v').2 n
    ((rawTestBit raw v v' sj).mp ⟨f,b,v,v',r⟩)⟩

/-- An actual successor-mask patch preserving all entries on the
    finitely requested residue preserves the exact original signed row.
    Both positive and negative tests, including malformed coordinates,
    are interpreted by the original physical basis. -/
theorem successor_patch_preserves_word (P : RawPlan M) {C R q i j F : M.obj}
    (basis : Refined P C R) (qX : M.mem q P.X) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (typed : IU4102.graph F (IU4102.el M.omega) (fun a => IU4102.sub a M.omega))
    (w : N M)
    (agree : ∀ k n : N M, k < window P j w → n < window P j w →
      requestBit (read M q j) k n = requestBit F k n) :
    IU4102.row R w.v (patch P.a j q F) ↔ IU4102.row R w.v q := by
  let y := patch P.a j q F
  have raw := (P.raw q).mp qX
  have yX : M.mem y P.X := (P.raw y).mpr (patch_successor_raw raw sj typed)
  change IU4102.row R w.v y ↔ IU4102.row R w.v q
  rw [basis.rows,basis.rows,and_iff_right yX,and_iff_right qX]
  unfold AllTests Test
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro uh
  apply imp_congr_right
  intro _
  rw [basis.signed_rows,basis.signed_rows,and_iff_right yX,and_iff_right qX]
  have old : IU4102.row P.O (lo (pred (look w u))).v y ↔ IU4102.row P.O (lo (pred (look w u))).v q := by
    let a := lo (pred (look w u))
    by_cases ha : ∃ r k n m, readCoord P a.v r k n m
    · obtain ⟨r,k,n,m,c⟩ := ha
      rw [oldRow_test P c,oldRow_test P c,and_iff_right yX,and_iff_right qX]
      by_cases e : r = j
      · subst r
        by_cases kn : M.mem k M.omega ∧ M.mem n M.omega
        · let k' : N M := ⟨k,kn.1⟩
          let n' : N M := ⟨n,kn.2⟩
          have h := demanded_lt P uh (k:=k') (n:=n') c
          change RawTest y j k'.v n'.v m ↔ RawTest q j k'.v n'.v m
          rw [rankone_test P ja sj yX,rankone_test P ja sj qX,show read M y j = F from patch_read_same ja,
            agree k' n' (IU823FO.trans (next k') h.1) h.2]
        · exact ⟨fun h => (kn (raw_successor_typed P yX sj h)).elim,
            fun h => (kn (raw_successor_typed P qX sj h)).elim⟩
      · by_cases ri : M.mem r P.a
        · exact patch_other_test ri e raw
        · have none {b : M.obj} (bX : M.mem b P.X) : ¬ RawTest b r k n m :=
            fun ⟨f,_,v,_⟩ => ri ((IU4103.typed ((P.raw b).mp bX).family v).1)
          exact iff_of_false (none yX) (none qX)
    · rw [oldRow_blank P a ha,oldRow_blank P a ha]
      exact iff_of_true yX qX
  unfold signed
  split
  · exact old
  · exact not_congr old

def width3 (P : RawPlan M) (z i j : M.obj) (w : N M) :=
  cp (radius P z i w) (window P j w)

theorem rows_of_three_rectangles (P : RawPlan M) {C R z i j q y : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (qX : M.mem q P.X) (yX : M.mem y P.X) (w : N M)
    (low : ∀ k : N M, k < width3 P z i j w →
      IU311Internal.Near M (width3 P z i j w) (read M (lowerOf z q) k.v) (read M (lowerOf z y) k.v))
    (mid : ∀ a b : N M, a < width3 P z i j w → b < width3 P z i j w →
      requestBit (read M y i) a b = requestBit (read M q i) a b)
    (top : ∀ a b : N M, a < width3 P z i j w → b < width3 P z i j w →
      requestBit (read M y j) a b = requestBit (read M q j) a b)
    (other : ∀ l, M.mem l P.a → l ≠ z → l ≠ i → l ≠ j → read M y l = read M q l) :
    IU4102.row R w.v y ↔ IU4102.row R w.v q := by
  let y₀ := patch P.a j y (read M q j)
  have raw := (P.raw q).mp qX
  have valid := raw.successor j i _ (legal_read_old raw.family ja) sj
  have y₀X : M.mem y₀ P.X := (P.raw _).mpr (patch_successor_raw ((P.raw _).mp yX) sj valid)
  have rad : radius P z i w ≤ width3 P z i j w := cpL _ _
  have topw : window P j w ≤ width3 P z i j w := cpR _ _
  have eq₁ : IU4102.row R w.v y₀ ↔ IU4102.row R w.v y :=
    successor_patch_preserves_word P basis yX ja sj valid w
      (fun a b ah bh => top a b (tll ah topw) (tll bh topw))
  have zj : z ≠ j := fun e => zv i (e.symm ▸ (sj i).mpr (.inr rfl))
  have ij : i ≠ j := fun e => IU4101.irref P.H j (e ▸ (sj i).mpr (.inr rfl))
  have zz : read M y₀ z = read M y z := patch_read_other za zj
  have ll : lowerOf z y₀ = lowerOf z y := by unfold lowerOf; rw [zz]
  have eq₂ : IU4102.row R w.v y₀ ↔ IU4102.row R w.v q := by
    refine row_of_rectangles P basis za ia zv si qX y₀X w (fun k kh a ah => ?_) (fun a b ah bh => ?_) ?_
    · rw [ll]
      exact low k (tll kh rad) a (tll ah rad)
    · rw [show read M y₀ i = read M y i from patch_read_other ia ij]
      exact mid a b (tll ah rad) (tll bh rad)
    · intro l la lz li
      by_cases lj : l = j
      · subst l
        exact patch_read_same ja
      · exact (patch_read_other la lj).trans (other l la lz li lj)
  exact eq₁.symm.trans eq₂

theorem exact_request_from_test (A : M.obj) (j k : N M) (t : Real M) (i : N M)
    (h : requestBit A j k = 1 ↔ bit t i = 1) : requestBit A j k = bit t i := by
  unfold requestBit bit at *
  by_cases a : M.mem k.v (read M A j.v) <;> by_cases b : M.mem i.v t.v
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

/-- Exact arbitrary original finite signed row realization from any
    already assigned consistent frontiers at the three physical ranks. -/
theorem finite_three_sort_row_extension {P : RawPlan M} {p K z i j x q C R : M.obj}
    (basis : Refined P C R) (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X) (w : N M) (qw : IU4102.row R w.v q)
    (r s : N M) (table : Real M) (lookup : UniformLookup table) (sectors : r ≠ s) {L U T : N M}
    (old : Matches3 (Aligned p) z i j x (lowerOf z q) (read M q i) (read M q j)
      r s (width3 P z i j w) table L U T) :
    ∃ l u t : N M, Initial L l ∧ Initial U u ∧ Initial T t ∧
      width3 P z i j w ≤ lo l ∧ width3 P z i j w ≤ lo u ∧ width3 P z i j w ≤ lo t ∧
      Matches3 (Aligned p) z i j x (lowerOf z q) (read M q i) (read M q j)
        r s (width3 P z i j w) table l u t ∧
      IU4102.row R w.v (render3 P.a z i j (Aligned p) x q r s table (frontier l) (frontier u) (frontier t)) := by
  obtain ⟨l,u,t,il,iu,it,ll,ul,tl,h⟩ := fill_rectangle3 raw lookup sectors (lower_of_real z q) old (width3 P z i j w)
  let y := render3 P.a z i j (Aligned p) x q r s table (frontier l) (frontier u) (frontier t)
  obtain ⟨yx,read,h₁,h₂,rest⟩ := render3_actual (x:=x) r s table
    (frontier_inside l) (frontier_inside u) (frontier_inside t) (aligned_raw raw).1 za ia ja zv si sj qX
  change M.mem y P.X at yx
  refine ⟨l,u,t,il,iu,it,ll,ul,tl,h,?_⟩
  apply (rows_of_three_rectangles P basis za ia ja zv si sj qX yx w _ _ _ rest).mpr qw
  · intro a ah
    rw [lower_of_read z y,read a]
    exact h.base.lower_near a (tll ah ll)
  · intro a b ah bh
    have k := (rankone_test P ia si yx a b (0 : N M).v).symm.trans (h₁ a b)
    exact (exact_request_from_test _ _ _ _ _ k).trans (h.base.edge _ _ (tll ah ul) (tll bh ll))
  · intro a b ah bh
    have k := (rankone_test P ja sj yx a b (0 : N M).v).symm.trans (h₂ a b)
    exact (exact_request_from_test _ _ _ _ _ k).trans (h.top_edge _ _ (tll ah tl) (tll bh ul))

end IU4101ThreeSortRows
