import IU4101ThirdEdge
import IU4101ThreeSortStage

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101FiniteBasis IU4101SignedBasis IU4101NumericBorel IU4101BottomBoard IU4101BottomRecords
open IU4101TwoSortPhysical IU4101RectangleRows IU4101ResidualScript IU4101RenderedObservation
open IU4101ThreeSortPhysical IU4101LookupPoolAlignment IU4101ThreeSortStage IU4101ThirdEdge IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortRowBorel
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 21000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def oldParams (e : Params M) : IU4101TwoSortRun.Params M :=
  ⟨e.P,e.B,e.z,e.i,e.p,M.empty,e.O,e.r,e.table⟩

def oldState (v : N M) := IU4101TwoSortRun.stage (frontL v) (frontU v) (signedRow v) (scriptF v) (scriptB v)

theorem old_state_code {v : Γ → N M} (dv : Num A v) : Num A (fun t => oldState (v t)) :=
  dv.lo.cp (dv.hi.lo.cp (dv.hi.hi.hi.lo.cp (dv.hi.hi.hi.hi.lo.cp dv.hi.hi.hi.hi.hi)))

def oldImage (e : Params M) (x : M.obj) (v : N M) :=
  render e.P.a e.z e.i (Aligned e.p) x (residual e.P (scriptF v) (scriptB v))
    e.r e.table (frontier (frontL v)) (frontier (frontU v))

theorem old_image_eq (e : Params M) (x : M.obj) (v : N M) :
    IU4101TwoSortRun.image (IU4101TwoSortFamily.withSource (oldParams e) x) (oldState v) = oldImage e x v := by
  simp [oldImage,oldParams,oldState,IU4101TwoSortRun.image,IU4101TwoSortRun.stage,
    IU4101TwoSortRun.stageL,IU4101TwoSortRun.stageU,IU4101TwoSortRun.stageF,IU4101TwoSortRun.stageB,
    IU4101TwoSortFamily.withSource]

def AtTop (P : RawPlan M) (j : M.obj) (a : N M) :=
  ∃ k n c, readCoord P a.v j k n c

def AtTopPair (P : RawPlan M) (j : M.obj) (a k n : N M) :=
  ∃ c, readCoord P a.v j k.v n.v c

theorem at_top_code (P : RawPlan M) (j : M.obj) {a : Γ → N M} (da : Num A a) :
    IU823FO.D A (fun x => AtTop P j (a x)) := by
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  exact coord_code P da.up.up.up.v (V.const j) ((V.last A).up.up) ((V.last A.up).up) (V.last A.up.up)

theorem at_top_pair_code (P : RawPlan M) (j : M.obj) {a k n : Γ → N M}
    (da : Num A a) (dk : Num A k) (dn : Num A n) :
    IU823FO.D A (fun x => AtTopPair P j (a x) (k x) (n x)) := by
  apply IU823FO.D.ex
  exact coord_code P da.up.v (V.const j) dk.up.v dn.up.v (V.last A)

private theorem succ_numeric (P : RawPlan M) {q i j k n c : M.obj} (qX : M.mem q P.X)
    (sj : IU4102.succ i j) (e : RawTest q j k n c) : M.mem k M.omega ∧ M.mem n M.omega := by
  have raw := (P.raw q).mp qX
  obtain ⟨f,b,a,a',r⟩ := e
  have d := raw.successor j i f a sj
  exact ⟨(IU4103.typed d a').1,(IU4103.typed d a').2 n ((rawTestBit raw a a' sj).mp ⟨f,b,a,a',r⟩)⟩

theorem positive_exact (e : Params M) {K x : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j) (v a : N M) :
    IU4102.row e.P.O a.v (image e x v) ↔
      (¬ AtTop e.P e.j a ∧ IU4102.row e.P.O a.v (oldImage e x v)) ∨
      ∃ k n : N M, AtTopPair e.P e.j a k n ∧
        Edge2 e.z e.i e.j x e.s e.table (look (frontT v) k) (look (frontU v) n) := by
  let y := image e x v
  let q := oldImage e x v
  have qX : M.mem q e.P.X := (render_actual (x:=x) e.r e.table
    (frontier_inside (frontL v)) (frontier_inside (frontU v)) (aligned_raw raw).1
    za ia zv si (residual_raw e.P (scriptF v) (scriptB v))).1
  have rend := render3_actual (x:=x) e.r e.s e.table
    (frontier_inside (frontL v)) (frontier_inside (frontU v)) (frontier_inside (frontT v))
    (aligned_raw raw).1 za ia ja zv si sj (residual_raw e.P (scriptF v) (scriptB v))
  have yX : M.mem y e.P.X := rend.1
  have rest (no : ¬ AtTop e.P e.j a) : IU4102.row e.P.O a.v y ↔ IU4102.row e.P.O a.v q := by
    by_cases g : ∃ j k n c, readCoord e.P a.v j k n c
    · obtain ⟨j,k,n,c,g⟩ := g
      have ne : j ≠ e.j := fun h => no ⟨k,n,c,h ▸ g⟩
      by_cases jj : M.mem j e.P.a
      · rw [oldRow_test e.P g,oldRow_test e.P g,and_iff_right yX,and_iff_right qX]
        exact patch_other_test jj ne ((e.P.raw q).mp qX)
      · have none {b : M.obj} (bX : M.mem b e.P.X) : ¬ RawTest b j k n c :=
          fun ⟨f,_,vi,_⟩ => jj ((IU4103.typed ((e.P.raw b).mp bX).family vi).1)
        rw [oldRow_test e.P g,oldRow_test e.P g,and_iff_right yX,and_iff_right qX]
        exact iff_of_false (none yX) (none qX)
    · rw [oldRow_blank e.P a g,oldRow_blank e.P a g]
      exact iff_of_true yX qX
  have high (k n : N M) (c : M.obj) :
      RawTest y e.j k.v n.v c ↔ Edge2 e.z e.i e.j x e.s e.table (look (frontT v) k) (look (frontU v) n) :=
    (rankone_test e.P ja sj yX k n c).trans
      ((rankone_test e.P ja sj yX k n (0 : N M).v).symm.trans (rend.2.2.2.1 k n))
  change IU4102.row e.P.O a.v y ↔ _
  constructor
  · intro h
    by_cases g : AtTop e.P e.j a
    · obtain ⟨k,n,c,r⟩ := g
      have bit := ((oldRow_test e.P r y).mp h).2
      obtain ⟨kt,nt⟩ := succ_numeric e.P yX sj bit
      let dk : N M := ⟨k,kt⟩
      let dn : N M := ⟨n,nt⟩
      exact .inr ⟨dk,dn,⟨c,r⟩,(high dk dn c).mp bit⟩
    · exact .inl ⟨g,(rest g).mp h⟩
  · rintro (⟨g,h⟩|⟨k,n,⟨c,g⟩,h⟩)
    · exact (rest g).mpr h
    · exact (oldRow_test e.P g y).mpr ⟨yX,(high k n c).mpr h⟩

theorem actual_positive (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j) :
    Presented e.B e.P.X (fun x q => IU4102.row e.P.O (hi q).v (image e x (lo q))) := by
  let f (q : N M) := cp (oldState (lo q)) (singleWord (positiveCode (hi q)))
  have old := (IU4101TwoSortStageBorel.candidate_row (oldParams e) basis raw za ia zv si).pull
    (f:=f) (fun q => (old_state_code q.lo).cp ((Num.const 1).tab ((q.hi.cp (Num.const 0)).s.up)))
  have static := Presented.static e.P basis (B:=fun q => ¬ AtTop e.P e.j (hi q))
    (fun q => (at_top_code e.P e.j q.hi).neg)
  have p₁ := (static.and old).congr (Q:=fun x q => ¬ AtTop e.P e.j (hi q) ∧
      IU4102.row e.P.O (hi q).v (oldImage e x (lo q))) (fun x _ q => by
        change (¬ AtTop e.P e.j (hi q) ∧ IU4102.row e.B (hi (f q)).v
          (IU4101TwoSortRun.image (IU4101TwoSortFamily.withSource (oldParams e) x) (lo (f q)))) ↔ _
        simp only [f,lo_cp,hi_cp,old_image_eq]
        exact and_congr_right (fun _ => (basis.single (hi q) _).1))
  let v (a : N M) := cp (look (frontU (lo (lo a))) (hi (hi a))) (look (frontT (lo (lo a))) (lo (hi a)))
  have top := (actual_top_edge e.P basis za ia ja zv si sj e.s e.table).pull
    (f:=v) (fun k => (k.lo.lo.hi.lo.look k.hi.hi).cp (k.lo.lo.hi.hi.lo.look k.hi.lo))
  refine (p₁.or (top.exists_where
    (Rel:=fun q a => q = lo a ∧ AtTopPair e.P e.j (hi q) (lo (hi a)) (hi (hi a)))
    (fun q a => (q.eq a.lo).and (at_top_pair_code e.P e.j q.hi a.hi.lo a.hi.hi)))).congr (fun x _ q => ?_)
  refine (or_congr Iff.rfl ?_).trans (positive_exact e raw za ia ja zv si sj (lo q) (hi q)).symm
  constructor
  · rintro ⟨a,⟨rfl,eq⟩,h⟩
    exact ⟨lo (hi a),hi (hi a),eq,by simpa [v,Edge2] using h⟩
  · rintro ⟨k,n,eq,h⟩
    exact ⟨cp q (cp k n),⟨(lo_cp _ _).symm,by simpa using eq⟩,by simpa [v,Edge2] using h⟩

theorem actual_candidate_row (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j) :
    Presented e.B e.P.X (fun x q => IU4102.row e.B (hi q).v (image e x (lo q))) := by
  let f (a : N M) := cp (lo (lo a)) (lo (pred (look (hi (lo a)) (hi a))))
  let s (a : N M) := hi (pred (look (hi (lo a)) (hi a))) = 0
  have p := (actual_positive e basis raw za ia ja zv si sj).pull (f:=f)
    (fun a => a.lo.lo.cp ((a.lo.hi.look a.hi).pred.lo))
  have yes := Presented.static e.P basis (B:=s) (fun a => (a.lo.hi.look a.hi).pred.hi.eq (Num.const 0))
  have h := ((yes.neg.or p).and (yes.or p.neg)).all_where
    (Rel:=fun q a => q = lo a ∧ hi a < lo (hi q) ∧ look (hi q) (hi a) ≠ 0)
    (fun q a => (q.eq a.lo).and ((a.hi.lt q.hi.lo).and ((q.hi.look a.hi).eq (Num.const 0)).neg))
  refine h.congr (fun x _ q => ?_)
  let y := image e x (lo q)
  have yX : M.mem y e.P.X := image_raw e raw za ia ja zv si sj (lo q)
  change _ ↔ IU4102.row e.B (hi q).v y
  rw [basis.rows,and_iff_right yX]
  unfold AllTests Test
  constructor
  · intro g k kh nz
    have c := g (cp q k) ⟨(lo_cp _ _).symm,by simpa using kh,by simpa using nz⟩
    rw [basis.signed_rows,and_iff_right yX]
    unfold signed
    simp only [f,s,lo_cp,hi_cp] at c
    split
    · rename_i w
      exact c.1.resolve_left (fun v => v w)
    · rename_i w
      exact c.2.resolve_left w
  · rintro g a ⟨rfl,kh,nz⟩
    have c := g _ kh nz
    rw [basis.signed_rows,and_iff_right yX] at c
    unfold signed at c
    simp only [f,s,lo_cp,hi_cp]
    split at c
    · rename_i w
      exact ⟨.inr c,.inl w⟩
    · rename_i w
      exact ⟨.inl w,.inr c⟩

end IU4101ThreeSortRowBorel
