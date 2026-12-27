import IU4101ThreeSortStage

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101FiniteBasis IU4101SignedBasis IU4101RawPayload IU4101BottomBoard IU4101BottomRecords
open IU4101TwoSortPhysical IU4101RectangleRows IU4101RectangleGuard IU4101TwoSortOpenStep
open IU4101TwoSortStage IU4101TwoSortCoverage IU4101DualSuccessorPlacement IU4101LookupPoolAlignment
open IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction IU4101ThirdRecords IU4101ThirdTopPlacement
open IU4101ThreeSortPhysical IU4101ThreeSortRectangle IU4101ThreeSortRows IU4101ThreeSortOpenStep
open IU4101ThreeSortCoverage IU4101ResidualScript IU4101ThreeSortScript IU4101ThreeSortJoint IU4101ThreeSortStage
open IU4101InternalEnumeration IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortRun
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 15000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Starts (e : Params M) (x : M.obj) (w v : N M) :=
  Legal e x v ∧ ∀ b, IU4102.row e.B (signedRow v).v b → IU4102.row e.B w.v b

theorem starts_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {w v : Γ → N M}
    (dw : Num A w) (dv : Num A v) :
    IU823FO.D A (fun t => Starts e (x t) (w t) (v t)) := by
  refine (legal_code e dx dv).and ?_
  apply IU823FO.D.all
  exact (row_code (V.const e.B) dv.up.hi.hi.hi.lo.v (V.last A)).imp
    (row_code (V.const e.B) dw.up.v (V.last A))

theorem stage_exists (e : Params M) {C G c D Q K x : M.obj}
    (basis : Refined e.P C e.B) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (lookup : UniformLookup e.table) (sectors : e.r ≠ e.s)
    (n v : N M) (ok : Legal e x v) : ∃ w, Transition e x n v w := by
  obtain ⟨l,u,t,h,f,b,il,iu,it,_,ex,lb,ub,tb,cl,cu,ct,sec,cert⟩ :=
    next_three_joint_stage e.P basis za ia ja zv si sj chart dense bank sections raw
      (image_raw e raw za ia ja zv si sj v) hL e.r e.s (signedRow v) n n e.table lookup sectors
        ok.1 ok.2 n (midTarget e.z e.i x n) (topTarget e.z e.i e.j x n)
        (mid_target_valid _ _ _ _) (top_target_valid _ _ _ _ _)
  let w := stage l u t h f b
  have eL : frontL w = l := lo_cp _ _
  have eU : frontU w = u := by simp [frontU,w,stage]
  have eT : frontT w = t := by simp [frontT,w,stage]
  have eh : signedRow w = h := by simp [signedRow,w,stage]
  have ef : scriptF w = f := by simp [scriptF,w,stage]
  have eb : scriptB w = b := by simp [scriptB,w,stage]
  have ey : image e x w = render3 e.P.a e.z e.i e.j (Aligned e.p) x (residual e.P f b)
      e.r e.s e.table (frontier l) (frontier u) (frontier t) := by
    unfold image
    rw [eL,eU,eT,ef,eb]
  refine ⟨w,?_⟩
  unfold Transition Legal
  rw [eL,eU,eT,eh,ey]
  exact ⟨⟨ex,sec.1⟩,il,iu,it,lb,ub,tb,cl,cu,ct,sec,cert⟩

theorem start_exists (e : Params M) {C G c D Q K x q : M.obj}
    (basis : Refined e.P C e.B) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (lookup : UniformLookup e.table) (sectors : e.r ≠ e.s)
    (qX : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) : ∃ v, Starts e x w v := by
  let blank := IU4101FirstSuccessorPlacement.blankCode M
  have el : lo blank = 0 := lo_tab _ _
  have no (k : N M) (kh : k < lo blank) : False := lt0 k (el ▸ kh)
  have h₀ : Exact3 (Aligned e.p) e.z e.i e.j x q e.r e.s e.table blank blank blank :=
    ⟨⟨fun j _ h _ _ => (no j h).elim,fun j _ h _ _ => (no j h).elim,
      fun j h => (no j h).elim,fun j h => (no j h).elim,fun j _ h _ => (no j h).elim⟩,
      fun j _ h _ _ => (no j h).elim,fun j h => (no j h).elim,fun j _ h _ => (no j h).elim⟩
  obtain ⟨l,u,t,h,f,b,_,_,_,_,ex,hr,cert⟩ :=
    next_three_numeric e.P basis za ia ja zv si sj chart dense bank sections raw qX hL
      e.r e.s w 0 e.table lookup sectors h₀ qw
  let v := stage l u t h f b
  have eL : frontL v = l := lo_cp _ _
  have eU : frontU v = u := by simp [frontU,v,stage]
  have eT : frontT v = t := by simp [frontT,v,stage]
  have eh : signedRow v = h := by simp [signedRow,v,stage]
  have ey : image e x v = render3 e.P.a e.z e.i e.j (Aligned e.p) x (residual e.P f b)
      e.r e.s e.table (frontier l) (frontier u) (frontier t) := by
    unfold image
    rw [eL,eU,eT,show scriptF v = f by simp [scriptF,v,stage],show scriptB v = b by simp [scriptB,v,stage]]
  refine ⟨v,?_⟩
  unfold Starts Legal
  rw [eL,eU,eT,eh,ey]
  exact ⟨⟨ex,hr⟩,fun a ah => (cert a ah).1⟩

def leastStart (e : Params M) (x : M.obj) (w : N M) := pick 0 (TraceP.Least (Starts e x w))

def leastStep (e : Params M) (x : M.obj) (n v : N M) :=
  pick 0 (TraceP.Least (Transition e x n v))

theorem least_start_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {w : Γ → N M} (dw : Num A w) :
    Num A (fun t => leastStart e (x t) (w t)) := by
  unfold leastStart TraceP.Least
  apply Num.pick
  let v := Num.norm (V.last A)
  apply IU823FO.D.and (starts_code e dx.up dw.up v)
  apply IU823FO.D.allN
  let k := Num.norm (V.last A.up)
  exact (k.lt v.up).imp (starts_code e dx.up.up dw.up.up k).neg

theorem least_step_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {n v : Γ → N M}
    (dn : Num A n) (dv : Num A v) : Num A (fun t => leastStep e (x t) (n t) (v t)) := by
  unfold leastStep TraceP.Least
  apply Num.pick
  let w := Num.norm (V.last A)
  apply IU823FO.D.and (transition_code e dx.up dn.up dv.up w)
  apply IU823FO.D.allN
  let k := Num.norm (V.last A.up)
  exact (k.lt w.up).imp (transition_code e dx.up.up dn.up.up dv.up.up k).neg

theorem least_start_actual (e : Params M) {x : M.obj} {w : N M}
    (hex : ∃ v, Starts e x w v) : Starts e x w (leastStart e x w) := by
  obtain ⟨a,c⟩ := TraceP.least_exists
    (starts_code e (V.const x) (Num.const w) (Num.norm (V.root M))) hex
  have eq : leastStart e x w = a :=
    pick_spec c (fun _ b => anti (TraceP.Least.le b c.1) (TraceP.Least.le c b.1))
  exact eq.symm ▸ c.1

theorem least_step_actual (e : Params M) {x : M.obj} {n v : N M}
    (hex : ∃ w, Transition e x n v w) : Transition e x n v (leastStep e x n v) := by
  obtain ⟨a,c⟩ := TraceP.least_exists
    (transition_code e (V.const x) (Num.const n) (Num.const v) (Num.norm (V.root M))) hex
  have eq : leastStep e x n v = a :=
    pick_spec c (fun _ b => anti (TraceP.Least.le b c.1) (TraceP.Least.le c b.1))
  exact eq.symm ▸ c.1

def run (e : Params M) (x : M.obj) (v : N M) := iter v (leastStep e x)

theorem run_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v n : Γ → N M}
    (dv : Num A v) (dn : Num A n) : Num A (fun t => run e (x t) (v t) (n t)) :=
  Num.iter (s:=fun t => leastStep e (x t)) dv dn
    (least_step_code e dx.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem run_inside (e : Params M) (x : M.obj) (v : N M) : Inside (run e x v) :=
  graph_exists (run_code e (V.const x) (Num.const v) (Num.norm (V.root M)))

theorem run_actual (e : Params M) {x : M.obj} {v : N M}
    (start : Legal e x v) (exists_step : ∀ n w : N M, Legal e x w → ∃ r, Transition e x n w r) :
    (∀ n, Legal e x (run e x v n)) ∧
      ∀ n : N M, Transition e x n (run e x v n) (run e x v (S n)) := by
  have step : Step (leastStep e x) := fun n w => least_step_code e (V.const x) n w
  have good (n : N M) : Legal e x (run e x v n) := by
    apply IU823FO.D.ind (r:=fun n => Legal e x (run e x v n)) _ _ _ n
    · exact legal_code e (V.const x) ((FnV.fixed (run_inside e x v)).call (Num.norm (V.root M)))
    · unfold run
      rwa [iter_zero _ step]
    · intro n hn
      change Legal e x (iter v (leastStep e x) (S n))
      rw [iter_succ _ step]
      exact (least_step_actual e (exists_step n _ hn)).1
  refine ⟨good,fun n => ?_⟩
  unfold run
  rw [iter_succ _ step]
  exact least_step_actual e (exists_step n _ (good n))

/-- Actual least internal run on a specified original nonempty basic row,
    all stages and every internally natural transition proved, without
    externally enumerating the possibly nonstandard naturals. -/
theorem actual_three_run (e : Params M) {C G c D Q K x q : M.obj}
    (basis : Refined e.P C e.B) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (lookup : UniformLookup e.table) (sectors : e.r ≠ e.s)
    (qX : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) :
    let v := leastStart e x w
    let t := run e x v
    Starts e x w v ∧ Inside t ∧ (∀ n, Legal e x (t n)) ∧ ∀ n, Transition e x n (t n) (t (S n)) := by
  have start := least_start_actual e
    (start_exists (x:=x) e basis za ia ja zv si sj chart dense bank sections raw hL lookup sectors qX w qw)
  have h := run_actual e start.1
    (stage_exists e basis za ia ja zv si sj chart dense bank sections raw hL lookup sectors)
  exact ⟨start,run_inside e x _,h.1,h.2⟩

end IU4101ThreeSortRun
