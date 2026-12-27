import IU4101FiniteRenderBorel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101NumericBorel IU4101CircuitExtension IU4101TwoSortStage IU4101FiniteRenderBorel Classical
noncomputable section
namespace IU4101RenderVectors
universe u
variable {M : Model.{u}} {R : M.obj}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 50000000
set_option maxRecDepth 15000

def empty (M : Model.{u}) := tab 0 (fun _ => (0 : N M))

def collect (f : M.obj → N M → N M) (D : M.obj) (x n : N M) :=
  iter (empty M) (fun j w => snoc w (f D (cp x j))) n

theorem collect_step {f : M.obj → N M → N M} (df : Internal f) (D : M.obj) (x : N M) :
    Step (fun j w => snoc w (f D (cp x j))) :=
  fun dj dw => snoc_code dw (df (V.const D) ((Num.const x).cp dj))

theorem collect_zero {f : M.obj → N M → N M} (df : Internal f) (D : M.obj) (x : N M) :
    collect f D x 0 = empty M :=
  iter_zero _ (collect_step df D x)

theorem collect_succ {f : M.obj → N M → N M} (df : Internal f) (D : M.obj) (x n : N M) :
    collect f D x (S n) = snoc (collect f D x n) (f D (cp x n)) :=
  iter_succ _ (collect_step df D x) n

theorem collect_code {f : M.obj → N M → N M} (df : Internal f) {Γ : Type u} {A : Ctx M Γ}
    {D : Γ → M.obj} {x n : Γ → N M} (dD : V A D) (dx : Num A x) (dn : Num A n) :
    Num A (fun p => collect f (D p) (x p) (n p)) :=
  Num.iter (s:=fun p j w => snoc w (f (D p) (cp (x p) j))) (Num.const (empty M)) dn
    (snoc_code (Num.norm (V.last A.up)) (df dD.up.up (dx.up.up.cp (Num.norm (V.last A)).up)))

theorem collect_length {f : M.obj → N M → N M} (df : Internal f) (D : M.obj) (x n : N M) :
    lo (collect f D x n) = n := by
  let F (i : N M) := lo (collect f D x i) = i
  have fc : IU823FO.D (base M) (fun x => F (asN M x)) :=
    let n := Num.norm (V.root M)
    (collect_code df (V.const D) (Num.const x) n).lo.eq n
  apply IU823FO.D.ind (r:=F) fc _ _ n
  · unfold F
    rw [collect_zero df]
    exact lo_tab _ _
  · intro k ih
    unfold F
    rw [collect_succ df,snoc_len,ih]

theorem collect_read {f : M.obj → N M → N M} (df : Internal f) (D : M.obj) (x n : N M) :
    ∀ j : N M, j < n → look (collect f D x n) j = f D (cp x j) := by
  let F (i : N M) := ∀ j : N M, j < i → look (collect f D x i) j = f D (cp x j)
  have fc : IU823FO.D (base M) (fun x => F (asN M x)) := by
    apply IU823FO.D.allN
    let i := (Num.norm (V.root M)).up
    let j := Num.norm (V.last (base M))
    exact (j.lt i).imp (((collect_code df (V.const D) (Num.const x) i).look j).eq
      (df (V.const D) ((Num.const x).cp j)))
  apply IU823FO.D.ind (r:=F) fc _ _ n
  · intro j bad
    exact (lt0 _ bad).elim
  · intro k ih j g
    rw [collect_succ df]
    rcases ltS.mp g with e|lt
    · subst j
      have z := snoc_read_last (collect f D x k) (f D (cp x k))
      rwa [collect_length df D x k] at z
    · have h : j < lo (collect f D x k) := (collect_length df D x k).symm ▸ lt
      rw [snoc_read_old _ _ h]
      exact ih j lt

/-- An actual Borel finite vector, not a separately supplied Borel
    family or externally fixed finite iteration bound. -/
theorem collect_graph (P : RawPlan M) {C : M.obj} (basis : Refined P C R) {f : M.obj → N M → N M}
    (df : Internal f) (fg : Graph R P.X f) {n : N M → N M} (dn : MapCode n) :
    Graph R P.X (fun D x => collect f D x (n x)) := by
  let step (D : M.obj) (q : N M) := snoc (hi (hi q)) (f D (cp (lo q) (lo (hi q))))
  have step_code : Internal step := fun d q => snoc_code q.hi.hi (df d (q.lo.cp q.hi.lo))
  let stepGraph := Graph.after
    (Graph.pair P basis
      (static P basis (f:=fun t => hi (hi t)) fun d => d.hi.hi)
      (fg.pull (g:=fun z => cp (lo z) (lo (hi z))) fun d => d.lo.cp d.hi.lo))
    (static P basis (f:=fun p => snoc (lo p) (hi p)) fun d => snoc_code d.lo d.hi)
  have g : Graph R P.X step := stepGraph.congr (fun _ _ _ => by simp only [step,lo_cp,hi_cp])
  have rg := graph_iter P basis (b:=fun _ => empty M) (fun _ => Num.const (empty M)) dn step_code g
  have st (D : M.obj) (q : N M) : traceStep step D q = (fun j w => snoc w (f D (cp q j))) := by
    funext i w
    simp only [traceStep,step,lo_cp,hi_cp]
  exact rg.congr (fun _ _ _ => by simp only [run,collect,st])

end IU4101RenderVectors
