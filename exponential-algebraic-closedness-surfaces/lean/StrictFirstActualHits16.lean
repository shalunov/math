module
public import StrictFirstPaidTail16
public import StrictFirstTrackHeight16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Algebra Metric Function MeasureTheory Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Wronskian16 Divisor16
variable {n k:ℕ}{V:Set (Point n)}
def LevelRead (c:ℂ)(f:Vec 3→ℂ→ℂ)(g:ℂ→Plane→ℂ):Prop:=∀t u x:ℂ,f (vecClock (t,pencilLift c u x))=g t∘pencilPoint c u x
theorem print_level {K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}(w:WeightedContact V)(c:ℂ)(A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k):
    LevelRead c (fun z=>onLine w c z A f) (printedPlane w (noneRows n) A f):=by
  intro t u x;funext s;dsimp only [onLine,printedPlane,Function.comp];rw [pencil_move];rfl
def deficitSet (T:Set Plane)(G:ℂ→Plane→ℂ)(h:ℂ→Plane→ℝ)(d:ℂ→ℝ)(ε:ℝ)(t:ℂ):Set Plane:=
  {x∈T|‖G t x‖≤exp (h t x-ε*d t)}
theorem track_hits (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n){r₀:ℝ}(pp:0<r₀):
    ∃s>0,∀R:ℝ,0<R→R≤s→let T:=closedBall (planeCenter v) R;let U:=ball (planeCenter v) (6*R)
      ∀(c:ℂ)(S:Finset (Row k))(ne:S.Nonempty)(f:Vec 3→ℂ→ℂ)(G:ℂ→Plane→ℂ),LevelRead c f G→
      IsolatedTrack w v A r₀ c S f→(∀ᶠt:ℂ in 𝓝[≠]0,AnalyticOnNhd ℂ (G t) U)→
      ∃p:Ring w,p≠0 ∧∀ε>0,∃δ>0,∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠]0,∀u:ℂ,
      ∀x∈deficitSet T G (unscaledHeight w A S ne) (lineScale w.a) ε t∩regularCurve (pencilEq c u) U,
        exp (-(m:ℝ)*depth t)<‖oldFlat w p t x‖→∃y,dist x y≤exp (-(δ*lineScale w.a t))∧
          pencilEq c u y=0∧G t y=0∧(∀ᶠz in 𝓝 y,pencilEq c u z=0→G t z=0→z=y):=by
  obtain ⟨s,sp,fit⟩:=static_collar v (ball_mem_nhds (Freeze15.center v) pp) (univ_mem (f:=𝓝 ((0:ℂ),imagCenter v)))
  refine ⟨s,sp,?_⟩;intro R rp rs T U c S ne f G read track hol
  obtain ⟨p,pn,go⟩:=track;refine ⟨p,pn,?_⟩;intro ε ep;obtain ⟨δ,dp,out⟩:=go ε ep
  refine ⟨δ/2,half_pos dp,?_⟩;intro m
  have close:=pencil_exp_short w.a w.pos c δ dp
  have large:=((time_separation w.pos 0).2.1.const_mul_atTop (half_pos dp)).eventually_gt_atTop (-log R)
  filter_upwards [out m,hol,close,large,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) sp)] with t sel an sh lg size;intro u x hx pay
  have root:=hx.2.2.1;have ret:=pencil_return c u x root
  have rd:f (vecClock (t,x))=G t∘pencilPoint c u x.2:=by simpa only [ret] using read t u x.2
  have orig:pencilPoint c u x.2 0=x:=by dsimp only [pencilPoint];rw [add_zero,ret]
  have mem:= (fit (show ‖t‖≤s from (show ‖t‖<s by simpa using size).le) x
    (closedBall_subset_closedBall (by linarith : R≤9*s) hx.1.1)).1
  have gate:exp (-(m:ℝ)*depth t)≤‖atom w c (vecClock (t,x)) p 0‖:=by simpa only [atom,line_zero,oldFlat,show vecClock (t,x) 0=t from rfl] using pay.le
  obtain ⟨i,hi,mx,take⟩:=sel (vecClock (t,x)) mem rfl gate
  have hval:=stable_phase w c A S ne t x hi mx
  have tiny:‖f (vecClock (t,x)) 0‖≤exp (unscaledHeight w A S ne t x-ε*lineScale w.a t):=by rw [rd,Function.comp_apply,orig];exact hx.1.2
  obtain ⟨j,ins,zr,live⟩:=take (hval ▸ tiny)
  let y:=pencilPoint c u x.2 j
  have dst:dist x y≤exp (-(δ/2*lineScale w.a t)):=by simpa only [ret] using sh u x.2 j ins
  have short:exp (-(δ/2*lineScale w.a t))<R:=by rw [←exp_log rp];exact exp_lt_exp.mpr (by linarith)
  have inner:y∈U:=by change dist y (planeCenter v)<6*R;have h':dist x (planeCenter v)≤R:=hx.1.1;linarith [dist_triangle_left y (planeCenter v) x,dist_comm x y,dist_comm (planeCenter v) x]
  rw [rd] at zr live
  refine ⟨y,dst,?_,zr,pencil_isol c u x.2 j (G t) (an y inner) live⟩
  unfold y pencilPoint pencilLift pencilEq;dsimp;ring
end EAC.ResultI.Weighted15.Block16
end

