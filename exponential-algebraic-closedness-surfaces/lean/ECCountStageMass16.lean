module
public import ECCountPriceMassLimit16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b h m:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def stageConclusion (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)
    (p:Presentation n k)(f g:ℂ→Vec 2→ℂ)(r:ℝ):Prop:=
  ∀R:ℝ,0<R→R≤r→let U:=ball (planeCenter v) (5*R);let W:=closedBall (planeCenter v) (4*R);let T:=closedBall (planeCenter v) R
  ∀(B:∀Y,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U))(χ:Plane→ℝ),
  ContDiff ℝ 2 χ→HasCompactSupport χ→(∀x,0≤χ x)→tsupport χ⊆T→
  (∀ᶠY:ℝ in atTop,(∀x∈U,vectorRead f Y x=0→¬vectorRead f Y=ᶠ[𝓝 x]0)∧(∀i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j))→
  (∃β:ℝ,0≤β∧∀ᶠY:ℝ in atTop,(B Y).area W≤ENNReal.ofReal (β*Y^w.a))→
  depthNoncapture w A p U W B → originalMassLimit w C S ne f g U B χ
include q in
theorem stage_from_physical (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:Phase15.CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(C:Rows b n)(H:Rows h n)(N:Rows m n)
    (old:RowBudget w H w.a)(new:RowBudget w (jointRows H N) w.b)(cap:RowBudget w C w.b)
    {u e:ℝ}(up:0<u)(ep:0<e):
    ∃r>0,∀(S:Finset (Row b))(ne:S.Nonempty)(p:Presentation n k)(f g:ℂ→Vec 2→ℂ),
    FlatWritten w H f→FlatWritten w H (fixedMark w A p)→FlatWritten w (jointRows H N) g→
    (∀(t:ℂ)(x:Vec 2),t≠0→AnalyticAt ℂ w.s (t,x)→AnalyticAt ℂ (f t) x∧AnalyticAt ℂ (g t) x)→
    isolatedOnDeficit w v A C S ne p f g u→upperOnNewton w v C S ne g e→stageConclusion w v A C S ne p f g r:=by
  obtain ⟨a,ap,price⟩:=isolated_deficit_fee w v vi code H N old new
  obtain ⟨bmax,bp,maximum⟩:=source_height_bound w v vi C cap
  obtain ⟨s,sp,smooth⟩:=source_collar w v vi
  let r:=min (min (min a bmax) (min s u)) e/6
  have rpos:0<r:=by dsimp [r];positivity
  have ra:6*r≤a:=by dsimp [r];linarith [min_le_left (min a bmax) (min s u),min_le_left a bmax,min_le_left (min (min a bmax) (min s u)) e]
  have rb:6*r≤bmax:=by dsimp [r];linarith [min_le_left (min a bmax) (min s u),min_le_right a bmax,min_le_left (min (min a bmax) (min s u)) e]
  have rs:6*r≤s:=by dsimp [r];linarith [min_le_right (min a bmax) (min s u),min_le_left s u,min_le_left (min (min a bmax) (min s u)) e]
  have ru:6*r≤u:=by dsimp [r];linarith [min_le_right (min a bmax) (min s u),min_le_right s u,min_le_left (min (min a bmax) (min s u)) e]
  have re:6*r≤e:=by dsimp [r];linarith [min_le_right (min (min a bmax) (min s u)) e]
  refine ⟨r,rpos,?_⟩;intro S ne p f g ef em eg an near upper R rp le U W T B χ sc hc nn su live total small
  have wu:W⊆U:=closedBall_subset_ball (by linarith)
  have tw:T⊆W:=closedBall_subset_closedBall (by linarith)
  have ub:U⊆ball (planeCenter v) s:=ball_subset_ball (by linarith)
  have geo:∀ᶠY:ℝ in atTop,AnalyticOnNhd ℂ (vectorRead f Y) U∧AnalyticOnNhd ℂ (vectorRead (fixedMark w A p) Y) U∧
     AnalyticOnNhd ℂ (vectorRead g Y) U∧(∀x∈U,vectorRead f Y x=0→¬vectorRead f Y=ᶠ[𝓝 x]0)∧
     (∀i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j)∧ContinuousOn (sourceHeight w C S ne Y) T:=by
    filter_upwards [smooth,live] with Y regular l
    have laws(y)(hy:y∈U):=an _ _ regular.1 (regular.2 y (ub hy))
    refine ⟨fun y hy=>(laws y hy).1.comp (pairVec_analytic y),fun y hy=>(source_holomorphic (q:=q) (b:=b) w Y y regular.1 (regular.2 y (ub hy))).1 A p,
      fun y hy=>(laws y hy).2.comp (pairVec_analytic y),l.1,l.2,?_⟩
    intro y hy;exact ((source_holomorphic (q:=q) (k:=k) w Y y regular.1 (regular.2 y (ub (wu (tw hy))))).2.1 C S ne).continuousWithinAt
  have pay:=price R rp (by linarith) A C S ne p f g ef em eg (by linarith: R<u) near U T B χ sc hc isClosed_closedBall.measurableSet (Subset.rfl) isOpen_ball wu geo total small
  obtain ⟨l,lp,fit⟩:=maximum S ne
  obtain ⟨β,βp,tot⟩:=total
  apply price_into_mass_limit w C S ne f g isOpen_ball isClosed_closedBall.measurableSet (tw.trans wu) B χ sc hc nn su
    (geo.mono (fun _ z=>⟨z.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.2⟩)) βp lp
    (tot.mono (fun _ z=>(measure_mono tw).trans z)) _ _ pay
  · filter_upwards [fit] with Y hi;exact fun x hx=>hi x (closedBall_subset_ball (by linarith:R<bmax) hx)
  · intro ε εp;filter_upwards [upper ε εp] with Y hi;exact fun x hx=>hi x (closedBall_subset_ball (by linarith:R<e) hx)
end EAC.ResultI.Weighted15.Divisor16
end
