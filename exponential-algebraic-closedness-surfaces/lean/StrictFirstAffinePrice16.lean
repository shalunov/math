module
public import StrictFirstPencilJoint16
public import ECCountLocalGeometry16
public import WeightedTrueCoordinateBank16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Algebra Metric Function MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Block16 EACJensen16 EACJensen16.Raw16
variable {n b:ℕ}{V:Set (Point n)}
def park {m:ℕ}(p:MvPolynomial (RawVars 3 n m) ℂ):MvPolynomial (Vars 1 3 n m) ℂ:=rename Sum.inr p
def emptyAppend (H:Rows b n)(p:MvPolynomial (RawVars 3 n b) ℂ):MvPolynomial (Vars 1 3 n (0+b)) ℂ:=
  rename (Sum.inr ∘ Sum.map id (Sum.map id (Fin.natAdd 0))) p
theorem park_read (g:Vec 3→Vec n)(H:Rows b n)(p:MvPolynomial (RawVars 3 n b) ℂ)(u t:ℂ):
    flatFamily g H (park p) (fun _=>u) t=flatRead g H p t:=by
  funext x;unfold flatFamily park flatRead physicalRead;rw [eval_rename];rfl
theorem append_read (g:Vec 3→Vec n)(H:Rows b n)(p:MvPolynomial (RawVars 3 n b) ℂ)(u t:ℂ):
    flatFamily g (Fin.append (noneRows n) H) (emptyAppend H p) (fun _=>u) t=flatRead g H p t:=by
  funext x;unfold flatFamily emptyAppend flatRead physicalRead;rw [eval_rename];congr 2
  funext j;rcases j with i|i|i
  · rfl
  · rfl
  · change Complex.exp (lin (Fin.append (noneRows n) H (Fin.natAdd 0 i)) _)=_
    rw [show Fin.append (noneRows n) H (Fin.natAdd 0 i)=H i from Fin.append_right ..];rfl
theorem pencil_flat (w:WeightedContact V)(c u t:ℂ):
    flatFamily (jointPhysical w) (noneRows n) (pencilPoly (p:=0) c) (fun _:Fin 1=>u) t=pencilEq c u:=by
  funext x;unfold flatFamily pencilPoly pencilEq;rw [map_sub,map_add,map_mul,eval_X,eval_C,eval_X,eval_X];rfl
theorem affine_price (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(H:Rows b n)(ord:RowBudget w H w.a):
    ∃R₀ ε η:ℝ,0<R₀∧0<ε∧0<η∧∀R:ℝ,0<R→R≤R₀→∀(c:ℂ)(p:Ring w)(Z:MvPolynomial (RawVars 3 n b) ℂ)
    {χ:Plane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→∃A J K:ℝ≥0∞,A≠⊤∧J≠⊤∧K≠⊤∧
    ∀u:ℂ,∀{t:ℂ},t≠0→‖t‖≤1→‖t‖≤R→∀{D:Set Plane},IsOpen D→
    let f:=pencilEq c u;let g:=flatRead (jointPhysical w) H Z t
    let p₀:=fun x:Plane=>clockRead _ p t (jointPhysical w (vecClock (t,x)));let W:=closedBall (planeCenter v) (4*R)
    W⊆D→AnalyticOnNhd ℂ p₀ D→AnalyticOnNhd ℂ g D→∀(B:PatchBank f (regularCurve f D)),
    (∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)→
    ∀{r ρ δ h:ℝ},(0<r) → (r≤ρ) → (8*ρ≤R) → (8*ρ≤ε) → (8*r≤η*‖t‖^w.a) → (0≤δ) → (δ≤r) → (0≤h) →
    ∀{E:Set Plane},MeasurableSet E→E⊆closedBall (planeCenter v) R→
    (∀x∈E∩regularCurve f D,h<‖p₀ x‖→∃y,dist x y≤δ ∧f y=0∧g y=0∧(∀ᶠz in 𝓝 y,f z=0→g z=0→z=y))→
    B.tailMeasure χ g r E*ballPay≤A*B.area (W∩depthRegion D p₀ h)+J*ENNReal.ofReal (r/ρ)*B.area W+K*ENNReal.ofReal (δ/r)*B.area W:=by
  have old:RowBudget w (noneRows n) 0:=fun i=>Fin.elim0 i
  have vac:RowBudget w (noneRows n) w.a:=fun i=>Fin.elim0 i
  obtain ⟨R₀,ε,η,xp,ep,yp,bk⟩:=local_parametric_tail (u:=1) w v inside code (noneRows n) H 0 w.a old (append_budget vac ord)
  refine ⟨R₀,ε,η,xp,ep,yp,?_⟩;intro R rp rb c p Z χ sc hc
  obtain ⟨P,pr⟩:=(encOn.clockMark (addClosure V) (noneRows n) p).flat w
  obtain ⟨A,J,K,af,jf,kf,out⟩:=bk R rp rb (pencilPoly (p:=0) c) (park P) (emptyAppend H Z) sc hc
  refine ⟨A,J,K,af,jf,kf,?_⟩;intro u t nt ts tr D op f g p₀ W wd ha hg B coord r ρ δ h rpos rwid old₁ old₂ newp dpos dsmall hp E em ew near
  have pre:flatFamily (jointPhysical w) (noneRows n) (park P) (fun _=>u) t=p₀:=by rw [park_read];funext x;exact pr t x
  have price:=out (fun _=>u) nt ts tr op
  dsimp only at price
  rw [pencil_flat,pre,append_read] at price
  apply price wd (fun q _=>AffineSlice.analytic (slopeFrame c) u q) ha hg (fun q _ _=>AffineSlice.aff_non (slopeFrame c) u q) B coord rpos rwid old₁ (by simpa using old₂) newp dpos dsmall hp em ew near
end EAC.ResultI.Weighted15.Divisor16
end


