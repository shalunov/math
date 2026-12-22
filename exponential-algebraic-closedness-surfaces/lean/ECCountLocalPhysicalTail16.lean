module
public import ECCountLocalPaidTail16
public import ECCountPlaneRoot16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter Topology Metric MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
variable {n:ℕ}{V:Set (Point n)}
def noSlots {b n:ℕ}(P:MvPolynomial (RawVars 3 n b) ℂ):MvPolynomial (Vars 0 3 n b) ℂ:=rename Sum.inr P
theorem noSlots_read {b n:ℕ}(f:Vec 3→Vec n)(H:Rows b n)(P:MvPolynomial (RawVars 3 n b) ℂ)(θ:Vec 0)(t:ℂ):
    flatFamily f H (noSlots P) θ t=flatRead f H P t:=by
  funext z;unfold flatFamily noSlots flatRead physicalRead;rw [eval_rename];rfl
theorem local_physical_tail (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)){b m:ℕ}(H:Rows b n)(N:Rows m n)(a d:ℕ)
    (oldOrder:∀i j,(H*w.H) i j≠0→scaleWeights w j≤a)(newOrder:∀i j,(jointRows H N*w.H) i j≠0→scaleWeights w j≤d):
    ∃R₀>0,∀R:ℝ,0<R→R≤R₀→∀(F P:MvPolynomial (RawVars 3 n b) ℂ)(G:MvPolynomial (RawVars 3 n (b+m)) ℂ),
    ∀{χ:Plane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→
    ∀{ι Θ:Type}{l:Filter ι}(t:ι→ℂ)(A D M:ι→ℝ)(U E:ι→Set Plane)(h:Θ→ι→ℝ),
    let f:=fun z=>flatRead (jointPhysical w) H F (t z)
    let p:=fun z=>flatRead (jointPhysical w) H P (t z)
    let g:=fun z=>flatRead (jointPhysical w) (Fin.append H N) G (t z)
    let W:=closedBall (planeCenter v) (4*R)
    ∀B:(z:ι)→PatchBank (f z) (regularCurve (f z) (U z)),
    Tendsto t l (𝓝[≠] 0)→Tendsto A l atTop→Tendsto D l atTop→Tendsto (fun z=>A z/D z) l (𝓝 0)→
    (∀ᶠz in l,0<M z ∧ (‖t z‖^a)⁻¹≤A z ∧ (‖t z‖^d)⁻¹≤D z)→
    (∀ᶠz in l,IsOpen (U z) ∧W⊆U z ∧AnalyticOnNhd ℂ (f z) (U z) ∧ AnalyticOnNhd ℂ (p z) (U z) ∧
      AnalyticOnNhd ℂ (g z) (U z) ∧ (∀q∈U z,f z q=0→¬f z=ᶠ[𝓝 q]0) ∧
      (∀i,∀x∈(B z).P i,∃j:Bool,((B z).C i).τ=coordL j) ∧ MeasurableSet (E z) ∧ E z⊆closedBall (planeCenter v) R)→
    (∃C:ℝ,0≤C∧∀ᶠz in l,(B z).area W≤ENNReal.ofReal (C*M z))→
    (∀u:ℝ,0<u→∃θ:Θ,∀ᶠz in l,(B z).area (W∩depthRegion (U z) (p z) (h θ z))≤ENNReal.ofReal (u*M z))→
    (∃c>0,∀θ:Θ,∀ᶠz in l,0≤h θ z ∧∀x∈E z∩regularCurve (f z) (U z),h θ z<‖p z x‖→
      ∃y,dist x y≤exp (-(c*D z)) ∧f z y=0 ∧g z y=0∧(∀ᶠu in 𝓝 y,f z u=0→g z u=0→u=y))→
    ∀u:ℝ,0<u→∀ᶠz in l,(B z).area (E z)≤ENNReal.ofReal (u*M z) ∧
      (B z).darg χ (g z) (E z)≤ENNReal.ofReal (u*(M z*D z)):=by
  obtain ⟨R₀,pos,run⟩:=local_paid_tail (u:=0) w v inside code H N a d oldOrder newOrder
  refine ⟨R₀,pos,?_⟩;intro R rp le F P G χ sc hc ι Θ l t A D M U E h
  have result:=run R rp le (noSlots F) (noSlots P) (noSlots G) sc hc (l:=l) t (fun _=>0) A D M U E h
  have whole {b':ℕ} (rows:Rows b' n)(p:MvPolynomial (RawVars 3 n b') ℂ):
      flatFamily (jointPhysical w) rows (noSlots p) 0=flatRead (jointPhysical w) rows p:=funext fun t=>noSlots_read .. 
  dsimp only at result
  rw [whole H F,whole H P,whole (Fin.append H N) G] at result
  exact result
end EAC.ResultI.Weighted15.Divisor16
end
