module
public import OrdinaryVisibleLevel16
public import OrdinaryVisibleSelection16
public import OrdinaryValuedCells16
public import ECCountCenterVisible16
public import StrictPhysicalScores15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Count.HP Count.HP.Geo Return14 Freeze15 Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
structure OrdinaryPath (C:CoordinatesAt F b)(Γ:Set (WeightCone (n-B.h))) where
  nk:∀x,C.N x∈C.read.ker
  K:ℝ
  pos:0<K
  cells:Cells (n-B.h)
  exactCells:∀l:ℝ,0<l→∀x,cells.contains l x ↔ x∈Tropical.scale l Γ
  g:ℝ→WeightCone 2
  tame:unaryCurve g
  checked:
    let D:=Correction.mk L.m L.pos K C.v C.anchor F.S (fun j=>(C.e j).val) cells
    ∀ᶠ t:ℝ in atTop,inBox (g t) ∧ D.level t (g t) ((L.physical∘C.G) (D.arg t (g t))) ∧
      realVector (addMap F.S ((L.physical∘C.G) (D.arg t (g t))))∈Tropical.scale (Real.log t) (canonicalVisible Γ C.N C.read.ker nk)
  near:Tendsto (fun t=>pathArg L.m K C.v t (g t)) atTop (𝓝 (center C.v))
  projected:ℝ→Vec (n-B.h)
  actual:projected=ᶠ[atTop]fun t=>addMap F.S ((L.physical∘C.G) (pathArg L.m K C.v t (g t)))
  im:unaryCurve (fun t i=>(projected t i).im)
  realC:ℝ→WeightCone (n-B.h)
  real_eq:realC=ᶠ[atTop]fun t=>realVector (projected t)
  real_tame:unaryCurve realC
theorem CoordinatesAt.actual_path (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b))
    (coded:CodedPuncturedAt (L.physical∘C.G) (center C.v)){Γ:Set (WeightCone (n-B.h))}
    (reach:VisibleReach Γ C.anchor C.N C.read.ker)(cells:Cells (n-B.h))
    (eq:∀l:ℝ,0<l→∀x,cells.contains l x ↔ x∈Tropical.scale l Γ):
    Nonempty (OrdinaryPath C Γ):=by
  obtain ⟨nk,_,sub,visible⟩:=reach
  let S:=canonicalVisible Γ C.N C.read.ker nk
  have gd:=canonical_visible_form (cells.encoded_def eq) C.N C.read.ker nk
  obtain ⟨K,kp,feas⟩:=C.feasible_visible an sub visible cells eq
  let D:=Correction.mk L.m L.pos K C.v C.anchor F.S (fun j=>(C.e j).val) cells
  obtain ⟨g,cg,bound,near⟩:=D.select_visible coded gd feas
  have gb:∀ᶠ t:ℝ in atTop,inBox (g t):=bound.mono fun _ h=>h.1
  obtain ⟨A,phys,ims⟩:=D.lift coded g cg gb F.S
  let h:=fun z:Vec 3=>fun i:Fin (n-B.h)=>Complex.I*addMap F.S ((L.physical∘C.G) z) i
  have hc:CodedPuncturedAt h (center D.b):=coded_transform coded (fun _ y=>fun i=>Complex.I*addMap F.S y i)
    (fun _ yf i=>(Count.Expr.const _).mul (add_terms F.S yf i))
  let Daux:=Correction.mk L.m L.pos K C.v C.anchor (1:Rows (n-B.h) (n-B.h)) (fun j=>(C.e j).val) cells
  obtain ⟨T,te,tr⟩:=Daux.lift hc g cg gb (1:Rows (n-B.h) (n-B.h))
  refine ⟨⟨nk,K,kp,cells,eq,g,cg,bound,near,A,phys,ims,fun t i=>(T t i).im,?_,tr⟩⟩
  filter_upwards [phys,te] with t atA atT
  funext i;rw [atT,atA,add_one];change (Complex.I * _).im=_;simp [Complex.mul_im,realVector,Daux,D,Correction.arg]
end EAC.ResultI.StrictCone.OrdLift16
end
