module
public import StrictChartBox15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount StrictCone Normal14
variable {d n m:ℕ}
def ComplexCode (A:Set (Vec d × Vec n)) :=
  ∀{α:Type} {U:Set (α→ℂ)} {z:α→Vec d} {y:α→Vec n},
    (∀j,Expr false U (fun t=>z t j)) → (∀i,Expr false U (fun t=>y t i)) → Form false U (fun t=>(z t,y t)∈A)
def CodedPuncturedAt (f:Vec (d+1)→Vec n) (z₀:Vec (d+1)):Prop:=
  ∃A:Set (Vec (d+1)×Vec n),ComplexCode A ∧∀ᶠ z in 𝓝 z₀,z 0≠0→∀y,((z,y)∈A ↔ y=f z)

theorem read_cont (c:Vec m) (δ:ℝ):Continuous (boxRead c δ):=by
  apply continuous_pi;intro i
  exact continuous_const.add (continuous_const.mul ((continuous_apply i).comp code_cont))

theorem bi_write (c:Vec (d+n)) {δ:ℝ} (hd:0<δ) (z:Vec d) (y:Vec n):
    bIn c δ (boxWrite c δ (Fin.append z y))=z:=by
  funext i;unfold bIn;rw [read_write c hd,Fin.append_left]
theorem yi_write (c:Vec (d+n)) {δ:ℝ} (hd:0<δ) (z:Vec d) (y:Vec n):
    yIn c δ (boxWrite c δ (Fin.append z y))=y:=by
  funext i;unfold yIn;rw [read_write c hd,Fin.append_right]

theorem simple_chart_code (f:Vec (d+1)→Vec n) (z₀:Vec (d+1)) (af:AnalyticAt ℂ f z₀)
    (P:Fin n→Polynomial (BP (d+1)))
    (roots:∀ᶠ z in 𝓝 z₀,z 0≠0→∀i,height (P i) (z,f z i)=0 ∧height (P i).derivative (z,f z i)≠0):
    CodedPuncturedAt f z₀:=by
  classical
  obtain ⟨r,rp,ball⟩:=Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and roots)
  let δ:=r/4
  have dp:0<δ:=by dsimp [δ]; positivity
  let c:Vec ((d+1)+n):=Fin.append z₀ (f z₀)
  let Z:=cands P c δ
  let β:Z→Vec (d+1):=fun u=>bIn c δ u.val
  let g:Fin n→Z→ℂ:=fun i u=>yIn c δ u.val i
  let h:Fin n→Z→ℂ:=fun i u=>f (β u) i
  have ins (u:Z):dist (β u) z₀<r:=by
    apply (dist_pi_lt_iff rp).mpr;intro i
    have e:=read_dist c dp u.property.1 (Fin.castAdd n i)
    change dist (β u i) (Fin.append z₀ (f z₀) (i.castAdd n))≤2*δ at e
    rw [Fin.append_left] at e
    dsimp [δ] at e;linarith
  have val (u:Z):AnalyticAt ℂ f (β u) ∧∀i,height (P i) (β u,h i u)=0 ∧height (P i).derivative (β u,h i u)≠0:=
    ⟨(ball (ins u)).1,(ball (ins u)).2 u.property.2.1⟩
  have bc:Continuous β:=by
    apply continuous_pi;intro i;exact ((continuous_apply (i.castAdd n)).comp (read_cont c δ)).comp continuous_subtype_val
  have gc (i):Continuous (g i):=((continuous_apply (Fin.natAdd (d+1) i)).comp (read_cont c δ)).comp continuous_subtype_val
  have hc (i):Continuous (h i):=continuous_iff_continuousAt.mpr fun u=>
    (continuous_apply i).continuousAt.comp ((val u).1.continuousAt.comp bc.continuousAt)
  have reg (i) (u:Z) (_:g i u=h i u):AnalyticAt ℂ (height (P i)) (β u,h i u) ∧
      ∃a:ℂ,a≠0 ∧HasDerivAt (fun t=>height (P i) (β u,t)) a (h i u):=by
    refine ⟨analytic_height _ _,height (P i).derivative (β u,h i u),(val u).2 i |>.2,?_⟩
    simpa only [Normal14.height,spec,Polynomial.derivative_map] using (spec (P i) (β u)).hasDerivAt (h i u)
  let A:=Subtype.val '' (Set.ofPred (fun u:Z=>∀i,g i u=h i u))
  have : NeZero (((d+1)+n)+((d+1)+n)):=⟨by omega⟩
  have form: Format false (fun _:Fin 0→ℝ=>A):=coded_sheet (cands_format P c δ) (fun _=>0)
    (fun _ mem=>mem.1) β g h (fun i=>height (P i)) bc gc hc (fun i u=>u.property.2.2 i)
    (fun i u=>(val u).2 i |>.1) reg
  let S:Set (Vec (d+1) × Vec n):={w|boxWrite c δ (Fin.append w.1 w.2)∈A}
  refine ⟨S,?_,?_⟩
  · intro α U z y zf yf
    apply evalFormat form (x:=fun _ _=>0) (fun j=>Fin.elim0 j)
    apply write_form;intro j;cases j using Fin.addCases with
    | left j=>simpa only [Fin.append_left] using zf j
    | right j=>simpa only [Fin.append_right] using yf j
  have near:∀ᶠ z in 𝓝 z₀,dist z z₀<δ ∧dist (f z) (f z₀)<δ:=
    (show ∀ᶠ z in 𝓝 z₀,dist z z₀<δ from Metric.ball_mem_nhds _ dp).and (af.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ dp))
  filter_upwards [near,roots] with z zz rt zn y
  constructor
  · rintro ⟨u,eq,eu⟩
    have bu:β u=z:=by change bIn c δ u.val=z;rw [eu,bi_write c dp]
    have gu:(fun i=>g i u)=y:=by change yIn c δ u.val=y;rw [eu,yi_write c dp]
    rw [←gu,←bu];exact funext eq
  · rintro rfl
    let u:=boxWrite c δ (Fin.append z (f z))
    have bx:inBox u:=by
      apply write_box c _ dp;intro j;cases j using Fin.addCases with
      | left j=>simpa only [c,Fin.append_left] using ((dist_pi_lt_iff dp).mp zz.1 j).le
      | right j=>simpa only [c,Fin.append_right] using ((dist_pi_lt_iff dp).mp zz.2 j).le
    have bz:bIn c δ u=z:=bi_write c dp _ _
    have yz:yIn c δ u=f z:=yi_write c dp _ _
    have mem:u∈Z:=by
      refine ⟨bx,?_,?_⟩
      · rwa [bz]
      · intro i;rw [bz,yz];exact (rt zn i).1
    refine ⟨⟨u,mem⟩,?_,rfl⟩
    intro i;change yIn c δ u i=f (bIn c δ u) i;rw [bz,yz]
end EAC.ResultI.Phase15
end
