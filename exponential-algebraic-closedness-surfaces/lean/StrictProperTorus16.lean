module
public import StrictToricEquations16
@[expose] public section
noncomputable section
open Set Filter Topology OnePoint
open scoped Classical
namespace EAC.ResultI.Toric16
open Return14
variable {n:ℕ} {W V:Set (Point n)} {R:Point n→Prop}

theorem torus_dense {Y:Set (Vec n)} (pr:ClosedPrime Y) {v:Vec n} (vY:v∈Y) (vt:Torus v) :
    Y⊆closure {z∈Y|Torus z} := by
  letI : (coordIdeal Y).IsPrime:=coordPrime Y pr
  let f:=∏i,variableAt Y i
  have nf:f≠0:=by
    intro no
    have e:=congrArg (atPoint Y v vY) no
    change atPoint Y v vY (∏i,variableAt Y i)=atPoint Y v vY 0 at e
    rw [map_prod,map_zero] at e;simp only [atPoint_var] at e
    exact (Finset.prod_ne_zero_iff.mpr (fun i _=>vt i)) e
  intro x hx
  obtain ⟨ω,live,lim⟩:=Normal14.affine_dense (atPoint Y x hx) f nf
  let u:ℕ→Vec n:=fun k i=>ω k (variableAt Y i)
  have inc (k):u k ∈ {z∈Y|Torus z}:=by
    refine ⟨coord_place_actual _ pr _,?_⟩
    have h:=live k
    change ω k (∏i,variableAt Y i)≠0 at h
    rw [map_prod] at h
    exact fun i=>Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  apply mem_closure_of_tendsto (f:=u) (b:=(Ultrafilter.of (atTop:Filter ℕ):Filter ℕ)) _ (Eventually.of_forall inc)
  exact tendsto_pi_nhds.mpr fun i=>atPoint_var Y x hx i ▸ lim (variableAt Y i)

theorem euclidean_equals_algebraic (fiber:FiberModel V R W) (s:Fin n→Bool):
    closure (locus W s)=chartVar W s := by
  refine le_antisymm (closure_minimal to_hull (hull_closed _)) ?_
  obtain ⟨w,hw⟩:=fiber.irred.1
  have live:flip s w.2∈locus W s:=⟨_,⟨w,hw,rfl⟩,rfl⟩
  have den:=torus_dense (chart_prime fiber s) (to_hull live) (torus_locus fiber.closed s live)
  exact den.trans (closure_mono (fun z hz=>(actual_trace fiber s hz.2).mp hz.1))

theorem affine_charts (fiber:FiberModel V R W) (s:Fin n→Bool):
    cubeChart s ⁻¹' compactify (Prod.snd '' W)=chartVar W s := by
  rw [chart_eq s (by rintro _ ⟨w,hw,rfl⟩;exact fiber.closed.1 _ hw)]
  exact euclidean_equals_algebraic fiber s

def atInf (x:Line):Bool:=decide (x=∞)
def affineValue (x:Line):ℂ:=x.elim 0 id

theorem chart_cover_point (z:Fin n→Line):
    cubeChart (fun i=>atInf (z i)) (fun i=>affineValue (z i))=z := by
  funext i;change chart (atInf (z i)) (affineValue (z i))=z i;cases z i using OnePoint.rec with
  | infty=>simp [chart,atInf,affineValue,swap_zero]
  | coe w=>simp [chart,atInf,affineValue]

def openTorus : Set (Fin n→Line) := {x|∀i,x i≠∞ ∧ x i≠(↑(0:ℂ):Line)}
theorem open_torus : IsOpen (openTorus (n:=n)) := by
  have eq:openTorus (n:=n)=⋂i, (fun w:Fin n→Line=>w i) ⁻¹' ({∞,(↑(0:ℂ):Line)}:Set Line)ᶜ := by
    ext z;simp [openTorus,not_or]
  rw [eq];apply isOpen_iInter_of_finite;intro i
  exact ((Set.toFinite _).isClosed.isOpen_compl).preimage (continuous_apply _)

theorem compact_torus_exact (fiber:FiberModel V R W) :
    compactify (Prod.snd '' W) ∩ openTorus = embed '' (Prod.snd '' W) := by
  ext z;constructor
  · rintro ⟨hz,ht⟩
    let x:Vec n:=fun i=>affineValue (z i)
    have h0 (i):atInf (z i)=false:=by simp [atInf,(ht i).1]
    have eq:embed x=z:=by
      have h:=chart_cover_point z
      simp only [h0] at h;exact h
    have tx:Torus x:=by
      intro i no
      apply (ht i).2;rw [←eq];change (↑(x i):Line)=_;rw [no]
    let s:=fun _:Fin n=>false
    have em:cubeChart s x=embed x:=rfl
    have hx:x∈chartVar W s:=(affine_charts fiber s) ▸ (show cubeChart s x∈compactify (Prod.snd '' W) from em.symm ▸ eq.symm ▸ hz)
    obtain ⟨u,hu,e⟩:=(actual_trace fiber s tx).mp hx
    have ux:u=x:=e
    exact ⟨x,ux ▸ hu,eq⟩
  rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨subset_closure ⟨_,⟨w,hw,rfl⟩,rfl⟩,fun i=>⟨OnePoint.coe_ne_infty _,fun e=>fiber.closed.1 _ hw i (OnePoint.coe_injective e)⟩⟩

/-- A compact algebraic model with the original torus fibre as its dense
open trace, and with algebraically irreducible affine charts covering every
point including the points at infinity. No smoothness is postulated. -/
theorem proper_model (fiber:FiberModel V R W):
    ∃C:Set (Fin n→Line),IsCompact C ∧ closure (embed '' (Prod.snd '' W))=C ∧
      C∩openTorus=embed '' (Prod.snd '' W) ∧ IsOpen (openTorus (n:=n)) ∧
      (∀s:Fin n→Bool,ClosedPrime (cubeChart s ⁻¹' C)) ∧
      (∀z∈C,∃s:Fin n→Bool,∃u∈chartVar W s,cubeChart s u=z) := by
  refine ⟨_,compactify_compact _,rfl,compact_torus_exact fiber,open_torus,?_,?_⟩
  · intro s;rw [affine_charts fiber s];exact chart_prime fiber s
  intro z hz;let s:=fun i=>atInf (z i);let u:=fun i=>affineValue (z i)
  have eq:cubeChart s u=z:=chart_cover_point z
  exact ⟨s,u,(affine_charts fiber s) ▸ (show cubeChart s u∈compactify (Prod.snd '' W) from eq.symm ▸ hz),eq⟩

end EAC.ResultI.Toric16
end
