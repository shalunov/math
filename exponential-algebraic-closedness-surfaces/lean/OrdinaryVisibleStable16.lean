module
public import OrdinaryActualReturnPath16
public import StrictTameLimits15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.Phase15
open Count Count.HP StrictCone Return14 Tropical Uniform
variable {n m:ℕ}
/-- A visible point of a finite closed polyhedral union is on ONE constituent
having a projected interior. Compact local clipping avoids any properness
assumption on projected sets. -/
theorem visible_piece {I:Type}[Finite I](P:I→Set (Space n))(closed:∀i,IsClosed (P i))(A:Space n→L[ℝ]Space m)
    {x:Space n}(vx:x∈visibleLocus (⋃i,P i) A):∃i,x∈P i ∧ (interior (A '' P i)).Nonempty:=by
  classical
  have near:∀ᶠ y in 𝓝 x,∀i,y∈P i→x∈P i:=by
    apply eventually_all.mpr;intro i;by_cases mem:x∈P i
    · exact .of_forall fun _ _=>mem
    · have hh:∀ᶠ y in 𝓝 x,y∉P i:=(closed i).isOpen_compl.mem_nhds mem
      exact hh.mono fun _ hy z=>False.elim (hy z)
  obtain ⟨ε,ep,mem⟩:=Metric.mem_nhds_iff.mp near
  let Q:=fun i:I=>A '' (P i ∩ closedBall x ε)
  have cq i:IsClosed (Q i):=((isCompact_closedBall x ε).inter_left (closed i)).image A.continuous |>.isClosed
  let J:={i:I//x∈P i}
  obtain ⟨i,hit⟩:=detect_piece (G:=A '' ((⋃i,P i)∩ball x ε)) (fun i:J=>Q i.val) (fun i=>cq i.val) (by
    rintro _ ⟨y,⟨hy,hb⟩,rfl⟩;obtain ⟨i,hi⟩:=mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨i,mem hb i hi⟩,y,⟨hi,ball_subset_closedBall hb⟩,rfl⟩) (vx ε ep)
  exact ⟨i.val,i.property,hit.mono (interior_mono (image_mono inter_subset_left))⟩
theorem normalized_test {f:ℝ→Space n}(hf:unaryCurve f)(G:Set (Space n))(hg:Local.Def G):
    unaryTest (fun t:ℝ=>(Real.log t)⁻¹ • f t∈G):=by
  intro α U x t hx ht
  apply Ruled.plug_curve (f:=fun _:Fin 0→ℝ=>f) hf hx ht (fun z v=>(Real.log (t z))⁻¹ • v∈G)
  apply Local.at_tuple hg;intro i
  change T true (extra U n) (fun a=>(Real.log (t a.1))⁻¹ * Local.readV a.2 i)
  simpa only [one_div] using ttimes (Uniform.div (c 1) (old (tlog ht) n)) (freshV true U n i)
theorem stable_piece {I:Type}[Finite I](P:I→Set (Space n))(closed:∀i,IsClosed (P i))(defn:∀i,Local.Def (P i))
    (A:Space n→L[ℝ]Space m)(f:ℝ→Space n)(hf:unaryCurve f)
    (vis:∀ᶠ t:ℝ in atTop,(Real.log t)⁻¹ • f t∈visibleLocus (⋃i,P i) A):
    ∃i,(interior (A '' P i)).Nonempty ∧ ∀ᶠ t:ℝ in atTop,(Real.log t)⁻¹ • f t∈P i:=by
  classical
  by_contra no
  have bad:∀ᶠt:ℝ in atTop,∀i,(interior (A '' P i)).Nonempty→(Real.log t)⁻¹ • f t∉P i:=by
    apply eventually_all.mpr;intro i;by_cases h:(interior (A '' P i)).Nonempty
    · exact ((tail_decision (P:=fun t:ℝ=>(Real.log t)⁻¹ • f t∈P i) (normalized_test hf (P i) (defn i))).resolve_left (fun e=>no ⟨i,h,e⟩)).mono fun _ h _=>h
    · exact .of_forall fun _ e=>False.elim (h e)
  obtain ⟨t,vt,bt⟩:=(vis.and bad).exists
  obtain ⟨i,wi,ni⟩:=visible_piece P closed A vt
  exact bt i ni wi
end EAC.ResultI.Phase15
end
