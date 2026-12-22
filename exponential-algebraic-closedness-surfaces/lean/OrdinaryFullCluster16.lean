module
public import OrdinaryJointMultiplicity16
public import TropicalActualFan15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)} {B:Rows d n}
def Matching (h:Weighted15.RootChart (chart0 W) (plain B)) (w:WeightCone d) (U:Fin h.m.natDegree→WeightCone n):Prop:=
  (∀a,hinge (probe a ∘ U)=profile h a w) ∧ ∀i,U i∈Trop W ∧ realRows B (U i)=w

theorem full_cluster (m:Model W e) (pos:∀i j,0<B i j) (ih:Fin d)
    (h:Weighted15.RootChart (chart0 W) (plain B)) (C:ℝ) (cp:0<C)
    (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖))
    (v:ℕ→Vec d) (tor:∀t,Torus (v t)) (good:∀t,MvPolynomial.eval (v t) h.D≠0)
    (b:ℕ→ℝ) (bp:∀t,0<b t) (small:Tendsto b atTop (𝓝 0))
    (w:WeightCone d) (gen:w∈genericRates d) (base:Tendsto (fun t=>b t • logvec (v t)) atTop (𝓝 w)):
    ∃Y:ℕ→Fin h.m.natDegree→Vec n,(∀t,FibreData h (v t) (Y t)) ∧
    ∃U, Matching h w U ∧ ∃φ:ℕ→ℕ,StrictMono φ ∧
      ∀i,Tendsto (fun t=>b (φ t) • logvec (Y (φ t) i)) atTop (𝓝 (U i)):=by
  choose Y yi ys cert using (fun t=>observed_fibre h (v t) (good t))
  have data (t):FibreData h (v t) (Y t):=⟨yi t,ys t,cert t⟩
  have fibre (t i):Y t i∈chart0 W ∧ monMap B (Y t i)=v t:=by
    have a: Y t i∈range (Y t):=⟨i,rfl⟩
    rw [ys] at a
    exact ⟨a.1,(funext fun j=>(eval_plain B pos _ j).symm).trans a.2⟩
  have live (t i):Torus (Y t i):=tor_of_plain pos ih _ ((congrFun (fibre t i).2 ih) ▸ tor t ih)
  choose p pW pY using (fun a:ℕ×Fin h.m.natDegree=>(chart0_trace m (live a.1 a.2)).1 (fibre a.1 a.2).1)
  have rm:=isBounded_range_of_tendsto _ (small.add base.norm)
  obtain ⟨M,bound⟩:=rm.exists_norm_le
  let G:=fun (t:ℕ) (i:Fin h.m.natDegree)=>b t • logvec (Y t i)
  have mp (t):b t+‖b t • logvec (v t)‖≤M:=le_trans (Real.le_norm_self _) (bound _ ⟨t,rfl⟩)
  have gd (t):G t∈closedBall 0 (C*M):=by
    rw [mem_closedBall_zero_iff];apply (pi_norm_le_iff_of_nonneg (mul_nonneg cp.le ((bp 0).le.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (mp 0))))).mpr
    intro i
    have gb:=proper _ (pW (t,i));rw [pY (t,i),(fibre t i).2] at gb
    have bnd:=mp t;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (bp t)] at bnd
    change ‖b t • logvec (Y t i)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (bp t)]
    calc
      _ ≤ b t*(C*(1+‖logvec (v t)‖)):=mul_le_mul_of_nonneg_left gb (bp t).le
      _ = C*(b t+b t*‖logvec (v t)‖):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left bnd cp.le
  obtain ⟨U,_,φ,mono,lim⟩:=(isCompact_closedBall _ _).tendsto_subseq gd
  have each (i):Tendsto (fun t=>b (φ t) • logvec (Y (φ t) i)) atTop (𝓝 (U i)):=(tendsto_pi_nhds.mp lim) i
  have small':=small.comp mono.tendsto_atTop;have base':=base.comp mono.tendsto_atTop
  refine ⟨Y,data,U,⟨matching_profile h (v∘φ) (fun _=>tor _) (b∘φ) (fun _=>bp _) small' w gen base' (Y∘φ) (fun _=>data _) (fun _=>live _) U each,?_⟩,φ,mono,each⟩
  intro i
  refine ⟨log_limit (fun t=>p (φ t,i)) (fun _=>pW _) (fun _=>m.closed.1 _ (pW _)) (b∘φ) (fun _=>bp _) small' _ (by simpa only [pY,Function.comp_apply] using each i),?_⟩
  apply tendsto_nhds_unique ((realRows B).continuous_of_finiteDimensional.continuousAt.tendsto.comp (each i))
  simpa only [Function.comp_def,map_smul,←log_mon B (live _ _),(fibre _ _).2] using base'
end EAC.ResultI.StrictCone.Newton16
end
