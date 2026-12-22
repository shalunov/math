module
public import StrictInitialIncidence16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {n m q k d:ℕ} {B:Set (Vec k)}
theorem ray_zero_mul (V:HExp q (n+1) m) (c:Vec m) (u:Space n):
    scaledRecord V (scaledRecord V c (faceDir u 0)) (faceDir (-u) 0)=c:=by
  funext i;rw [face_scaled,face_scaled]
  have ne:costDir V (-u) i= -costDir V u i:=by simp only [costDir,←qrow_apply,map_neg]
  rw [ne,mul_assoc,←Complex.ofReal_mul,←Real.exp_add];simp
theorem scale_iff_complete (V:HExp q (n+1) m) (c:Vec m) (u:Space n):
    incidenceComplete V (scaledRecord V c (faceDir u 0)) ↔ incidenceComplete V c:=by
  refine ⟨fun h=>?_,fun h=>scaled_complete V c h _ (fun _=>Complex.exp_ne_zero _)⟩
  rw [←ray_zero_mul V c u];exact scaled_complete _ _ h _ (fun _=>Complex.exp_ne_zero _)
theorem support_translate_trop (V:HExp q (n+1) m) (c:Vec m) (D:Vec (n+1)) (nd:∀i,D i≠0) (one:D 0=1):
    Trop (toricSupport V c)⊆Trop (toricSupport V (scaledRecord V c D)):=by
  intro w trop h a ai coeff cn rel
  let d:Vec n:=fun i=>D i.succ
  have dn (i):d i≠0:=nd _
  refine trop h a ai (fun i=>coeff i*chi (a i) d) (fun i=>mul_ne_zero (cn i) (mon_torus (fun _:Fin 1=>a i) dn 0)) ?_
  intro p hp
  let y:Vec n:=fun i=>d i*p.2 i
  have e:diagV D (Fin.cons 1 p.2)=Fin.cons 1 y:=by funext j;exact Fin.cases (by simp [diagV,one]) (fun _=>rfl) j
  have hsup:Fin.cons 1 y∈HSupport V (scaledRecord V c D):=e ▸ (scaled_support V c D nd _).mpr hp.2.2
  have total:=rel (0,y) ⟨rfl,fun i=>mul_ne_zero (dn i) (hp.2.1 i),hsup⟩
  have mul (i):chi (a i) y=chi (a i) d*chi (a i) p.2:=by simp [chi,y,mul_zpow,Finset.prod_mul_distrib]
  simpa only [mul,mul_assoc] using total
theorem FrozenBank.residue_ne {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (i:Fin C.data.m): (if C.data.A i=0 then (0:ℂ) else C.unit i x)≠0 ↔C.data.A i≠0:=by
  classical
  by_cases eq:C.data.A i=0
  · simp [eq]
  · simp [eq,(C.O1.2 i eq).2.1]
def FrozenBank.residue {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (i:Fin C.data.m):ℂ:=by classical exact if C.data.A i=0 then 0 else C.unit i x
theorem FrozenBank.initial_restrict {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (w:Fin n→ℚ):C.initial w=inCoeff C.residue (fun i=>(C.order i:ℝ)+costDir C.data.w (fun i=>(w i:ℝ)) i):=by
  classical
  let f:=fun i:Fin C.data.m=>(C.order i:ℝ)+costDir C.data.w (fun i=>(w i:ℝ)) i
  have eq (i):f i=(C.valueAt w i:ℝ):=by simp [f,costDir,qaxis,tailWeight,FrozenBank.valueAt,qvalue]
  have rn (i):C.residue i≠0↔C.data.A i≠0:=C.residue_ne i
  have h (i):low C.residue f i ↔ C.data.A i≠0 ∧∀j,C.data.A j≠0 →C.valueAt w i≤C.valueAt w j:=by
    simp only [low,rn,eq,Rat.cast_le]
  funext i;by_cases hi:low C.residue f i
  · have live:=(h i).mp hi
    change (if _ then C.unit i x else 0)=(if low C.residue f i then C.residue i else 0)
    rw [if_pos live,if_pos hi];simp [residue,live.1]
  · change (if _ then C.unit i x else 0)=(if low C.residue f i then C.residue i else 0)
    rw [if_neg (mt (h i).mpr hi),if_neg hi]
theorem FrozenBank.translate_scaled {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (w:Fin n→ℚ) (δ:Space n):
    C.translateRecord w δ=scaledRecord C.data.w (C.initial w) (faceDir δ 0):=by
  funext i;rw [face_scaled];simp [translateRecord,rayTime,costDir]
end EAC.ResultI.Phase15
end
