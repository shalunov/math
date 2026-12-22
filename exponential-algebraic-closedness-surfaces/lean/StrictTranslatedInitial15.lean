module
public import StrictInitialRatios15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone.Freeze15
variable {n k a d:ℕ} {B:Set (Vec k)} {J:Type} [Fintype J]
def qvalue (q:Row (n+1)) (w:Fin n→ℚ):ℚ:=∑j,(q j.succ:ℚ)*w j
theorem qvalue_sub (h q:Row (n+1)) (w:Fin n→ℚ):qvalue (h-q) w=qvalue h w-qvalue q w:=by simp [qvalue,sub_mul,Finset.sum_sub_distrib]
theorem qaxis_sub (h q:Row (n+1)) (x:Space n):qaxis (tailWeight (h-q)) x=qaxis (tailWeight h) x-qaxis (tailWeight q) x:=by
  simp [qaxis,tailWeight,sub_mul,Finset.sum_sub_distrib]
namespace FrozenBank
variable {L:ℝ→Vec (n+1)} {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {x p}
def valueAt (C:FrozenBank B n τ x p L) (w:Fin n→ℚ) (i:Fin C.data.m):ℚ:=(C.order i:ℚ)+qvalue (exponentRow C.data.w i) w
/-- The Chow initial keeps precisely the live positions of minimal valuation,
with the actual leading complex coefficient at the frozen center. -/
def initial (C:FrozenBank B n τ x p L) (w:Fin n→ℚ) (i:Fin C.data.m):ℂ:=by
  classical
  exact if C.data.A i≠0 ∧∀j,C.data.A j≠0→C.valueAt w i≤C.valueAt w j then C.unit i x else 0
def translateRecord (C:FrozenBank B n τ x p L) (w:Fin n→ℚ) (δ:Space n) (i:Fin C.data.m):ℂ:=
  C.initial w i*(Real.exp (-qaxis (tailWeight (exponentRow C.data.w i)) δ):ℂ)
theorem never_survives (C:FrozenBank B n τ x p L) (i:Fin C.data.m) (zero:C.data.A i=0):C.s i=0:=by
  have l:=tendsto_pi_nhds.mp C.limit i
  simp only [ratio,exp_scaled,ChowData.coeffs,zero,map_zero,zero_div,zero_mul] at l
  exact tendsto_nhds_unique l tendsto_const_nhds
theorem translate_normalize (C:FrozenBank B n τ x p L) (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (w:Fin n→ℚ) (δ:Space n) (real:∀i,C.s i≠0→∀ᶠ t in atTop,(lin (C.diff i) (L t)).im=0)
    (keep:∀i,C.data.A i≠0→C.s i≠0→qvalue (C.diff i) w= -(C.slope i:ℚ) ∧
      Tendsto (fun t=>scalarPhase (C.diff i) (fun j=>(L t j).re)-(C.slope i:ℝ)*Real.log t) atTop (𝓝 (-qaxis (tailWeight (C.diff i)) δ)))
    (lose:∀i,C.data.A i≠0→C.s i=0→ -(C.slope i:ℚ)<qvalue (C.diff i) w):
    C.s=ratio (C.translateRecord w δ) C.pivot:=by
  classical
  have sub (i):C.valueAt w i-C.valueAt w C.pivot=(C.slope i:ℚ)+qvalue (C.diff i) w:=by
    unfold valueAt slope diff;rw [qvalue_sub,Int.cast_sub];ring
  have win (i) (nz:C.data.A i≠0) (h:C.s i≠0):C.valueAt w i=C.valueAt w C.pivot:=by
    have eq:=(keep i nz h).1;linarith [sub i]
  have lose' (i) (nz:C.data.A i≠0) (h:C.s i=0):C.valueAt w C.pivot<C.valueAt w i:=by
    linarith [lose i nz h,sub i]
  have least (i) (nz:C.data.A i≠0):C.valueAt w C.pivot≤C.valueAt w i:=by
    by_cases dead:C.s i=0
    · exact (lose' i nz dead).le
    · exact (win i nz dead).ge
  have jp:C.initial w C.pivot=C.unit C.pivot x:=if_pos ⟨C.live,least⟩
  funext i
  unfold ratio translateRecord
  rw [jp]
  by_cases nz:C.data.A i=0
  · rw [C.never_survives i nz,show C.initial w i=0 from if_neg (fun h=>h.1 nz),zero_mul,zero_div]
  by_cases dead:C.s i=0
  · have larger:=lose' i nz dead
    rw [dead,show C.initial w i=0 from if_neg (fun h=>larger.not_ge (h.2 C.pivot C.live)),zero_mul,zero_div]
  have init:C.initial w i=C.unit i x:=if_pos ⟨nz,fun j jn=>by rw [win i nz dead];exact least j jn⟩
  rw [init,mul_div_mul_comm,←Complex.ofReal_div,←Real.exp_sub,C.unit_value lim time i nz (real i dead) (keep i nz dead).2]
  have eq:qaxis (tailWeight (C.diff i)) δ = _ :=qaxis_sub (exponentRow C.data.w i) (exponentRow C.data.w C.pivot) δ
  rw [eq];congr 3;ring
end FrozenBank

/-- Actual whole-tail complex limiting vectors of EVERY frozen projective bank
are normalized initials at ONE rational valued weight, translated by ONE real
torus element. The equality is literal coordinatewise equality, not equality of
supports or agreement only after choosing a further parameter subsequence. -/
theorem translated_initial {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {x p} (F:ℝ→Vec n) (g:ℝ→Vec a)
    (C:J→FrozenBank B (n+a) τ x p (fun t=>pulse (F t) (g t))) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (M:ℕ) (r:Space a)
    (lead:∀i,Tendsto (fun t:ℝ=>(pulse (F t) (g t) i).re/t^(M+1)) atTop (𝓝 (apex (n:=n) r i)))
    (generic:∀q:Row a,scalarPhase q r=0→q=0)
    (P:Tropical.Cell (Space (n+a))) (rat:rationalCell P) (v:ℝ→Space (n+a))
    (mem:∀ᶠt in atTop,v t∈P.carrier) (eq:∀ᶠ t in atTop,(fun j=>(pulse (F t) (g t) j).re)=negHead (Real.log t • v t)):
    ∃w:Fin (n+a)→ℚ,(fun i=>(w i:ℝ))∈P.carrier ∧∃δ:Space (n+a),∀e,(C e).s=ratio ((C e).translateRecord w δ) (C e).pivot:=by
  obtain ⟨w,hit,δ,prof⟩:=initial_weights P rat v mem _ eq C lim time
  exact ⟨w,hit,δ,fun e=>(C e).translate_normalize lim time w δ
    (fun i s=>.of_forall ((C e).pulse_survivor lim time M r lead generic i s))
    (fun i nz=>(prof e i nz).1) (fun i nz=>(prof e i nz).2)⟩
end EAC.ResultI.Phase15
end
