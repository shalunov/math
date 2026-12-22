module
public import StrictFrozenWedge16
public import StrictPhysicalPhase15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16
variable {n a m q k d:ℕ} {B:Set (Vec k)}
def blockScale (u:Vec a):Vec (n+a+1):=Fin.cons 1 (Fin.append (1:Vec n) u)
def blockLog (u:Vec a):Vec (n+a+1):=Fin.cons 0 (Fin.append (0:Vec n) (fun i=>Complex.log (u i)))
theorem exp_block_scale {u:Vec a} (tu:Torus u):expV (blockLog (n:=n) u)=blockScale u:=by
  funext k;cases k using Fin.cases with
  | zero=>simp [expV,blockLog,blockScale]
  | succ j=>cases j using Fin.addCases with
    | left i=>simp [expV,blockLog,blockScale]
    | right i=>simpa [expV,blockLog,blockScale] using Complex.exp_log (tu i)
theorem block_log_lin (r:Row (n+a+1)) (u:Vec a) (z:blockAct r=0):lin r (blockLog u)=0:=by
  have k(i:Fin a):r (Fin.natAdd n i).succ=0:=congrFun z i
  simp [lin,blockLog,Fin.sum_univ_succ,Fin.sum_univ_add,k]
theorem fixed_active_record (V:HExp q (n+a+1) m) (c:Vec m) (p:Fin m)
    (kill:∀i,c i≠0→blockAct (exponentRow V i-exponentRow V p)=0) (u:Vec a) (tor:Torus u):
    ∃b:ℂ,b≠0∧scaledRecord V c (blockScale u)=b • c:=by
  let l:=blockLog (n:=n) u
  refine ⟨Complex.exp (lin (exponentRow V p) l),Complex.exp_ne_zero _,?_⟩
  funext i
  rw [←exp_block_scale tor,exp_scaled]
  by_cases ci:c i=0
  · simp [ci]
  have eq:=block_log_lin _ u (kill i ci)
  have w:weightForm V i l=lin (exponentRow V p) l:=by
    change lin (exponentRow V i) l=lin (exponentRow V p) l
    apply sub_eq_zero.mp
    simpa only [lin,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,l] using eq
  change c i*Complex.exp (weightForm V i l)=_ * c i;rw [w,mul_comm]
def residualSupport (W:Set (Point (n+a))):Set (Point n):={p|p.1=0∧(0,Fin.append p.2 (1:Vec a))∈W}
theorem block_torus_product (V:HExp q (n+a+1) m) (c:Vec m) (p:Fin m)
    (kill:∀i,c i≠0→blockAct (exponentRow V i-exponentRow V p)=0) (z:Vec n) (u:Vec a):
    (0,Fin.append z u)∈toricSupport V c ↔ (0,z)∈residualSupport (a:=a) (toricSupport V c) ∧Torus u:=by
  classical
  have torpair:Torus (Fin.append z u) ↔ Torus z∧Torus u:=by
    constructor
    · intro t;exact ⟨fun i=>by simpa using t (i.castAdd a),fun i=>by simpa using t (Fin.natAdd n i)⟩
    · rintro ⟨x,y⟩ j;cases j using Fin.addCases with
      | left i=>simpa using x i
      | right i=>simpa using y i
  have torone:Torus (Fin.append z (1:Vec a))↔Torus z:=by
    constructor
    · intro t i;simpa using t (i.castAdd a)
    · intro t k;cases k using Fin.addCases with
      | left i=>simpa using t i
      | right i=>simp
  by_cases tor:Torus u
  · obtain ⟨b,nb,sc⟩:=fixed_active_record V c p kill u tor
    have bn:Torus (blockScale (n:=n) u):=by
      intro j;cases j using Fin.cases with
      | zero=>simp [blockScale]
      | succ i=>cases i using Fin.addCases with
        | left i=>simp [blockScale]
        | right i=>simpa [blockScale] using tor i
    have eq:diagV (blockScale u) (Fin.cons 1 (Fin.append z (1:Vec a)))=Fin.cons 1 (Fin.append z u):=by
      funext j;cases j using Fin.cases with
      | zero=>simp [blockScale,diagV]
      | succ i=>cases i using Fin.addCases <;> simp [blockScale,diagV]
    have test:=support_scale_iff V c _ bn b nb sc (Fin.cons 1 (Fin.append z (1:Vec a)))
    rw [eq] at test
    simp only [toricSupport,residualSupport,Set.mem_setOf_eq,torpair,tor,torone,test,true_and,and_true]
  · simp [toricSupport,residualSupport,torpair,tor]
theorem FrozenBank.active_product {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+a+1)} {p x}
    (C:FrozenBank B (n+a) τ x p L) (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (M:ℕ) (r:Fin a→ℝ) (leading:∀i,Tendsto (fun t:ℝ=>(L t i).re/t^(M+1)) atTop (𝓝 (apex (n:=n) r i)))
    (generic:∀v:Row a,scalarPhase v r=0→v=0) (z:Vec n)(u:Vec a):
    (0,Fin.append z u)∈toricSupport C.data.w C.s ↔ (0,z)∈residualSupport (a:=a) (toricSupport C.data.w C.s) ∧Torus u:=by
  apply block_torus_product _ _ C.pivot
  intro i nz
  exact active_zero _ (transfer_slow C.data C.h τ C.O1 p lim time _ C.pivot C.live C.s C.limit i nz) M r leading generic
end EAC.ResultI.Phase15
end
