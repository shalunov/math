module
public import ECCountLogMultiplicity16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP HP.Uniform StrictCone Return14 Toric16 Normal14
variable {d n:ℕ}
def rawPhase (B:Rows d n)(y:Vec n):Vec d:=fun j=>lin (B j) (fun i=>Complex.log (y i))
def branchKey (B:Rows d n)(y:Vec n):Row d:=fun j=>winding (rawPhase B y j)
theorem raw_exp (B:Rows d n){y:Vec n}(tor:Torus y)(j:Fin d):
    Complex.exp (rawPhase B y j)=monMap B y j:=by
  rw [rawPhase,←chi_expo]
  exact congrArg (chi (B j)) (funext fun i=>Complex.exp_log (tor i))
theorem key_equation (B:Rows d n){y:Vec n}(tor:Torus y)(j:Fin d):
    rawPhase B y j=Complex.log (monMap B y j)+(branchKey B y j:ℂ)*turn:=by
  simpa only [branchKey,raw_exp B tor] using log_period (rawPhase B y j)
def inputBank (B:Rows d n)(c:Vec d):LogSlots d n→ℝ:=
  Sum.elim (fun ji=>(B ji.1 ji.2:ℝ)) (Sum.elim (fun j=>(c j).re) (fun j=>(c j).im))
theorem input_spec (A:Set (Point n))(a:Vec n)(B:Rows d n)(c:Vec d)(y:Vec n):
    y∈logSlice A a (inputBank B c) ↔(a,y)∈A ∧rawPhase B y=c:=by
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right;intro _
  rw [funext_iff];apply forall_congr';intro i
  simp [inputBank,rawPhase,lin,Complex.re_add_im]

theorem effective_angle_count {A:Set (Point n)}(cl:ClosedG A)(d:ℕ):
    ∃K:ℕ,0<K ∧∀(B:Rows d n)(u:Vec d),
      {y:Vec n|(0,y)∈A ∧monMap B y=u}.Finite→∀s:Finset (Vec n),
      (∀y∈s,(0,y)∈A ∧monMap B y=u)→s.card≤K*(s.image (branchKey B)).card:=by
  classical
  obtain ⟨K,upper⟩:=uniform_log_multiplicity A cl 0 d
  refine ⟨K+1,by omega,fun B u fin s sub=>?_⟩
  apply Finset.card_le_mul_card_image
  intro k _
  let c:Vec d:=fun j=>Complex.log (u j)+(k j:ℂ)*turn
  let F:=logSlice A 0 (inputBank B c)
  by_cases mem:∃y∈s,branchKey B y=k
  · obtain ⟨p,ps,pk⟩:=mem
    have pc:rawPhase B p=c:=funext (fun j=>by rw [key_equation B (cl.1 _ (sub _ ps).1),pk,(sub _ ps).2])
    have finite:F.Finite:=fin.subset (by
      intro y h
      obtain ⟨ya,ry⟩:=(input_spec ..).1 h
      refine ⟨ya,funext fun j=>?_⟩
      rw [←raw_exp B (cl.1 _ ya),ry,←pc,raw_exp B (cl.1 _ (sub _ ps).1),(sub _ ps).2])
    apply (upper (inputBank B c) finite _ ?_).trans (Nat.le_succ K)
    intro y hy;obtain ⟨ys,ky⟩:=Finset.mem_filter.mp hy
    exact (input_spec ..).mpr ⟨(sub _ ys).1,funext (fun j=>by rw [key_equation B (cl.1 _ (sub _ ys).1),ky,(sub _ ys).2])⟩
  · have empty:s.filter (fun y=>branchKey B y=k)=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun y h=>mem ⟨y,(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩)
    simp [empty]
end EAC.ResultI.Phase15
end
