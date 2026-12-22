module
public import OrdinaryPhysicalBanks16
public import StrictSimultaneousPhase15
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Count.HP Return14 Phase15 Freeze15 Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
theorem ResidualFrame.outside_rows (F:ResidualFrame L B)(q:Row (n-B.h))(nq:q≠0):q ᵥ* F.S∈outside B:=by
  change ∃i∉B.I,((q ᵥ* F.S) ᵥ* B.D) i≠0
  by_contra! all
  have zz:(q ᵥ* F.S) ᵥ* B.remLift=0:=by
    funext i;exact all _ (B.remEnum i).property
  apply nq
  calc q=(q ᵥ* F.S) ᵥ* F.R:=by rw [vecMul_vecMul,F.blocks.1,vecMul_one]
       _=0:=by rw [ResidualFrame.R,←vecMul_vecMul,zz,zero_vecMul]
def phaseRows (k:ℕ):Rows (k+1) k:=Fin.cons 0 (1:Rows k k)
@[simp] theorem phaseRows_zero {k:ℕ}(i:Fin k):phaseRows k 0 i=0:=rfl
@[simp] theorem phaseRows_succ {k:ℕ}(j i:Fin k):phaseRows k j.succ i=(1:Rows k k) j i:=rfl
theorem phaseRows_tail {k:ℕ}(q:Row (k+1)):q ᵥ* phaseRows k=Fin.tail q:=by
  funext i;change ∑j,q j*(phaseRows k j i)=q i.succ
  simp [Fin.sum_univ_succ,Matrix.one_apply,mul_ite]
theorem phase_diag {k:ℕ}(z v:Tor k):Phase15.scale (toQuot (phaseRows k) z-toQuot (phaseRows k) v)=Fin.cons 1 (Phase15.scale (z-v)):=by
  funext i;cases i using Fin.cases with
  | zero=>simp [toQuot,Phase15.scale,circleVal]
  | succ i=>simp [toQuot,Phase15.scale,Matrix.one_apply,ite_smul]
namespace OrdinaryPath
variable (T:OrdinaryPath C Γ)
def physicalAt(t:ℝ):Vec (n-B.h):=addMap F.S (L.physical (C.G (T.arc t)))
theorem poles (j:{q:Row n//q∈outside B}→ℕ)
    (o2:∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h):
    ∀q:Row (n-B.h),q≠0→∃j:ℕ,∃c:ℂ,c≠0 ∧ Tendsto (fun t:ℝ=>lin q (T.projected t)/(t:ℂ)^(j+1)) atTop (𝓝 c):=by
  have h:=pole_from_rows (L.physical∘C.G) F.S (center C.v) T.arc T.near T.clock (fun q nq=>⟨j ⟨_,F.outside_rows q nq⟩,o2 ⟨_,F.outside_rows q nq⟩⟩)
  intro q nq;obtain ⟨i,c,nz,tend⟩:=h q nq
  exact ⟨i,c,nz,tend.congr' (T.actual.mono fun t eq=>congrArg (fun y=>lin q y/(t:ℂ)^(i+1)) eq.symm)⟩
theorem phase_res (q:Row (n-B.h+1)):
    ∀ᶠt:ℝ in atTop,(lin q (T.shift t)).re= -(lin (q ᵥ* phaseRows _) (T.projected t)).re:=by
  filter_upwards [T.actual] with t e
  rw [e,phaseRows_tail]
  change (lin q (T.shift t)).re= -(lin (Fin.tail q) (T.physicalAt t)).re
  simp [lin,shift,realShift,negHead,rho,physicalAt,realVector,Fin.sum_univ_succ,Fin.tail,Complex.mul_re,Finset.sum_neg_distrib]
/-- O2 holds for every nonzero residual character, even in the presence
of frozen regular rows. One sequence of true physical scales realizes
the prescribed phase modulo every surviving main and exceptional stabilizer. -/
theorem phase_reach {a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}{J:Type}
    (D:J→LiveBank base (n-B.h) τ (center C.v)) (j:{q:Row n//q∈outside B}→ℕ)
    (o2:∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h)
    (target:Tor (n-B.h)):
    ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor (n-B.h),
      Tendsto (fun m=>angle (fun i=>(T.physicalAt (R m) i).im)) atTop (𝓝 θ) ∧
      ∀z y,diagV (Fin.cons 1 (Phase15.scale (θ-target))) y∈HSupport (T.freeze (D z)).data.w (T.freeze (D z)).s ↔
        y∈HSupport (T.freeze (D z)).data.w (T.freeze (D z)).s:=by
  obtain ⟨R,rt,θ,angles,keeps⟩:=joint_stabilized_phase T.projected (fun _:Fin 0→ℝ=>fun t i=>(T.projected t i).im)
    T.im 0 (fun _ _=>rfl) (T.poles j o2) T.arc (center C.v) T.near T.clock τ T.shift (fun i=>T.freeze (D i)) (phaseRows _) (fun e i _=>T.phase_res _) target
  refine ⟨R,rt,θ,angles.congr' ((rt.eventually T.actual).mono fun m eq=>by rw [eq];rfl),?_⟩
  intro z y;simpa only [phase_diag] using keeps z y
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end
