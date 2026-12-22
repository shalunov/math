module
public import ECCountOriginalSupport16
public import StrictActiveLeading15
public import StrictActiveProduct16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Matrix Asymptotics
namespace EAC.ResultI.StrictCone.OrdLift16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open Phase15 Freeze15 Freeze15.Hol Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
namespace OrdinaryPath
variable (T:OrdinaryPath C Γ){a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}

theorem true_leading:∀i,Tendsto (fun t:ℝ=>(T.shift t i).re/t^L.m) atTop (𝓝 (negHead C.anchor i)):=by
  have lead:=corrected_lead L.pos T.K C.anchor T.rho (T.checked.mono (fun t h=>h.2.1.2.1))
  intro i;cases i using Fin.cases with
  | zero=>simp [shift,realShift,negHead]
  | succ j=>simpa [shift,realShift,negHead,neg_div] using (lead j).neg

theorem annihilates_active (generic:∀q:Row n,wt q (L.leading b)=0↔L.identical q)
    (D:LiveBank base (n-B.h) τ (center C.v))(i:Fin D.data.m)(hit:(T.freeze D).s i≠0):
    ∀j∉F.I,(T.freeze D).diff i j.succ=0:=by
  let A:=T.freeze D
  have slow: A.diff i∈slowRows T.shift:=transfer_slow D.data D.h τ D.O1 T.arc T.near T.clock T.shift A.pivot A.live A.s A.limit i hit
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero L.pos.ne'
  have dead:=slow_kills_lead T.shift slow m (negHead C.anchor) (by have h := T.true_leading; rw [hm] at h; exact h)
  have wt0:wt (Fin.tail (A.diff i)) C.anchor=0:=by
    simpa only [scalarPhase,Fin.sum_univ_succ,negHead,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add,mul_neg,Finset.sum_neg_distrib,neg_eq_zero,wt,Fin.tail] using dead
  apply (F.ident (Fin.tail (A.diff i))).mp
  apply (generic _).mp
  change wt (rowCompose (Fin.tail (A.diff i)) F.S) (L.leading b)=0
  rw [rowCompose_wt];exact wt0

/-- Equality of the *full complex* translated support, not just its phase or modulus:
every complex perturbation supported in active coordinates fixes the limiting bank. -/
theorem active_gauge (generic:∀q:Row n,wt q (L.leading b)=0↔L.identical q)
    (D:LiveBank base (n-B.h) τ (center C.v))(v:Vec (n-B.h))(zero:∀j∈F.I,v j=0)
    (y:Vec (n-B.h+1)):
    diagV (expV (Fin.cons 0 v)) y∈HSupport D.data.w (T.freeze D).s ↔y∈HSupport D.data.w (T.freeze D).s:=by
  let A:=T.freeze D
  let z:Vec (n-B.h+1):=Fin.cons 0 v
  have clean(i:Fin D.data.m)(hi:A.s i≠0):lin (A.diff i) z=0:=by
    simp only [lin,z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add]
    apply Finset.sum_eq_zero;intro j _
    by_cases mem:j∈F.I
    · rw [zero _ mem,mul_zero]
    · rw [T.annihilates_active generic D i hi j mem,Int.cast_zero,zero_mul]
  let a:=Complex.exp (weightForm A.data.w A.pivot z)
  apply support_scale_iff D.data.w A.s (expV z) (fun _=>Complex.exp_ne_zero _) a (Complex.exp_ne_zero _) _ y
  change scaledRecord A.data.w A.s (expV z)=a • A.s
  funext i;rw [exp_scaled];change A.s i*Complex.exp (weightForm A.data.w i z)=a*A.s i
  by_cases hi:A.s i=0
  · simp [hi]
  have eq:weightForm A.data.w i z=weightForm A.data.w A.pivot z:=by
    apply sub_eq_zero.mp
    simpa only [lin,FrozenBank.diff,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,weightForm] using clean i hi
  rw [eq,mul_comm]
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end


