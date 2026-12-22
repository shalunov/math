module
public import StrictFirstPhysicalPacket16
public import ECCountDeficitBudget16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n)
def normalize (H:ℝ)(f:ℂ→ℂ)(s:ℂ):ℂ:=(Real.exp (-H):ℂ)*f s
theorem peak_floor {P:LaurentRing (Jfield V) k}(jet:LargeJet w c B P):
    ∃J:ℕ,0<J ∧∃h g:Ring w,h≠0 ∧g≠0 ∧∃m:ℕ,∃marks:Fin m→Ring w×Ring w,∃E≥0,
      ∀D:ℝ,1≤D→∀z:Vec 3,Nonempty (PlaneArc w c z)→atom w c z h 0≠0→exp (-D)≤‖atom w c z g 0‖→
      (∀i,‖atom w c z (marks i).1 0‖≤exp D ∧ ‖atom w c z (marks i).2 0‖≤exp D)→
      ∃a∈P.coeff.support,(∀r∈P.coeff.support,(phase w c z B r 0).re≤(phase w c z B a 0).re) ∧
      ∃j:Fin J,exp (-(E*D))≤‖iteratedDeriv j.val (normalize (phase w c z B a 0).re (physicalValue w c z B P)) 0/(j.val.factorial:ℂ)‖:=by
  obtain ⟨J,jp,ι,h,g,hn,gn,m,marks,hit⟩:=jet
  obtain ⟨E,ep,cost⟩:=EACJensen16.norm_jet_cost J m 1 zero_le_one
  refine ⟨J,jp,h,g,hn,gn,m,marks,E,ep,?_⟩;rintro D dp z ⟨j⟩ cut gx mx
  have rd:=(j.read_all w c z (k:=k)).self_of_nhds
  obtain ⟨_,i,hi,b,jet⟩:=hit ⟨z,j⟩ (by rwa [rd.1]) (exp D) (one_le_exp (zero_le_one.trans dp)) (by rwa [one_div,←exp_neg,rd.1]) (by simpa only [rd.1] using mx)
  let a:Row k:=(ι i).val
  refine ⟨a,(ι i).property,?_,b,?_⟩
  · intro r hr
    have eq:=hi (ι.symm ⟨r,hr⟩)
    change (j.η 0 (regRow _ (rowBlock B (ι (ι.symm ⟨r,hr⟩)).val))).re≤(j.η 0 (regRow _ (rowBlock B a))).re at eq
    simpa only [Equiv.apply_symm_apply,rd.2] using eq
  · change _<‖iteratedDeriv b.val (fun s=>(exp (-(j.η 0 (regRow _ (rowBlock B a))).re):ℂ)*valOn w c B P ⟨z,j⟩ s) 0‖ at jet
    rw [rd.2] at jet
    have eq:(fun s=>(exp (-(phase w c z B a 0).re):ℂ)*valOn w c B P ⟨z,j⟩ s)=ᶠ[𝓝 (0:ℂ)]normalize (phase w c z B a 0).re (physicalValue w c z B P):=(j.physical_value w c z B P).mono (fun s eq=>congrArg _ eq)
    exact cost D dp _ b (by simpa only [one_mul] using jet.trans_eq (congrArg norm (eq.iteratedDeriv_eq b.val)))
end EAC.ResultI.Weighted15.Leaf16.First
end
