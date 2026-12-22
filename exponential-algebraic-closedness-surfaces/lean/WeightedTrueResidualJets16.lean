module
public import WeightedTameNumericJet16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
namespace OldArc
variable {k:ℕ}(x y:Fin k→R)(B:DifferentialLeaf R){F:Type}[Field F][Algebra F (T B.L)]
def PriorJet (z:Fin b→R)(P:LaurentRing (T B.L) b)(W:R[X]):Prop:=
  ∃N:ℕ,0<N ∧∃J:Fin N≃↥P.coeff.support,∃cut guard:R[X],cut≠0 ∧ guard≠0 ∧
    ∃m:ℕ,∃marks:Fin m→R[X]×R[X],∀p:OldArc x y,p.readC cut≠0→Mero.D (p.readM W)=1→
    ∀T:ℝ,1≤T→1/T≤‖p.readC guard‖→(∀i,‖p.readC (marks i).1‖≤T ∧ ‖p.readC (marks i).2‖≤T)→
      AnalyticAt ℂ (value B P J z p) 0 ∧
      ∃i₀:Fin N,(∀i,(p.η 0 (weightArg z (J i).val)).re≤(p.η 0 (weightArg z (J i₀).val)).re) ∧
      ∃j:Fin N,1/(2*((N:ℝ)^2+1)*(T^(m+2))^2)<
        ‖iteratedDeriv j.val (fun s=>(Real.exp (-(p.η 0 (weightArg z (J i₀).val)).re):ℂ)*value B P J z p s) 0‖
theorem prior_jet (u:R)(full:IsFull x y u)(unit:B.δ (embedOld B u)=1)
    (lgen:∀j,B.δ (embedOld B (y j))=embedOld B (y j)*B.δ (embedOld B (x j)))
    (δ:Derivation F (T B.L) (T B.L))(rd:∀p:B.L[X],δ (inc p)=inc (pder B.δ p))(W:R[X])
    (z:Fin b→R)(P:LaurentRing (T B.L) b){N:ℕ}(pos:0<N)(J:Fin N≃↥P.coeff.support)
    (nz:(entry B z δ P J).det≠0):PriorJet x y B z P W:=by
  let Q:=displayTime B
  let A:=entry B z δ P J
  let U:Matrix (Fin N) (Fin N) (T B.L):=fun i j=>convertJet δ (embedTime B W) j.val i.val
  obtain ⟨h,hn,frame⟩:=numeric_rows B u full unit lgen δ rd W z P J nz
  obtain ⟨g,gn,m,marks,cost⟩:=matrix_control Q A⁻¹ U
  refine ⟨N,pos,J,h,g,hn,gn,m,marks,?_⟩
  intro p cut free t tp low upper
  obtain ⟨det,inv,an,e⟩:=frame p cut free
  obtain ⟨ca,ct⟩:=cost p.readC t tp low upper
  refine ⟨an,?_⟩
  apply normalized_high pos _ _ det _ _ (t^(m+2)) (pow_pos (lt_of_lt_of_le zero_lt_one tp) _) _ ct e
  rw [inv];exact ca

end OldArc
end EAC.ResultI.Weighted15.Leaf16.Spread
end
