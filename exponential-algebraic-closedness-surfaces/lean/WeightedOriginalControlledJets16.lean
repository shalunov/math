module
public import WeightedTrueResidualJets16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
open Count.HP.Path.Relative
variable {n k:ℕ}{K:Type}[Field K][Algebra ℂ K]{V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_controlled_jets (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)(ai:Indep A)(sat:Sat A)
    (kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (U:Rows (k+b) n)(rank:Indep U)(left:∀j,U (Fin.castAdd b j)=A j)
    {J:Type}[Countable J](cut:J→OldRing q A)(cn:∀i,cut i≠0):
    let z:=fun j:Fin b=>rowSlot q A (U (Fin.natAdd k j))
    ∃B:DifferentialLeaf (OldRing q A),(∀i,B.η 0 (cut i)≠0) ∧ PhysicalBank B z ∧
      ∀P:LaurentRing (T B.L) b,P≠0→∀W:(OldRing q A)[X],OldArc.PriorJet (addRead q A) (mulRead q A) B z P W:=by
  intro z
  obtain ⟨B,clean,u,full,unit,logs,bank⟩:=framed_physical_bank hq sf st A ai sat kp kn lo hi U rank left cut cn
  refine ⟨B,clean,bank,?_⟩
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  obtain ⟨δ,D,φ,inj,mon,rd,rf,co,ct,_,_⟩:=bank
  intro P pn W
  obtain ⟨N,npos,j,mat⟩:=true_jet_matrix B z δ D φ inj mon rd rf co ct P pn
  exact OldArc.prior_jet _ _ B u full unit logs δ rd W z P npos j mat
end EAC.ResultI.Weighted15.Leaf16.Spread
end
