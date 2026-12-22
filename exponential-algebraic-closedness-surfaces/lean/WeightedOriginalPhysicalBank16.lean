module
public import WeightedResidualPhysicalMinor16
@[expose] public section
noncomputable section
open Filter Topology Set Polynomial Algebra AddMonoidAlgebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
open Count.HP.Path.Relative.Slab StrictCone Wronskian16
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
def PhysicalBank (B:DifferentialLeaf R)(z:Fin b→R):Prop:=
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  ∃(δ:Derivation (T ℂ) (T B.L) (T B.L))(D:Derivation (T ℂ) (T Mero.M) (T Mero.M))
    (φ:LaurentRing (T B.L) b→ₐ[T B.L]T Mero.M),Function.Injective φ ∧
    (∀a:Row b,φ (single a 1)=emb Mero.M (∏i,(arcExp B.η B.hol (z i))^(a i))) ∧
    (∀p:B.L[X],δ (inc p)=inc (pder B.δ p)) ∧
    (∀p:Mero.M[X],D (inc p)=inc (pder (B.scale • Mero.D) p)) ∧
    (∀k:T B.L,D (algebraMap (T B.L) (T Mero.M) k)=algebraMap _ _ (δ k)) ∧
    (∀x:T Mero.M,D x=0→∃y:T ℂ,x=algebraMap _ _ y) ∧
    (∀a:Row b,∃r:T B.L,D (φ (single a 1))=algebraMap (T B.L) (T Mero.M) r*φ (single a 1)) ∧
    ∀G H:LaurentRing (T B.L) b,Irreducible G→¬G∣H→∃C m₀:ℕ,∀M≥m₀,∃q:RealizedResidual δ D φ G H M,
      (∀μ∈q.residual.coeff.support,(∀j,μ j≤0) ∧ (∑j,|μ j|)*(M+1:ℕ)≤C*(q.k.h*q.e.l)) ∧
      ∃N:ℕ,0<N ∧ ∃J:Fin N≃↥q.residual.coeff.support,∃r:Fin N→T B.L,
      (∀i,D (φ (single (J i).val 1))=algebraMap _ _ (r i)*φ (single (J i).val 1)) ∧
      ∀ᶠt in nearClock,Matrix.det (fun i (j:Fin N)=>jet B.δ (repClock (r i) t) (repClock (q.residual.coeff (J i).val) t) j.val)≠0
theorem physical_bank (B:DifferentialLeaf R)(z:Fin b→R)(g:WithJet B z):PhysicalBank B z:=by
  classical
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  obtain ⟨δ,D,φ,inj,read,dr,Dr,co,cn,lg,bank⟩:=g
  refine ⟨δ,D,φ,inj,read,dr,Dr,co,cn,lg,?_⟩
  intro G H ir nd;obtain ⟨c,m,f⟩:=bank G H ir nd
  refine ⟨c,m,?_⟩;intro M hm;obtain ⟨q,width⟩:=f M hm
  exact ⟨q,width,residual_physical_minor B.δ δ dr D co cn φ inj lg q.residual q.residual_ne⟩
open Count.HP.Path.Relative StrictCone
variable {n k b:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_physical_bank (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)(ai:Indep A)(sat:Sat A)
    (kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (U:Rows (k+b) n)(rank:Indep U)(left:∀j,U (Fin.castAdd b j)=A j)
    {J:Type}[Countable J](cut:J→OldRing q A)(cn:∀i,cut i≠0):
    ∃B:DifferentialLeaf (OldRing q A),(∀i,B.η 0 (cut i)≠0) ∧
      PhysicalBank B (fun j:Fin b=>rowSlot q A (U (Fin.natAdd k j))):=by
  obtain ⟨B,gn,ind⟩:=old_differential_leaf hq sf st A ai sat kp kn lo hi U rank left cut cn
  exact ⟨B,gn,physical_bank B _ (bank_with_jets B _ ind)⟩
end EAC.ResultI.Weighted15.Leaf16.Clock
end
