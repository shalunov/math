module
public import WeightedActualMonomialTags16
public import WeightedRationalJetFrame16
public import WeightedPhysicalCoefficientBounds16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
def arg (B:DifferentialLeaf R)(z:Fin b→R)(a:Row b):T B.L:=emb B.L (embedOld B (weightArg z a))
def entry {F:Type}[Field F](B:DifferentialLeaf R)[Algebra F (T B.L)](z:Fin b→R)
    (δ:Derivation F (T B.L) (T B.L))(P:LaurentRing (T B.L) b){N:ℕ}(J:Fin N≃↥P.coeff.support):
    Matrix (Fin N) (Fin N) (T B.L):=fun i j=>jet δ (δ (arg B z (J i).val)) (P.coeff (J i).val) j.val

theorem true_jet_matrix (B:DifferentialLeaf R)(z:Fin b→R):
    letI:=timeAlgebra (Algebra.ofId ℂ B.L)
    letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
    letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
    letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
    ∀(δ:Derivation (T ℂ) (T B.L) (T B.L))(D:Derivation (T ℂ) (T Mero.M) (T Mero.M))
      (φ:LaurentRing (T B.L) b→ₐ[T B.L]T Mero.M),Function.Injective φ→
      (∀a:Row b,φ (single a 1)=emb Mero.M (∏i,(arcExp B.η B.hol (z i))^(a i)))→
      (∀p:B.L[X],δ (inc p)=inc (pder B.δ p))→
      (∀p:Mero.M[X],D (inc p)=inc (pder (B.scale • Mero.D) p))→
      (∀c:T B.L,D (algebraMap (T B.L) (T Mero.M) c)=algebraMap _ _ (δ c))→
      (∀v:T Mero.M,D v=0→∃y:T ℂ,v=algebraMap _ _ y)→
      ∀(P:LaurentRing (T B.L) b),P≠0→∃N:ℕ,0<N ∧ ∃J:Fin N≃↥P.coeff.support,(entry B z δ P J).det≠0:=by
  classical
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  intro δ D φ inj mon rd rf comp const P pn
  let S:=P.coeff.support
  have non:S.Nonempty:=by
    by_contra! hz;apply pn;ext i;change P.coeff i=0;apply Finsupp.notMem_support_iff.mp;change i∉S;rw [hz];simp
  let N:=Fintype.card ↥S
  let J:Fin N≃↥S:=(Fintype.equivFin ↥S).symm
  refine ⟨N,Fintype.card_pos_iff.mpr non.to_subtype,J,?_⟩
  apply jet_minor δ D comp const φ inj (fun i=>(J i).val) (Subtype.val_injective.comp J.injective)
      (fun i=>P.coeff (J i).val) (fun i=>δ (arg B z (J i).val)) (fun i=>Finsupp.mem_support_iff.mp (J i).property)
  intro i;rw [mon];exact clock_monomial_log B z _ δ D rd rf
end EAC.ResultI.Weighted15.Leaf16.Spread
end
