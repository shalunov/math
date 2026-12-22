module
public import StrictOriginalFirstResidual16
public import WeightedSpecializedWronskian16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra Matrix
namespace EAC.ResultI.Weighted15.Leaf16.First
open Wronskian16 Count.HP.Path.Relative.Slab
variable {F K:Type}[Field F][Field K][Algebra F K]{b:ℕ}
abbrev inclusion (K:Type)[Field K](b:ℕ):LaurentRing K b→ₐ[K]LF K b:=IsScalarTower.toAlgHom K (LaurentRing K b) (LF K b)
theorem twisted_reads (a:Row b→+K)(δ:Derivation F K K)(D:Derivation F (LF K b) (LF K b))
    (de:∀p:LaurentRing K b,D (liftL p)=liftL (twisted δ (weight δ a) p)):
    (∀z:K,D (algebraMap K _ z)=algebraMap K _ (δ z)) ∧
    ∀i:Row b,D (inclusion K b (single i 1))=algebraMap K _ (δ (a i))*inclusion K b (single i 1):=by
  constructor
  · intro z;rw [IsScalarTower.algebraMap_apply K (LaurentRing K b) (LF K b) z,
      IsScalarTower.algebraMap_apply K (LaurentRing K b) (LF K b) (δ z),de,twisted_scalar]
  · intro i;change D (liftL (single i 1))=_;rw [de,twisted_single,Algebra.smul_def]
    change algebraMap (LaurentRing K b) (LF K b) (_*_)=_
    rw [map_mul,←IsScalarTower.algebraMap_apply];rfl
theorem first_identity (a:Row b→+K)(δ:Derivation F K K)(D:Derivation F (LF K b) (LF K b))
    (de:∀p:LaurentRing K b,D (liftL p)=liftL (twisted δ (weight δ a) p))
    {G R:LaurentRing K b}{M:ℕ}(q:RealizedResidual δ D (inclusion K b) G R M):
    let C:=fun i=>algebraMap K (LaurentRing K b) (q.e.β (q.ix i).2)*q.k.H (q.ix i).1
    q.residual=single q.offset 1*Matrix.det (fun i (j:Fin (q.k.h*q.e.l))=>columnJet δ (δ ∘ a) (C i) j.val):=by
  obtain ⟨h,log⟩:=twisted_reads a δ D de
  exact identity_before_places δ D h _ (IsFractionRing.injective _ _) (δ ∘ a) log q
end EAC.ResultI.Weighted15.Leaf16.First
end
