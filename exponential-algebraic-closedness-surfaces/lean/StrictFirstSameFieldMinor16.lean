module
public import StrictFirstSymbolicWronskian16
public import WeightedFactoredJets16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Wronskian16 Count.HP.Path.Relative.Slab
variable {F K:Type}[Field F][Field K][Algebra F K]{b:ℕ}
def jetMatrix (δ:Derivation F K K)(a:Row b→+K)(P:LaurentRing K b){N:ℕ}(J:Fin N≃↥P.coeff.support):Matrix (Fin N) (Fin N) K:=
  fun i j=>jet δ (δ (a (J i).val)) (P.coeff (J i).val) j.val
theorem first_minor (a:Row b→+K)(δ:Derivation F K K)(D:Derivation F (LF K b) (LF K b))
    (de:∀p:LaurentRing K b,D (liftL p)=liftL (twisted δ (weight δ a) p))(co:∀z:LF K b,D z=0→∃f:F,z=algebraMap F _ f)
    (P:LaurentRing K b)(pn:P≠0):∃N:ℕ,0<N ∧ ∃J:Fin N≃↥P.coeff.support,(jetMatrix δ a P J).det≠0:=by
  let S:=P.coeff.support
  have non:S.Nonempty:=by
    by_contra! hz;apply pn;ext i;change P.coeff i=0;apply Finsupp.notMem_support_iff.mp;change i∉S;rw [hz];simp
  let N:=Fintype.card ↥S
  let J:Fin N≃↥S:=(Fintype.equivFin ↥S).symm
  obtain ⟨comp,log⟩:=twisted_reads a δ D de
  refine ⟨N,Fintype.card_pos_iff.mpr non.to_subtype,J,?_⟩
  exact jet_minor δ D comp co (inclusion K b) (IsFractionRing.injective _ _) (fun i=>(J i).val) (Subtype.val_injective.comp J.injective)
      (fun i=>P.coeff (J i).val) (fun i=>δ (a (J i).val)) (fun i=>Finsupp.mem_support_iff.mp (J i).property) (fun i=>log _)
end EAC.ResultI.Weighted15.Leaf16.First
end
