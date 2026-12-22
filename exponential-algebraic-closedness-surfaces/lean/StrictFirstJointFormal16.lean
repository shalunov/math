module
public import StrictFirstSameFieldMinor16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Wronskian16 Count.HP.Path.Relative.Slab
variable {K F:Type}[Field F][Field K][Algebra F K]{k:ℕ}
def ColumnBank (δ:Derivation F K K)(a:Row k→+K)(G H:LaurentRing K k)(d N:ℕ)(P:LaurentRing K k):Prop:=
  ∃off:Row k,∃cols aa bb:Fin N→LaurentRing K k,
    (∀i,cols i=aa i*G+bb i*H) ∧
    P=single off 1*det (fun i (j:Fin N)=>columnJet δ (δ ∘ a) (cols i) j.val) ∧
    ∀μ∈P.coeff.support,∀i,μ i≤0
theorem HasSystem.joint {a:Row k→+K}{W:K}(s:HasSystem F K W a):
    ∃δ:Derivation F K K,δ W=1 ∧
    (∀P:LaurentRing K k,P≠0→∃N:ℕ,0<N ∧ ∃J:Fin N≃↥P.coeff.support,(jetMatrix δ a P J).det≠0) ∧
    ∀G H:LaurentRing K k,Irreducible G→¬G∣H→∃C d₀:ℕ,∀d≥d₀,∃N:ℕ,0<N ∧∃P:LaurentRing K k,P≠0 ∧
      (∀μ∈P.coeff.support,(∑i,|μ i|)*(d+1:ℕ)≤C*N) ∧ ColumnBank δ a G H d N P:=by
  obtain ⟨δ,D,unit,de,comp,co,log⟩:=s
  refine ⟨δ,unit,first_minor a δ D de co,?_⟩
  intro G H gi nd
  obtain ⟨C,d₀,bank⟩:=small_realized_residual δ D comp co (inclusion K k) (IsFractionRing.injective _ _) (fun j=>⟨_,log j⟩) G H gi nd
  refine ⟨C,d₀,?_⟩;intro d hd
  obtain ⟨q,wid⟩:=bank d hd
  let β:=fun i=>algebraMap K (LaurentRing K k) (q.e.β (q.ix i).2)
  refine ⟨_,q.positive,q.residual,q.residual_ne,fun μ hm=>(wid μ hm).2,q.offset,fun i=>β i*q.k.H (q.ix i).1,
    fun i=>β i*q.k.A (q.ix i).1,fun i=>β i*q.k.B (q.ix i).1,?_,first_identity a δ D de q,fun μ hm=>(wid μ hm).1⟩
  intro i;change β i*q.k.H (q.ix i).1=β i*q.k.A (q.ix i).1*G+β i*q.k.B (q.ix i).1*H
  rw [←q.k.pair (q.ix i).1];ring
end EAC.ResultI.Weighted15.Leaf16.First
end

