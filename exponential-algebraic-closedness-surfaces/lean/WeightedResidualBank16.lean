module
public import WeightedActualColumns16
public import WeightedWronskianCriterion16
public import WeightedBankDeficit16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open Count.HP.Path.Relative.Slab
variable {F E:Type} [Field F] [Field E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
structure RealizedResidual (δ:Derivation F K K)(D:Derivation F E E)(φ:LaurentRing K b→ₐ[K]E)
    (G R:LaurentRing K b)(M:ℕ) where
  k:PairBank G R M
  e:Expansion F (bankCoeffs k) (M+1)
  ix:Fin (k.h*e.l) ≃ (Fin k.h × Fin e.l)
  residual:LaurentRing K b
  residual_ne:residual≠0
  offset:Fin b→ℤ
  wr:φ residual=φ (single offset 1) * Matrix.det (ordinaryWronskian D fun i=>
    algebraMap K E (e.β (ix i).2)*φ (k.H (ix i).1))
  positive:0<k.h*e.l

theorem small_realized_residual (δ:Derivation F K K)(D:Derivation F E E)
    (compat:∀z:K,D (algebraMap K E z)=algebraMap K E (δ z))
    (constants:∀z:E,D z=0→∃a:F,z=algebraMap F E a)
    (φ:LaurentRing K b→ₐ[K]E)(inj:Function.Injective φ)
    (lift:∀a:Fin b→ℤ,∃r:K,D (φ (single a 1))=algebraMap K E r*φ (single a 1))
    (G R:LaurentRing K b)(gi:Irreducible G)(nd:¬G∣R):
    ∃C m₀:ℕ,∀M≥m₀,∃q:RealizedResidual δ D φ G R M,
      ∀μ∈q.residual.coeff.support,(∀j,μ j≤0) ∧ (∑j,|μ j|)*(M+1:ℕ)≤C*(q.k.h*q.e.l):=by
  classical
  obtain ⟨c,banks⟩:=cube_pair_bank G R gi nd
  refine ⟨2*b*(c+1),2*c,?_⟩
  intro M hm
  obtain ⟨k,ht,bd⟩:=banks M
  obtain ⟨e⟩:=expand_bank (F:=F) (bankCoeffs k) (Nat.succ_pos M)
  let T:=(M+1)^b
  have big:2*c≤(M+1)^2:=(hm.trans (Nat.le_succ M)).trans (by nlinarith)
  obtain ⟨th,deficit⟩:=scaled_deficit (Nat.succ_pos M) ht bd e.size big
  have tp:0<(M+1)^b:=by positivity
  have pos:0<k.h*e.l:=Nat.mul_pos (by omega) e.pl
  let ix:Fin (k.h*e.l) ≃ (Fin k.h × Fin e.l):=finProdFinEquiv.symm
  let J:=↥(natBox b M) × Fin e.k
  let α:J→Fin b→ℤ:=fun j=>j.1.val
  let γ:J→K:=fun j=>e.γ j.2
  let c' (i)(j:J):K:=algebraMap F K (e.C (ix i).2 ((ix i).1,j.1) j.2)
  choose r hr using lift
  let v:=fun j:J=>fun s:Fin (k.h*e.l)=>jet δ (r (α j)) (γ j) s.val
  let Z:=fun i=>algebraMap K E (e.β (ix i).2)*φ (k.H (ix i).1)
  have zu:LinearIndependent F Z:=(columns_independent k e φ inj).comp _ ix.injective
  have nw:=wronskian_nonsingular D constants Z zu
  let P:=shiftedDet α c' v
  have wr:φ P=φ (single (-total α) 1)*Matrix.det (ordinaryWronskian D Z):=by
    have h:=formal_wronskian δ D compat φ α (r ∘ α) γ c' (by intro i j;exact δ.map_algebraMap _) (fun j=>hr (α j))
    exact h.trans (congrArg (fun z=>φ (single (-total α) 1)*Matrix.det (ordinaryWronskian D z)) (funext fun i=>(actual_columns k e φ (ix i).1 (ix i).2).symm))
  have pz:P≠0:=fun hz=>mul_ne_zero (monomial_unit φ _) nw (wr.symm.trans (hz ▸ map_zero φ))
  refine ⟨⟨k,e,ix,P,pz,-total α,wr,pos⟩,?_⟩
  intro μ hμ
  have box (j:J)(s:Fin b):0≤α j s ∧ α j s≤(M:ℤ):=by
    obtain ⟨z,_,hz⟩:=mem_image.mp j.1.property
    have eq:=congrFun hz s
    change 0≤j.1.val s ∧ j.1.val s≤_;rw [←eq]
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ (z s).isLt⟩
  have width:=sharp_width α c' v (b*M) (fun j s=>(box j s).1) (by
    intro j;exact (sum_le_sum fun s _=>(box j s).2).trans (by simp)) μ hμ
  refine ⟨width.1,?_⟩
  have card:Fintype.card J=(M+1)^b*e.k:=by simp [J,card_natBox]
  have wt:=width.2;rw [card,Fintype.card_fin] at wt
  change (∑s,|μ s|)*(M+1:ℕ)≤(2*b*(c+1)*(k.h*e.l):ℕ)
  exact_mod_cast (show (∑s,|μ s|)*((M+1:ℕ):ℤ)≤((2*b*(c+1)*(k.h*e.l):ℕ):ℤ) by
    have bdd:(((((M+1)^b*e.k-k.h*e.l):ℕ):ℤ))*((M+1:ℕ):ℤ)^2≤(2*(c+1)*(k.h*e.l):ℕ):=by exact_mod_cast deficit
    push_cast at wt bdd ⊢
    nlinarith only [mul_le_mul_of_nonneg_right wt (show (0:ℤ)≤M+1 by positivity),
      mul_le_mul_of_nonneg_left bdd (show (0:ℤ)≤b by positivity),
      mul_nonneg (show (0:ℤ)≤b by positivity) (Int.natCast_nonneg ((M+1)^b*e.k-k.h*e.l)),
      mul_nonneg (show (0:ℤ)≤(b:ℤ)*M by positivity) (Int.natCast_nonneg ((M+1)^b*e.k-k.h*e.l))])
end EAC.ResultI.Weighted15.Wronskian16
end
