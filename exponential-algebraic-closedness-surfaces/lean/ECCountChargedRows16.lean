module
public import ECCountClockedContact16
public import WeightedOriginalBadCluster16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Leaf16.Spread
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
set_option maxHeartbeats 1500000
theorem rows_for_charge (hq:Generic V q)(sf:Surface V)(st:Strict V)(U H:Rows n n)(rt:U*H=1)(lt:H*U=1)
    (η:(Fin k⊕Fin m)≃Fin n)(kp:0<k)(kn:k<n):
    let A:=selectRows (leftPick η)*U;let C:=selectRows (rightPick η)*U
    AtLeast V (EAC.joint A) (k+1) → (¬AtLeast V (EAC.joint A) (k+2)) →
    ∀{J:Type}[Countable J](cut:J→OldRing q A),(∀i,cut i≠0)→
    ∃B:DifferentialLeaf (OldRing q A),(∀i,B.η 0 (cut i)≠0) ∧
    ∀G H':LaurentRing (T B.L) m,Irreducible G→¬G∣H'→∃C₀ m₀:ℕ,∀M≥m₀,
    ∃N:ℕ,0<N ∧∃P:LaurentRing (T B.L) m,P≠0 ∧
    (∀a∈P.coeff.support,(∀j,a j≤0) ∧(∑j,|a j|)*(M+1:ℕ)≤C₀*N) ∧
    ∀W:Polynomial (OldRing q A),OldArc.Charged (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) W P G H' N:=by
  intro A C lo hi J _ cut nz
  let e:Fin (k+m) ↪ Fin n:=(finSumFinEquiv.symm.trans η).toEmbedding
  let M:=selectRows e*U
  have lp(i:Fin k):M (Fin.castAdd m i)=A i:=by
    dsimp only [M,A];rw [select_mul,select_mul];change U (η (finSumFinEquiv.symm (Fin.castAdd m i)))=U (η (.inl i));simp
  have rp(i:Fin m):M (Fin.natAdd k i)=C i:=by
    dsimp only [M,C];rw [select_mul,select_mul];change U (η (finSumFinEquiv.symm (Fin.natAdd k i)))=U (η (.inr i));simp
  have split:=complement_blocks A (H*(selectRows (leftPick η))ᵀ) C (H*(selectRows (rightPick η))ᵀ) (split_counts η) (in_split U H lt η)
  obtain ⟨B,ok,bank⟩:=original_bad_cluster hq sf st A (row_inherit _ U H rt) ⟨_,split.1⟩ kp kn lo hi M (row_inherit e U H rt) lp cut nz
  simp only [rp] at bank;exact ⟨B,ok,bank⟩
end EAC.ResultI.Weighted15.Block16
end

