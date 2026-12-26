import IU845Receiver
import IU845PowersetSwap
import IU845ProductHull
import ICCompletedLaw
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

attribute [local instance] IU844.donorStructure

/-- Work with the two actual Borel graph probabilities. The generated
domain is identified in both languages on the *same* tapes. Both the
outer exception and every returned section get Borel upper brackets. -/
theorem completedSwap (M : Type u) [L.Structure M] : NullSwapGoal M := by
  intro Z w C μ z o Y q ρ K sc pr _ rows
  obtain ⟨hw,ad,pc,ez,ho,fair,_⟩ := sc
  have lk : IU844.Bridge z w := ⟨sameZF Z,ez,hw⟩
  have det := lk.ad (sameAD Z hw ad)
  have cantor : ∀ x, IU842.e x C ↔ IU842.sub x w := pc
  obtain ⟨E,dom,gen⟩ := lk.sigma C
  obtain ⟨j,hj,inj⟩ := lk.donor.countableTree
  have tree : Graph j (Tree w) (fun i => i ∈ₘ w) := hj
  have bor := events Z hw pc tree inj gen
  have convert (m : M) (pm : Probability w o C m (Borel w C)) :
      IU842.prob z w (IU842.bor w C) C m :=
    lk.probability dom (lawOut Z hw bor gen.1 pm.1) ⟨o,pm.2,one.mp ho⟩
  have full (m : M) (pm : IU842.prob z w (IU842.bor w C) C m) :
      ∃ n, IU842.completion z w C m n ∧ IU842.prob z w (IU842.allY C) C n := by
    obtain ⟨n,cn⟩ := lk.donor.completedLaw det cantor pm.1
    obtain ⟨v,ov,cv⟩ := pm.2
    exact ⟨n,cn,cn.1,v,ov,lk.donor.completionBorel pm.1 cn cv⟩
  have pμ := convert μ fair.1
  have pρ := convert ρ pr
  obtain ⟨m,cm,pm⟩ := full μ pμ
  obtain ⟨n,cn,pn⟩ := full ρ pρ
  have rs (r : M) (rc : IU842.e r C) :
      ∃ b, IU842.G n b z ∧ ∀ t, IU842.e t C → IU842.G K r t → IU842.e t b := by
    obtain ⟨b,_,bz,sub⟩ := rows r rc
    exact ⟨b,lk.donor.completionBorel pρ.1 cn bz,sub⟩
  obtain ⟨a,az,good⟩ := lk.donor.nullSwap845 det cantor pm pn rs
  obtain ⟨_,b,_,bz,_,ab⟩ := cn.2 a z az
  refine ⟨b,(pr.1.1.pair bz).1,bz,?_⟩
  intro t tc bad
  by_contra tb
  obtain ⟨d,dz,cov⟩ := good t tc (fun ta => tb (ab t ta))
  obtain ⟨_,u,_,uz,_,du⟩ := cm.2 d z dz
  exact bad ⟨u,(fair.1.1.1.pair uz).1,uz,fun r rc kt => du r (cov r rc kt)⟩

end IU845.Join
