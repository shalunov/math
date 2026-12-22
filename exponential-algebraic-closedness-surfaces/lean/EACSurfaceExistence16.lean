module
public import ECCountUnmaskedObstruction16
public import ECCountOriginalPositive16

@[expose] public section

namespace EAC
open ResultI ResultI.Weighted15.Divisor16

/-- Exponential-algebraic closedness on surfaces: for any positive ambient dimension,
a closed irreducible free rotund variety in the additive–multiplicative group whose
additive projection has dimension at most two meets the graph of complex exponentiation.
This is the original existence assertion, without a generic-point or density claim. -/
theorem surface_exponential_algebraic_closedness : ExistenceTarget := by
  apply target_exact.mp
  by_contra failure
  obtain ⟨n,V,sf,w,_,st,wb,K,_,_,q,hq,k,b,η,data⟩ := failure_of_unmasked_mass failure
  dsimp only at data
  obtain ⟨es,kp,kn,lo,hi,F,G,L,M,pf,_,kf,_,_,_,suppF,suppG,v,vc,code,r,rp,absent⟩ := data
  obtain ⟨u,up,present⟩ := original_unmasked_positive hq sf st w wb η es kp kn lo hi L pf kf
    M.eqn suppF suppG v vc code
  have pos : 0 < min r u := lt_min rp up
  exact absent (min r u) pos (min_le_left r u) (present (min r u) pos (min_le_right r u))

#print axioms surface_exponential_algebraic_closedness
end EAC
end
