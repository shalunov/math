import MomentMidpoints1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- One finite-support group for all the guests on a given scalar
    system. The signed midpoint inequalities are valid on every pair,
    before imposing either two-dimensional norm inequality. -/
theorem positive_moment_stage (M : ZFCModel.{0}) (gch : M.GCH) :
    ∃ Q R S A f g w half two T U, Fractions M Q ∧ Coefficients M Q R f g w ∧
      SignedLine M Q R S ∧ Magnitude M S R A ∧ Below M R ∧ Below M S ∧
      M.mem half R ∧ (∀ r, M.mem (frac r) half ↔ Strict (reciprocal (twoRadius M)) r) ∧
      M.mem two R ∧ (∀ r, M.mem (frac r) two ↔ Strict (twoRadius M) r) ∧
      RowPowers M Q T U ∧
      ∀ p, M.mem p R → M.sub p two → p ≠ two →
      ∃ P B, Exponent M Q R T U p f P ∧ RootGraph M R P B ∧
        (∃ D : GroupCode M, ∃ Z τ θ L V e, DirectStage D Q R S f g w P half Z τ θ L ∧
          MomentLength D Q R f P Z L B V e ∧ Definite D Q e ∧
          (∀ x, M.mem x D.carrier → M.app e (D.inverse x) = M.app e x) ∧
          MidpointLaw D e f P τ half ∧ MidpointLaw D e f P θ (M.ordered M.empty half) ∧
          AllMomentCopies D Q R S f g w P half τ θ e) ∧
        (¬UniversalCuts M Q R S A f g w P half →
          ¬PairTriangle M R f B P ∨ ¬PairScale M R f g B P) := by
  obtain ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,b,k,j,h,v,y,r,u,all⟩ :=
    positive_cut_stage M gch
  refine ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,b,k,j,h,v,y,r,u,?_⟩
  intro p hp l ne
  obtain ⟨P,B,o,d,⟨D,Z,τ,θ,L,V,e,t,m,n,sym,recv⟩,red⟩ := all p hp l ne
  obtain ⟨test,signed⟩ := m.clarkson D t c h
  exact ⟨P,B,o,d,⟨D,Z,τ,θ,L,V,e,t,m,n,sym,test,signed,recv⟩,
    fun no => scalar_pairs o d c.times (red no)⟩

end IU1796.History
