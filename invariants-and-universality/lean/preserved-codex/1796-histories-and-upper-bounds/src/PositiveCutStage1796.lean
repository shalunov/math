import CutHostReduction1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- The exact current positive analytic stage. The direct sum,
    inverse-power graph, sum scans, symmetric length and all signed
    guest copies are unconditional. The last implication locates
    the remaining scalar question. -/
theorem positive_cut_stage (M : ZFCModel.{0}) (gch : M.GCH) :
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
          AllMomentCopies D Q R S f g w P half τ θ e) ∧
        (¬UniversalCuts M Q R S A f g w P half → ScalarCounterexample M Q R f g B) := by
  obtain ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,b,k,j,h,v,y,r,u,all⟩ :=
    internal_direct_stage M gch
  refine ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,b,k,j,h,v,y,r,u,?_⟩
  intro p hp l ne
  obtain ⟨P,o,⟨D,Z,τ,θ,L,t⟩,_⟩ := all p hp l ne
  obtain ⟨B,_,_,x⟩ := moment_length D t c o
  obtain ⟨V,e,m,_,sym⟩ := consistent_length D t x
  exact ⟨P,B,o,m.inverse,⟨D,Z,τ,θ,L,V,e,t,m,fun _ hx => (m.zero _ hx).mp,sym,
    all_moment_copies D t o s h m⟩,
    fun no => (cut_reduction D gch c s b k o h t m sym).resolve_left no⟩

end IU1796.History
