import PairHomogeneity1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R S A f g w P a B Z τ θ L V e T U p : M.obj} (D : GroupCode M)

theorem MomentLength.homogeneous (t : DirectStage D Q R S f g w P a Z τ θ L)
    (c : Coefficients M Q R f g w) (o : Exponent M Q R T U p f P)
    (m : MomentLength D Q R f P Z L B V e) : Homogeneous D R g τ e := by
  intro u x hu hx
  have k := t.scales.1.mem D hu hx
  rw [m.read _ hx,m.read _ k]
  apply Classical.byContradiction
  intro bad
  refine no_fails_scaling o m.inverse c.times (o.homogeneous_pair m.inverse c.times)
    ⟨_,_,_,_,_,_,m.finite D t hx,m.finite D t k,hu,?_,bad⟩
  intro i hi
  obtain ⟨J,ρ,b,rfl,_,n,_⟩ := (t.roster _).mp hi
  rw [m.entry D J t hx hi,m.entry D J t k hi,t.scales.2 _ _ hu hx _ _ _ hi]
  exact n.homogeneous _ _ hu (((t.sum.sections _).mp hx).2.1 _ _ hi)

/-- All signed moments meet the midpoint test and scaling law.
    Only the triangle inequality remains in this construction. -/
theorem positive_signed_stage (M : ZFCModel.{0}) (gch : M.GCH) :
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
          Homogeneous D R g τ e ∧
          MidpointLaw D e f P τ half ∧ MidpointLaw D e f P θ (M.ordered M.empty half) ∧
          AllMomentCopies D Q R S f g w P half τ θ e) ∧
        (PairTriangle M R f B P → UniversalCuts M Q R S A f g w P half) := by
  obtain ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,b,k,j,h,v,y,r,u,all⟩ :=
    positive_moment_stage M gch
  refine ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,b,k,j,h,v,y,r,u,?_⟩
  intro p hp l ne
  obtain ⟨P,B,o,d,⟨D,Z,τ,θ,L,V,e,t,m,n,sym,test,signed,recv⟩,red⟩ := all p hp l ne
  exact ⟨P,B,o,d,⟨D,Z,τ,θ,L,V,e,t,m,n,sym,m.homogeneous D t c o,test,signed,recv⟩,
    fun tri => Classical.byContradiction (fun no => (red no).elim (fun bad => bad tri)
      (fun bad => bad (o.homogeneous_pair d c.times)))⟩

end IU1796.History
