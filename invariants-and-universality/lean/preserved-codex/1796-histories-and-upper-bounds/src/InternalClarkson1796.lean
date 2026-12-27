import PreservingCompletion1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- A complete internal space preserving the cut inequality on *all*
    pairs. The source G is arbitrary, with no size or completeness
    condition. The guests quantified in DenseCopies must still have
    individual linear isometric copies in this one source. -/
theorem internal_clarkson (M : ZFCModel.{0}) (gch : M.GCH) :
    ∃ Q R S A f g w half two T U, Fractions M Q ∧ Coefficients M Q R f g w ∧
      SignedLine M Q R S ∧ Magnitude M S R A ∧ Below M R ∧ Below M S ∧
      M.mem half R ∧ (∀ r, M.mem (frac r) half ↔ Strict (reciprocal (twoRadius M)) r) ∧
      M.mem two R ∧ (∀ r, M.mem (frac r) two ↔ Strict (twoRadius M) r) ∧
      RowPowers M Q T U ∧
      ∀ p, M.mem p R → M.sub p two → p ≠ two →
      ∃ P, Exponent M Q R T U p f P ∧
      ∀ (G : GroupCode M) σ d, NormSpace G Q R f g w σ d → MidpointLaw G d f P σ half →
        ∃ E : GroupCode M, ∃ τ θ e t z,
          CompleteHost G E Q R S A f g w σ d τ θ e t z ∧
          MidpointLaw E e f P τ half ∧ MidpointLaw E e f P θ (M.ordered M.empty half) ∧
          ∀ x y, M.mem x E.carrier → M.mem y E.carrier →
            ClarksonProbe M U p (M.app e x) (M.app e y)
              (M.app e (joinVal M τ half (E.prod x y)))
              (M.app e (joinVal M τ half (E.prod x (E.inverse y)))) := by
  obtain ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,a,k,j,h,v,y,o,u,all⟩ :=
    internal_length_stage M gch
  refine ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,a,k,j,h,v,y,o,u,?_⟩
  intro p hp l ne
  obtain ⟨P,ex,_⟩ := all p hp l ne
  refine ⟨P,ex,?_⟩
  intro G σ d n law
  obtain ⟨E,τ,θ,e,t,z,host⟩ := complete_host G gch k n s a
  have test := host.2.2.2.2.2.2.2.2.2.2.1 T U p P half ex h law
  refine ⟨E,τ,θ,e,t,z,host,test,?_,fun _ _ hx hy =>
    (ex.midpoint E host.2.1 h hx hy).mp (test _ _ hx hy)⟩
  intro x y hx hy
  have r := host.2.2.2.1
  unfold MidpointTest
  rw [r.pos _ _ h (product_mem E hx hy),r.pos _ _ h (product_mem E hx (inverse_mem E hy))]
  exact test x y hx hy

end IU1796.History
