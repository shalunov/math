import FiniteScalarReduction1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- The quantified host problem for this specific interpretation of
    the coefficients. The larger input class here does not even need
    completeness. All maps and all norm and topology graphs are internal. -/
def UniversalCuts (M : ZFCModel.{0}) (Q R S A f g w P a : M.obj) :=
  ∃ E : GroupCode M, ∃ τ θ e t z, M.AtMost E.carrier M.K ∧
    NormSpace E Q R f g w τ e ∧ Definite E Q e ∧ SignedAction E Q R S τ θ ∧
    (∀ b x, M.mem b S → M.mem x E.carrier →
      M.app e (joinVal M θ b x) = joinVal M g (M.app A b) (M.app e x)) ∧
    CutComplete E e ∧ LocalNorm E Q R f e t z ∧ Metrizable E t ∧ WeightLE E t M.K ∧
    DensityLE E e M.K ∧ MidpointLaw E e f P τ a ∧
    MidpointLaw E e f P θ (M.ordered M.empty a) ∧
    ∀ (G : GroupCode M) σ α d, NormSpace G Q R f g w σ d → Definite G Q d →
      DensityLE G d M.K → MidpointLaw G d f P σ a → SignedAction G Q R S σ α →
      ∃ i, LinearCopy G E S α θ d e i ∧ ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
        M.app e (difference E (M.app i x) (M.app i y)) = M.app d (difference G x y)

variable {Q R S A f g w P a Z τ θ L V B e T U p : M.obj} (D : GroupCode M)

theorem cut_reduction (gch : M.GCH) (c : Coefficients M Q R f g w)
    (s : SignedLine M Q R S) (ab : Magnitude M S R A) (small : Below M R)
    (o : Exponent M Q R T U p f P) (ha : M.mem a R)
    (t : DirectStage D Q R S f g w P a Z τ θ L)
    (m : MomentLength D Q R f P Z L B V e)
    (sym : ∀ x, M.mem x D.carrier → M.app e (D.inverse x) = M.app e x) :
    UniversalCuts M Q R S A f g w P a ∨ ScalarCounterexample M Q R f g B := by
  rcases finite_reduction D t c ha m sym with ⟨n,law⟩|bad
  · left
    obtain ⟨E,ρ,φ,b,H,J,sz,n',k,v,u,cmp,loc,met,wt,den,pres,recv⟩ :=
      complete_host D gch small n s ab
    have z := pres _ _ _ _ _ o ha law
    refine ⟨E,ρ,φ,b,H,J,sz,n',k,v,u,cmp,loc,met,wt,den,z,?_,?_⟩
    · intro x y hx hy
      unfold MidpointTest
      rw [v.pos _ _ ha (product_mem E hx hy),
        v.pos _ _ ha (product_mem E hx (inverse_mem E hy))]
      exact z _ _ hx hy
    intro G σ α d guest sep le hg act
    obtain ⟨i,y,_⟩ := all_moment_copies D t o s ha m G σ α d guest sep le hg act
    obtain ⟨j,q,h⟩ := recv P a ha G σ α d guest sep le act ⟨i,y⟩
    exact ⟨j,q,fun _ _ hx hy => (h _ _ hx hy).1⟩
  · exact .inr bad

end IU1796.History
