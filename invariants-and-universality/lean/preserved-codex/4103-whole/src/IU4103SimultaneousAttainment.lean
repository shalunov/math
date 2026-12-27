import IU4103Join
import IU4102Occupied
import IU4102GeometryTransport
import IU4102AllHeightDiagram

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4103
open IU4102
universe u

/-- Corollary 4.10.3 (tf:adattain). One family on the given tower
realizes the least residual bound for every observation and every class. -/
theorem simultaneousAttainment (V : Type u) [Membership V V] :
    ZF V → ∀ w : V, omega w → AD w →
    ∀ a : V, ord a → ¬ void a → emb (el a) (el w) →
    ∀ L : V, ladder w a L → ∀ C E Q : V, tower w a L C E Q →
    ∀ θ R : V, ord θ → rules R θ →
      (countablyManyNoMaxTargets w Q a R ∨
        (emb (el θ) (el w) ∧ wellOrderable R)) →
      ∃ K, legal Q a θ R K ∧ ∀ U, sub U θ → ∃ d,
        cost Q a θ R U d ∧ (∀ e, cost Q a θ R U e → le d e) ∧
        ∀ A, cls (row Q a) (meet K U) A → emb (el A) (row Q d) := by
  refine targetOfTowerInputs (V := V) ?_
  intro H w a L C E Q hw ad ha pa cnt lad tw
  refine ⟨Native.towerRowMono H hw ha lad tw, ?_⟩
  -- Only the unconditional geometric witnesses precede this projection.
  obtain ⟨L₀,C₀,E₀,Q₀,W,P,A,G,K,M,X,B,F,R,Y,q,O,z,I,N,z₀,i₁,i₂,i₃,t,b,p,S,
    lad₀,tw₀,_,_,_,_,_,_,_,_,_,_,pres,geom,att,_⟩ :=
    Native.allHeightDiagram H hw ad ha pa cnt
  obtain ⟨P',_,geom',_⟩ :=
    Native.transportPrefixGeometry H hw ha lad₀ lad tw₀ tw cnt geom att pres
  exact ⟨P',geom'⟩

end IU4103
