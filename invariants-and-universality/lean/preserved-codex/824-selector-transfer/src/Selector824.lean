import FailureCode824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

/-- A single candidate selector is read in both models. Its validity ranges
over all reals of each model. Loss is Borel in a parameter and a play,
and emptiness is recognized by a common internally ranked search graph. -/
theorem coded_selector_transfer (j : Inner N M) {p q d : N.obj}
    (cp : code N p) (cq : code N q) (cd : code N d) :
    ∃ W E f F, works N W ∧ works M (j.i W) ∧ turns N E ∧ turns M (j.i E) ∧
      represented N q f ∧ represented M (j.i q) F ∧
      Word.allBasic j.inside f ∧ Word.allBasic j.outside F ∧
      (∀ r, real N r → M.app F (j.i r) = j.i (N.app f r)) ∧
      (∀ r S, real N r → strategy N S → describes j.inside W (N.app f r) S →
        strategy M (j.i S) ∧ describes j.outside (j.i W) (M.app F (j.i r)) (j.i S) ∧
        ∀ side, (wins M (j.i E) (j.i p) (j.i r) (j.i S) side ↔ wins N E p r S side)) ∧
      (∀ side, (∃ c, testCode j.inside W E p d f side c) ∧
        (∃ C, testCode j.outside (j.i W) (j.i E) (j.i p) (j.i d) F side C) ∧
        rankedSearch j W E p d f F side ∧
        ((¬ counter j.outside (j.i W) (j.i E) (j.i p) (j.i d) F side) ↔
          ¬ counter j.inside W E p d f side)) ∧
      (chooses j.outside (j.i W) (j.i E) (j.i p) (j.i d) F ↔
        chooses j.inside W E p d f) := by
  obtain ⟨W,E,f,F,w,v,t,u,a,b,l,k,e,g,y⟩ := selector_transfer j cp cq cd
  refine ⟨W,E,f,F,w,v,t,u,a,b,l,k,e,?_,?_,?_⟩
  · intro r S rr m z
    rw [e r rr]
    exact ⟨strategy_up j m,describes_up j w (ZF.real_image a rr) m z,
      fun side => (fixed_strategy j cp rr m E side).2.1⟩
  · intro side
    exact ⟨failure_code j.inside cp a cd w E side,
      failure_code j.outside ((j.code_iff _).mpr cp) b ((j.code_iff _).mpr cd) v (j.i E) side,
      g side,same_counter j (g side)⟩
  · rw [chooses_iff j.outside v b.1,chooses_iff j.inside w a.1]
    exact y
end Brief824.Game
