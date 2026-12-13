module
public import CarveMain
public import OAI.LinearAlgebra.MatrixExponent.Integral.RingFormula

@[expose] public section

noncomputable section
namespace Carve.Bridge
open OAI.LinearAlgebra.MatrixExponent Finset

theorem forward {R : Type*} [CommRing R] {S T : Set R} {m : ℕ}
    (h : Carve.Model.Integral.Build S m T) : Integral.Build S m T := by
  induction h with
  | nil => exact .nil
  | add _ a b ih => exact ih.add a b
  | sub _ a b ih => exact ih.sub a b
  | mul _ a b ih => exact ih.mul a b

theorem backward {R : Type*} [CommRing R] {S T : Set R} {m : ℕ}
    (h : Integral.Build S m T) : Carve.Model.Integral.Build S m T := by
  induction h with
  | nil => exact .nil
  | add _ a b ih => exact ih.add a b
  | sub _ a b ih => exact ih.sub a b
  | mul _ a b ih => exact ih.mul a b

theorem mm (F : Type*) [CommRing F] (a b c : ℝ) :
    Carve.Model.Integral.exponent F a b c = Integral.exponent F a b c := by
  unfold Carve.Model.Integral.exponent Integral.exponent
  congr 1
  ext s
  constructor
  · intro h ε hε
    obtain ⟨C,hC,cost⟩ := h ε hε
    refine ⟨C,hC,fun n hn => ?_⟩
    obtain ⟨m,⟨T,hb,ht⟩,hx⟩ := cost n hn
    exact ⟨m,⟨T,forward hb,ht⟩,hx⟩
  · intro h ε hε
    obtain ⟨C,hC,cost⟩ := h ε hε
    refine ⟨C,hC,fun n hn => ?_⟩
    obtain ⟨m,⟨T,hb,ht⟩,hx⟩ := cost n hn
    exact ⟨m,⟨T,backward hb,ht⟩,hx⟩

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]
    (G : Graph V E) (F : Type*) [Field F]

theorem of_formula
    (h : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → Integral.exponent F a b c = Rectangle.U a b c) :
    (G.tau F ≤ 25/8 ↔ G.Carved 3 univ) ∧
    (G.tau F < 27/8 ↔ G.Carved 3 univ) ∧
    Diamond.graph.tau F = 25/8 ∧
    (G.Simple → (G.tau F = 25/8 ↔ G.Carved 3 univ ∧ G.Three)) := by
  apply G.numerical_from_estimates F
  · rw [mm, h (by norm_num) (by norm_num) (by norm_num)]
    norm_num [Rectangle.U, Rectangle.benchmark]
  · rw [mm, h (by norm_num) (by norm_num) (by norm_num)]
    norm_num [Rectangle.U, Rectangle.benchmark]


end Carve.Bridge
end

noncomputable section
namespace Carve.Graph
open Finset OAI.LinearAlgebra.MatrixExponent
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)
variable [Fintype V] (F : Type*) [Field F]

theorem numerical :
    (G.tau F ≤ 25/8 ↔ G.Carved 3 univ) ∧
    (G.tau F < 27/8 ↔ G.Carved 3 univ) ∧
    Diamond.graph.tau F = 25/8 ∧
    (G.Simple → (G.tau F = 25/8 ↔ G.Carved 3 univ ∧ G.Three)) :=
  Carve.Bridge.of_formula G F (Integral.exponent_eq F)

end Carve.Graph
end

#print axioms Carve.Graph.forbidden
#print axioms Carve.Graph.extremizers
#print axioms Carve.Graph.rectangular
#print axioms Carve.Graph.numerical
