import IU13BBoundSound

namespace IU13B1.Bound
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}

open InternalTree.SyntaxAll
variable {α β : Property} {W₁ W₂ : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop} {env : Env M}


def OpenTest (W : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop) :=
  ∀ (M : ZFCModel.{0}) (E D p : Nat) (r : Nat → Nat),
    Up M (fun s => W M (s E) (s D) (s p) (s ∘ r))

def Densely (W : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop)
    (M : ZFCModel.{0}) (E D p : M.obj) (s : Env M) :=
  Demand M E D p (fun u => W M E D u s)

theorem upDense (l : OpenTest W₁) : OpenTest (Densely W₁) := by
  intro V E D p r
  apply upDemand
  exact l V (E+2) (D+2) 0 (fun i => r i + 2)

theorem dense [Countable M.obj] (L : Presentation P) (l : OpenTest W₁)
    (z : ∀ {G}, ∀ _g : Generic P G, p ∈ G → ∀ q ∈ G, ∃ u, M.atPair L.edges u q ∧ W₁ M L.edges (M.power L.carrier) u env) :
    Densely W₁ M L.edges (M.power L.carrier) p env := by
  apply demand (ordered L)
  · obtain ⟨φ,t,_⟩ := l M 1 2 0 (fun i => i+3)
    exact ⟨φ,push L.edges (push (M.power L.carrier) env),fun q => (t (push q (push L.edges (push (M.power L.carrier) env)))).symm⟩
  intro q e
  have v := (L.edge _ _).mp e
  obtain ⟨G,g,h⟩ := generate P v.1
  exact z g (g.weaker _ h _ v) q h

end IU13B1.Bound
