import IU13BGuardMeet

namespace IU13B1.Guard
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
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}

def Request (M : ZFCModel.{0}) (E l : M.obj) (J : M.obj → Prop) :=
  ∃ s : Env M, ∃ Q : Env M → Prop, Up M Q ∧ ∀ i q,
    Q (push i (push q s)) ↔ M.mem i M.omega ∧ On M E l q i ∧ J i

theorem request {J : M.obj → Prop} {s : Env M} {Q : Env M → Prop} (u : Up M Q)
    (a : ∀ i q, Q (push i (push q (push M.omega (push E (push l s))))) ↔ J i) :
    Request M E l J :=
  ⟨push M.omega (push E (push l s)),_,(atom M 0 2).up.both
    ((absoluteOn M 3 4 1 0).up.both u),fun i q => and_congr_right fun _ =>
      and_congr_right fun _ => a i q⟩

theorem need [Countable M.obj] (L : Presentation P) {J : M.obj → Prop}
    (d : Request M L.edges l J)
    (m : M.Map l M.omega A)
    (all : ∀ {G}, Generic P G → p ∈ G → ∃ i ∈ Stream M l G, J i) :
    Need M M.omega L.edges (M.power L.carrier) l p J := by
  apply demand (ordered L)
  · obtain ⟨s,Q,u,h⟩ := d
    have e : Up M (fun t => ∃ i, Q (push i t)) := by
      apply Up.some
      exact u.congr fun t => by
        have z : t = push (t 0) (fun j => t (j+1)) := by funext j; cases j <;> rfl
        exact iff_of_eq (congrArg Q z)
    obtain ⟨φ,k,_⟩ := e
    exact ⟨φ,s,fun q => (exists_congr fun i => (h i q).symm).trans (k _).symm⟩
  intro q e
  have v := (L.edge _ _).mp e
  obtain ⟨G,g,h⟩ := generate P v.1
  obtain ⟨i,⟨hi,mi⟩,j⟩ := all g (g.weaker _ h _ v)
  obtain ⟨r,_,u,w⟩ := g.directed _ h _ mi
  exact ⟨r,(L.edge _ _).mpr u,i,hi,⟨_,(m.2 _ hi).2,(L.edge _ _).mpr w⟩,j⟩

end IU13B1.Guard
