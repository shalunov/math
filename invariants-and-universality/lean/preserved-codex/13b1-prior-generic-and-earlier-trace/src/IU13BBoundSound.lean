import IU13BGuardCommitted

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


def Forces (L : Presentation P) (p : M.obj) (α : Property) (s : Env M) :=
  ∀ {G}, ∀ g : Generic P G, p ∈ G → α (extension L g) (g.name ∘ s)

def Realizes (α : Property)
    (W : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop) :=
  (∀ (M : ZFCModel.{0}) (E D p : Nat) (r : Nat → Nat),
    Up M (fun s => W M (s E) (s D) (s p) (s ∘ r))) ∧
  (∀ {M : ZFCModel.{0}} [Countable M.obj] {P : IU11121.Forcing.Order M.toSets}
    (L : Presentation P) (p : M.obj) (s : Env M),
    Forces L p α s → W M L.edges (M.power L.carrier) p s) ∧
  (∀ {M N : ZFCModel.{0}} {ι : Inclusion M N} {I : N.obj} {G : Set M.obj} {C E D p : M.obj}
    (s : Env M), Local M C E D G → Visible ι I G → p ∈ G → W M E D p s →
    α N ((fun x => interpret N I (ι.j x)) ∘ s))

def Portable (α : Property) := Uniform α ∧ ∃ W, Realizes α W

theorem persist (l : Uniform α) (g : Generic P G) (a : α (extension L g) (g.name ∘ env)) :
    ∃ p ∈ G, Forces L p α env := by
  obtain ⟨φ,e⟩ := l
  obtain ⟨p,k,m⟩ := (g.truth _ _).mp ((e _ _).mpr a)
  exact ⟨p,k,fun z n => (e _ _).mp ((z.truth _ _).mpr ⟨p,n,m⟩)⟩

theorem weaken (L : Presentation P) (z : M.atPair L.edges q p) (a : Forces L p α env) :
    Forces L q α env := fun g i => a g (g.weaker _ i _ ((L.edge _ _).mp z))

end IU13B1.Bound
