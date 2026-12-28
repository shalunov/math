import IU13BBoundAtomic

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


theorem refine_to [Countable M.obj] (L : Presentation P) (u : Uniform α)
    (z : Realizes α W₁) (g : Generic P G) (m : q ∈ G)
    (a : α (extension L g) (g.name ∘ env)) :
    ∃ r, M.atPair L.edges r q ∧ W₁ M L.edges (M.power L.carrier) r env := by
  obtain ⟨p,h,b⟩ := persist (L := L) (env := env) u g a
  obtain ⟨r,_,v,t⟩ := g.directed _ m _ h
  exact ⟨r,(L.edge _ _).mpr v,z.2.1 L r env (weaken L ((L.edge _ _).mpr t) b)⟩

theorem disj (a : Portable α) (b : Portable β) :
    Portable (fun M s => α M s ∨ β M s) := by
  obtain ⟨u,W,e⟩ := a
  obtain ⟨v,F,f⟩ := b
  let R := fun M E D p s => W M E D p s ∨ F M E D p s
  have d : OpenTest R := fun V E D p r => (e.1 V E D p r).either (f.1 V E D p r)
  refine ⟨dis u v,Densely R,upDense d,?_,?_⟩
  · intro V _ O B p s h
    apply dense B d
    intro G g m q i
    rcases h g m with a|a
    · obtain ⟨r,z,j⟩ := refine_to B u e (env := s) g i a
      exact ⟨_,z,.inl j⟩
    obtain ⟨r,z,j⟩ := refine_to B v f (env := s) g i a
    exact ⟨_,z,.inr j⟩
  intro V N ι I G C E D p s h w m a
  obtain ⟨r,j,t⟩ := h.hit m a
  exact t.imp (e.2.2 s h w j) (f.2.2 s h w j)

theorem equiv (a : Portable α) (e : ∀ M s, α M s ↔ β M s) : Portable β := by
  obtain ⟨u,W,m,f,h⟩ := a
  exact ⟨SyntaxAll.change u e,W,m,fun B p s k => f B p s (fun g i => (e _ _).mpr (k g i)),
    fun s z w m a => (e _ _).mp (h s z w m a)⟩

end IU13B1.Bound
