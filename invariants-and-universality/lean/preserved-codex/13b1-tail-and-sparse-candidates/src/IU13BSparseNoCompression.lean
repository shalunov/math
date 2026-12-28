import IU13BSparseQuotientWide

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable {O : IU11121.Forcing.Order M.toSets} (L : Presentation P) (B₀ : Presentation O)

/-- Surjectivity on filters via a single relation implies a real-sized
    antichain in the source. The comparison uses the actual forcing orders. -/
theorem pull_spread [Countable M.obj] (h : Spread M L.carrier L.edges)
    (s : Samples L B₀ R)
    (onto : ∀ {G}, Generic P G → ∃ Z, Generic O Z ∧ Pull M L.carrier R Z = G) :
    Spread M B₀.carrier B₀.edges := by
  obtain ⟨f,m,_,k⟩ := h
  obtain ⟨D,d⟩ := M.relate (IU13B2.Dyadic.C M) B₀.carrier (push f (M.env R))
    (fun u => ∃ p, M.atPair (u 2) (u 0) p ∧ M.atPair (u 3) p (u 1)) (by int16410)
  change M.Rel (IU13B2.Dyadic.C M) B₀.carrier D (fun x c => ∃ p, M.atPair f x p ∧ M.atPair R p c) at d
  apply spread_from (graph_order B₀) d
  · intro x hx
    obtain ⟨_,g,i⟩ := generate P ((L.valid _).mp (m.2 x hx).1)
    obtain ⟨Z,z,e⟩ := onto g
    rw [← e] at i
    obtain ⟨_,c,l,t⟩ := i
    exact ⟨c,(B₀.valid _).mpr (z.valid _ l),_,(m.2 x hx).2,t⟩
  rintro x y p q r hx hy _ _ ⟨u,a,l⟩ ⟨v,b,t⟩ hr e j
  obtain ⟨Z,z,i,g⟩ := s r hr
  rw [←map_at m a] at l
  rw [←map_at m b] at t
  have p₀ : M.app f x ∈ Pull M L.carrier R Z :=
    ⟨(m.2 x hx).1,p,z.weaker _ i _ ((B₀.edge _ _).mp e),l⟩
  have q₀ : M.app f y ∈ Pull M L.carrier R Z :=
    ⟨(m.2 y hy).1,q,z.weaker _ i _ ((B₀.edge _ _).mp j),t⟩
  obtain ⟨w,h₀,h₁,h₂⟩ := g.directed _ p₀ _ q₀
  exact k x y hx hy w h₀.1 ((L.edge _ _).mpr h₁) ((L.edge _ _).mpr h₂)

end IU13B1.Sparse
